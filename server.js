// ===== 互動式校園探索：多人遊戲伺服器（只用 express 與 socket.io，不使用資料庫）=====
// 事件名稱與欄位完全對應 public/sketch.js：
//   客戶端送出：join{nickname,characterId,shirt}、move{x,z,yaw,jumpY}、progress{correctCount,firstTryCorrectCount}、reset{key}
//   伺服器送出：joined{id}、positions[]、rank[]、completed{rankOrder,elapsedMs}、reset_result{ok,message}
const path = require('path');                 // 處理檔案路徑
const http = require('http');                 // 建立 HTTP 伺服器
const crypto = require('crypto');             // 用來安全比對老師密碼
const express = require('express');           // 網頁伺服器
const { Server } = require('socket.io');      // 即時連線

// ---------- 設定（來自環境變數） ----------
const PORT = Number(process.env.PORT) || 3000;            // 埠號，預設 3000
const TEACHER_KEY = process.env.TEACHER_KEY || '';        // 老師重設密碼（沒設定就無法重設）
// 允許跨網域的網址，多個用逗號分隔，例如 https://帳號.github.io（只寫到網域，不要加路徑）
const ALLOW_ORIGIN = (process.env.ALLOW_ORIGIN || '')
  .split(',').map(s => s.trim()).filter(Boolean);

// ---------- 遊戲常數（需與 sketch.js 一致） ----------
const TOTAL_QUESTIONS = 6;     // 全部題數：六題全對才算完成
const MAX_NICK_LEN = 12;       // 暱稱最多 12 個字（對應 MP_MAX_NICK_LEN）
const DEFAULT_NICK = '玩家';   // 暱稱空白時的預設值（與前端 sanitizeNick 相同）
const MAX_CHARACTER_ID = 5;    // 角色編號 0~5（前端下拉選單有 6 個角色）
const POS_LIMIT = 35;          // 座標絕對值上限（對應 MP_POS_LIMIT）
const MAX_JUMP_Y = 10;         // 跳躍高度上限
const DEFAULT_SHIRT = '#e74c3c'; // 上衣顏色不合法時的預設值
const TICK_MS = 100;           // 每 0.1 秒廣播一次位置

// ---------- 建立伺服器 ----------
const app = express();                                         // 建立 express 應用
app.use(express.static(path.join(__dirname, 'public')));       // 提供 public 資料夾的網頁
app.get('/healthz', (req, res) => res.send('ok'));             // 雲端主機健康檢查用
const server = http.createServer(app);                         // 包成 HTTP 伺服器

const io = new Server(server, {
  maxHttpBufferSize: 1e4,                                      // 單則訊息上限 10KB，防止灌爆
  // 有設定 ALLOW_ORIGIN 才開放跨網域，否則只允許同網域
  cors: ALLOW_ORIGIN.length ? { origin: ALLOW_ORIGIN, methods: ['GET', 'POST'] } : undefined
});

// ---------- 記憶體資料 ----------
const players = new Map();     // socket.id -> 玩家資料
let roundStartAt = Date.now(); // 本局開始時間（伺服器時間），用時從這裡算起
let finishCounter = 0;         // 目前已有幾人完成（用來記錄完成順序）
let rankDirty = true;          // 排行榜是否有變化，有變化才廣播

// ---------- 小工具：資料檢查 ----------
// 清理暱稱：去控制字元與 < > & " ' `（避免前端用 innerHTML 顯示時被注入）、去頭尾空白、最多 12 字
function cleanNick(v) {
  const s = typeof v === 'string' ? v.replace(/[\u0000-\u001f\u007f<>&"'`]/g, '').trim() : '';
  return Array.from(s).slice(0, MAX_NICK_LEN).join('') || DEFAULT_NICK;
}
// 檢查整數且在範圍內，不合格回傳 null
function toInt(v, min, max) {
  if (!Number.isInteger(v) || v < min || v > max) return null;
  return v;
}
// 檢查是有限數字並夾在 [min, max]，不合格回傳 null
function toClamped(v, min, max) {
  if (typeof v !== 'number' || !Number.isFinite(v)) return null;
  return Math.max(min, Math.min(max, v));
}
// 面向角度：任何有限數字都收下，並整理到 -π ~ π
function toYaw(v) {
  if (typeof v !== 'number' || !Number.isFinite(v)) return null;
  const twoPi = Math.PI * 2;
  return ((((v + Math.PI) % twoPi) + twoPi) % twoPi) - Math.PI;
}
// 上衣顏色只接受 #rrggbb
function cleanShirt(v) {
  return typeof v === 'string' && /^#[0-9a-fA-F]{6}$/.test(v) ? v : DEFAULT_SHIRT;
}
// 密碼比對：先雜湊再用固定時間比較，避免被猜時間差
function safeEqual(a, b) {
  const ha = crypto.createHash('sha256').update(a).digest();
  const hb = crypto.createHash('sha256').update(b).digest();
  return crypto.timingSafeEqual(ha, hb);
}

// ---------- 排行榜 ----------
// 前端排行榜標題是「6題全對」，所以只列出已完成的人，依完成順序（也就是用時）由快到慢
function buildRank() {
  return [...players.values()]
    .filter(p => p.finishOrder > 0)                         // 只留已完成六題者
    .sort((a, b) => a.finishOrder - b.finishOrder)          // 先完成者在前
    .map((p, i) => ({
      rank: i + 1,                                          // 名次
      id: p.id,                                             // 玩家 id（前端用來標示自己）
      nickname: p.nickname,                                 // 暱稱
      elapsedMs: p.elapsedMs,                               // 用時（毫秒，伺服器計時）
      correctCount: p.correctCount,                         // 答對題數
      firstTryCorrectCount: p.firstTryCorrectCount          // 第一次就答對題數
    }));
}

// ---------- 連線處理 ----------
io.on('connection', (socket) => {

  // 建立一筆預設玩家資料（join 之前就先建立，避免 move 比 join 早到被丟掉）
  players.set(socket.id, {
    id: socket.id, nickname: DEFAULT_NICK, characterId: 0, shirt: DEFAULT_SHIRT,
    x: -9.5, z: -9.5, yaw: 0, jumpY: 0,                     // 初始位置：系館起點
    correctCount: 0, firstTryCorrectCount: 0,               // 進度
    finishOrder: 0, elapsedMs: 0                            // 完成順序與用時（0 代表未完成）
  });

  // 玩家加入／更新外觀：{ nickname, characterId, shirt }
  socket.on('join', (data) => {
    const p = players.get(socket.id);
    if (!p || !data || typeof data !== 'object') return;    // 格式不對就忽略
    p.nickname = cleanNick(data.nickname);                  // 清理暱稱
    const cid = toInt(data.characterId, 0, MAX_CHARACTER_ID); // 檢查角色編號
    if (cid !== null) p.characterId = cid;                  // 不合法就維持原本的
    p.shirt = cleanShirt(data.shirt);                       // 檢查上衣顏色
    socket.emit('joined', { id: socket.id, total: TOTAL_QUESTIONS }); // 回覆自己的 id
    rankDirty = true;                                       // 暱稱可能變了，排行榜要更新
  });

  // 玩家移動：{ x, z, yaw, jumpY }
  socket.on('move', (data) => {
    const p = players.get(socket.id);
    if (!p || !data || typeof data !== 'object') return;
    const x = toClamped(data.x, -POS_LIMIT, POS_LIMIT);     // 檢查 x
    const z = toClamped(data.z, -POS_LIMIT, POS_LIMIT);     // 檢查 z
    const yaw = toYaw(data.yaw);                            // 檢查面向
    const jumpY = toClamped(data.jumpY, 0, MAX_JUMP_Y);     // 檢查跳躍高度
    if (x === null || z === null || yaw === null || jumpY === null) return; // 任一不合法就整包丟掉
    p.x = x; p.z = z; p.yaw = yaw; p.jumpY = jumpY;         // 更新位置
  });

  // 玩家回報進度：{ correctCount, firstTryCorrectCount }
  socket.on('progress', (data) => {
    const p = players.get(socket.id);
    if (!p || !data || typeof data !== 'object') return;
    const c = toInt(data.correctCount, 0, TOTAL_QUESTIONS);              // 答對題數 0~6
    const f = toInt(data.firstTryCorrectCount, 0, TOTAL_QUESTIONS);      // 一次就對題數 0~6
    if (c === null || f === null || f > c) return;          // 不合法，或一次就對比答對還多
    if (c < p.correctCount || f < p.firstTryCorrectCount) return;        // 進度不可倒退
    if (c === p.correctCount && f === p.firstTryCorrectCount) return;    // 沒變化就不處理

    p.correctCount = c;
    p.firstTryCorrectCount = f;
    // 第一次湊滿六題：用伺服器時間記下完成順序與用時
    if (c === TOTAL_QUESTIONS && !p.finishOrder) {
      p.finishOrder = ++finishCounter;                      // 完成順序（1 代表最先完成）
      p.elapsedMs = Date.now() - roundStartAt;              // 用時 = 完成時間 - 本局開始時間
      socket.emit('completed', { rankOrder: p.finishOrder, elapsedMs: p.elapsedMs }); // 通知本人結算
    }
    rankDirty = true;                                       // 排行榜要更新
  });

  // 老師重設：{ key }
  socket.on('reset', (data) => {
    const key = data && typeof data.key === 'string' ? data.key.slice(0, 200) : '';
    const ok = TEACHER_KEY !== '' && safeEqual(key, TEACHER_KEY);        // 沒設密碼一律拒絕
    if (!ok) {                                              // 密碼錯誤：只回覆送出者
      socket.emit('reset_result', { ok: false, message: TEACHER_KEY ? '老師密碼錯誤' : '伺服器未設定 TEACHER_KEY' });
      return;
    }
    finishCounter = 0;                                      // 完成順序歸零
    roundStartAt = Date.now();                              // 新的一局重新計時
    for (const p of players.values()) {                     // 清空所有人的進度，但保留連線
      p.correctCount = 0; p.firstTryCorrectCount = 0;
      p.finishOrder = 0; p.elapsedMs = 0;
      p.x = -9.5; p.z = -9.5; p.yaw = 0; p.jumpY = 0;       // 全部回到系館起點（前端收到後也會自己回起點）
    }
    rankDirty = true;
    // 廣播給所有人：前端收到 ok 會把本機進度歸零並回到起點
    io.emit('reset_result', { ok: true, message: '老師已開啟新一局' });
  });

  // 玩家離線：移除並更新排行榜
  socket.on('disconnect', () => {
    if (players.delete(socket.id)) rankDirty = true;
  });
});

// ---------- 每 0.1 秒廣播 ----------
setInterval(() => {
  if (players.size > 0) {
    const list = [...players.values()].map(p => ({
      id: p.id, nickname: p.nickname, characterId: p.characterId, shirt: p.shirt,
      x: Math.round(p.x * 100) / 100,                       // 取到小數 2 位，省流量
      z: Math.round(p.z * 100) / 100,
      yaw: Math.round(p.yaw * 100) / 100,
      jumpY: Math.round(p.jumpY * 100) / 100
    }));
    io.volatile.emit('positions', list);                    // 位置封包掉了沒關係，下一次會補上
  }
  if (rankDirty) {                                          // 排行榜有變化才送
    rankDirty = false;
    io.emit('rank', buildRank());
  }
}, TICK_MS);

// ---------- 啟動 ----------
server.listen(PORT, () => {
  console.log('伺服器已啟動：http://localhost:' + PORT);
  if (!TEACHER_KEY) console.log('提醒：未設定 TEACHER_KEY，老師重設功能將無法使用');
});