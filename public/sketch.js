// ===== 連線與多人設定 =====
const SERVER_URL = ''; // 留空代表連向同源伺服器；若前端在 GitHub Pages，請填入後端網址（如 'https://xxx.onrender.com'）
const MP_MAX_NICK_LEN = 12; // 暱稱最多 12 個字
const MP_POS_LIMIT = 35; // 校園平台與橋範圍限制（對應伺服器合法座標範圍內）
const MP_MOVE_INTERVAL_MS = 80; // 客戶端送出 move 封包的最小間隔（毫秒）

// ===== 場景常數 =====
const PLATFORM_SIZE = 14; // 方形平台的邊長
const PLATFORM_H = 1.2; // 平台的厚度
const HALF_GAP = 12; // 平台中心到場景中心的距離
const TOP_Y = 0.8; // 平台頂面的高度（水面為 y=0）
const MIN_VIEW = 15; // viewSize 最小值（最近）
const MAX_VIEW = 110; // viewSize 最大值（最遠）
const CENTERS = [[-HALF_GAP, -HALF_GAP], [HALF_GAP, -HALF_GAP], [-HALF_GAP, HALF_GAP], [HALF_GAP, HALF_GAP]]; // 四塊平台中心：0=系館 1=圖書館 2=操場 3=學生餐廳
const RING = [0, 1, 3, 2]; // 平台以橋相連的環狀順序
let viewSize = 48; // 攝影機與場景中心的距離，滾輪會改變它
const DEFAULT_YAW = Math.atan2(1, 0.8); // 預設水平繞行角度（右上方）
const DEFAULT_PITCH = Math.asin(0.95 / Math.hypot(1, 0.95, 0.8)); // 預設俯角（斜俯視）
let camYaw = DEFAULT_YAW; // 攝影機水平繞行角度
let camPitch = DEFAULT_PITCH; // 攝影機俯角
let threeRenderer; // three.js 渲染器
let threeScene; // three.js 場景
let threeCamera; // 透視攝影機
let hemiLight; // 半球光（天空環境光）
let sunLight; // 太陽光（夜晚當月光）
let waterMesh; // 水面網格
let agents = []; // 所有會移動的 NPC（路人與機車騎士）
let elapsed = 0; // 累積經過的秒數，供動畫使用
let walkMeshes = []; // 可以點擊行走的表面（平台頂面、橋面）
let obstacles = []; // 障礙物（矩形）清單，玩家不能穿過
let lampHeads = []; // 所有路燈的燈泡網格，夜晚會發光
let lampLights = []; // 所有路燈的點光源
let coins = []; // 所有金幣
let score = 0; // 玩家分數
let isNight = false; // 是否為夜晚模式
let nightMix = 0; // 白天(0)到夜晚(1)的漸變值
let player; // 玩家角色資料
let petObj; // 寵物資料
let marker; // 點擊目的地的標記圈
let uiPanel; // 角色設定面板
let scoreDiv; // 顯示分數的元素
let progressDiv; // 顯示答題進度的元素
let rankPanel; // 右上角排行榜面板
const dayBg = new THREE.Color(0xcfeaf7); // 白天天空色
const nightBg = new THREE.Color(0x0b1030); // 夜晚天空色
const dayWater = new THREE.Color(0x8fd3f4); // 白天水色
const nightWater = new THREE.Color(0x1b3a5a); // 夜晚水色
const daySun = new THREE.Color(0xffffff); // 白天太陽光色
const nightSun = new THREE.Color(0x8fa8ff); // 夜晚月光色
const windowGeo = new THREE.BoxGeometry(0.5, 0.65, 0.08); // 窗戶共用幾何體
const windowMat = new THREE.MeshStandardMaterial({ color: 0xbfe3f5, emissive: 0xffd36b, emissiveIntensity: 0 }); // 窗戶材質，夜晚會亮燈
const playerOpts = { nick: '玩家', characterId: 0, shirt: '#e74c3c', hair: '#3b2a1a', hat: false, backpack: false, pet: false }; // 玩家外觀設定
const OBST = { treeA: [0.5, 0.5], treeB: [0.5, 0.5], bench: [1.1, 0.45], lamp: [0.3, 0.3], dept: [2.1, 2.1], lib: [2.1, 1.9], cafe: [2.1, 1.8], hoop: [0.35, 0.35], table: [0.95, 0.95] }; // 各道具的障礙半寬與半深
const raycaster = new THREE.Raycaster(); // 用來把滑鼠位置轉成地面座標
const ptr = { down: false, dragged: false, sx: 0, sy: 0, lx: 0, ly: 0 }; // 滑鼠按下與拖曳狀態

// ===== 多人連線狀態 =====
let socket = null; // Socket.IO 連線實例
let mySocketId = ''; // 自己的連線 ID
let remotePlayers = new Map(); // 其他線上玩家 3D 物件：key 為 id，value 為 { group, label, legs, arms, prevX, prevZ, targetX, targetZ, targetYaw, jumpY, shirt }
let rankList = []; // 伺服器廣播的排行榜陣列
let correctCount = 0; // 目前答對題數（0 ~ 6）
let firstTryCorrectCount = 0; // 第一次就答對題數（0 ~ 6）
let lastMoveEmitAt = 0; // 上次送出 move 的時間戳記
let lastSentMoveKey = ''; // 上次送出的位置字串，避免靜止時重複發送
let mpStatusText = '連線中...'; // 多人連線狀態提示

// ===== 基本造型工具 =====
function makeMesh(geo, color) { // 建立一個低多邊形網格
  const m = new THREE.Mesh(geo, new THREE.MeshStandardMaterial({ color: color, flatShading: true, roughness: 0.9 })); // 使用平面著色的標準材質
  m.castShadow = true; // 會投射陰影
  m.receiveShadow = true; // 也會接收陰影
  return m; // 回傳網格
} // 結束 makeMesh

function makeBox(w, h, d, color) { // 建立方塊（避免與 p5 內建 box 同名）
  return makeMesh(new THREE.BoxGeometry(w, h, d), color); // 以方塊幾何體建立網格
} // 結束 makeBox

function cyl(rTop, rBottom, h, seg, color) { // 建立圓柱（低分段數）
  return makeMesh(new THREE.CylinderGeometry(rTop, rBottom, h, seg), color); // 以圓柱幾何體建立網格
} // 結束 cyl

function ball(r, detail, color) { // 建立多面體球（二十面體）
  return makeMesh(new THREE.IcosahedronGeometry(r, detail), color); // detail 愈小面愈少
} // 結束 ball

function noShadow(m) { // 讓扁平的地面貼片不投射陰影
  m.castShadow = false; // 關閉投射陰影
  return m; // 回傳網格
} // 結束 noShadow

// ===== 文字標籤（看板與暱稱）=====
function drawLabel(s, text) { // 把文字畫到標籤的 canvas 上
  const u = s.userData; // 取出標籤資料
  const g = u.canvas.getContext('2d'); // 取得 2D 繪圖環境
  g.clearRect(0, 0, 256, 64); // 清空畫布
  g.fillStyle = u.bg; // 設定背景色
  g.fillRect(0, 0, 256, 64); // 畫出背景底板
  g.fillStyle = u.fg; // 設定文字色
  g.font = (text.length > 6 ? 'bold 26px' : 'bold 34px') + ' "Microsoft JhengHei","Noto Sans TC",sans-serif'; // 字數多時縮小字體
  g.textAlign = 'center'; // 文字水平置中
  g.textBaseline = 'middle'; // 文字垂直置中
  g.fillText(text, 128, 34); // 畫出文字
  u.tex.needsUpdate = true; // 通知 three.js 更新貼圖
} // 結束 drawLabel

function makeLabelSprite(text, bg, fg, onTop) { // 建立一個永遠面向攝影機的文字標籤
  const c = document.createElement('canvas'); // 建立畫布
  c.width = 256; // 畫布寬度
  c.height = 64; // 畫布高度
  const tex = new THREE.CanvasTexture(c); // 把畫布轉成貼圖
  tex.encoding = THREE.sRGBEncoding; // 使用 sRGB 色彩編碼
  const mat = new THREE.SpriteMaterial({ map: tex, transparent: true, depthTest: !onTop }); // onTop 為 true 時不被物體遮住
  const s = new THREE.Sprite(mat); // 建立精靈
  s.scale.set(4.4, 1.1, 1); // 標籤大小
  s.userData = { canvas: c, tex: tex, bg: bg, fg: fg }; // 保存重畫需要的資料
  if (onTop) s.renderOrder = 10; // 暱稱最後繪製，確保看得到
  drawLabel(s, text); // 畫上文字
  return s; // 回傳標籤
} // 結束 makeLabelSprite

// ===== 黃黑斜條紋貼圖 =====
function makeStripeTexture() { // 用 canvas 畫出可無縫重複的斜條紋
  const c = document.createElement('canvas'); // 建立畫布元素
  c.width = 128; // 畫布寬度
  c.height = 128; // 畫布高度
  const g = c.getContext('2d'); // 取得 2D 繪圖環境
  g.fillStyle = '#f4c400'; // 底色為警示黃
  g.fillRect(0, 0, 128, 128); // 填滿整張畫布
  g.fillStyle = '#1b1b1b'; // 條紋顏色為黑
  for (let i = -3; i <= 2; i++) { // 畫多條斜帶以確保無縫
    g.beginPath(); // 開始新路徑
    g.moveTo(i * 64, 0); // 斜帶左上角
    g.lineTo(i * 64 + 32, 0); // 斜帶右上角
    g.lineTo(i * 64 + 32 + 128, 128); // 斜帶右下角
    g.lineTo(i * 64 + 128, 128); // 斜帶左下角
    g.closePath(); // 封閉路徑
    g.fill(); // 填滿黑色
  } // 結束迴圈
  const tex = new THREE.CanvasTexture(c); // 把畫布轉成貼圖
  tex.wrapS = THREE.RepeatWrapping; // 水平方向重複
  tex.wrapT = THREE.RepeatWrapping; // 垂直方向重複
  tex.repeat.set(PLATFORM_SIZE / PLATFORM_H, 1); // 讓每格條紋接近正方形
  tex.encoding = THREE.sRGBEncoding; // 使用 sRGB 色彩編碼
  return tex; // 回傳貼圖
} // 結束 makeStripeTexture

// ===== 平台 =====
function makePlatform(cx, cz, stripeTex) { // 建立一塊方形平台
  const side = new THREE.MeshStandardMaterial({ map: stripeTex, roughness: 0.8 }); // 側面：黃黑斜條紋
  const top = new THREE.MeshStandardMaterial({ color: 0xe9eef0, roughness: 0.95 }); // 頂面：淺灰白
  const bottom = new THREE.MeshStandardMaterial({ color: 0x555555 }); // 底面：深灰
  const m = new THREE.Mesh(new THREE.BoxGeometry(PLATFORM_SIZE, PLATFORM_H, PLATFORM_SIZE), [side, side, top, bottom, side, side]); // 六個面依序是 +x -x +y -y +z -z
  m.position.set(cx, TOP_Y - PLATFORM_H / 2, cz); // 讓頂面剛好在 TOP_Y
  m.castShadow = true; // 平台投射陰影到水面
  m.receiveShadow = true; // 平台接收陰影
  threeScene.add(m); // 加入場景
  walkMeshes.push(m); // 登錄為可點擊行走的表面
} // 結束 makePlatform

// ===== 橋（黑色欄杆）=====
function makeBridge(x1, z1, x2, z2) { // 從 (x1,z1) 到 (x2,z2) 建立一座橋
  const len = Math.hypot(x2 - x1, z2 - z1) + 0.4; // 橋長，稍微延伸以便與平台重疊
  const g = new THREE.Group(); // 用群組包住整座橋
  g.position.set((x1 + x2) / 2, 0, (z1 + z2) / 2); // 放在兩端點的中央
  g.rotation.y = Math.atan2(x2 - x1, z2 - z1); // 轉向使橋的長邊對準兩平台
  const deck = makeBox(3, 0.3, len, 0x9a7b5a); // 木色橋面
  deck.position.y = TOP_Y - 0.15; // 橋面頂部與平台頂面齊平
  g.add(deck); // 橋面加入群組
  walkMeshes.push(deck); // 登錄為可點擊行走的表面
  for (const s of [-1, 1]) { // 左右兩側各做一排欄杆
    const topRail = makeBox(0.12, 0.12, len, 0x111111); // 上橫桿（黑色）
    topRail.position.set(s * 1.4, TOP_Y + 1, 0); // 擺在橋側高處
    g.add(topRail); // 加入群組
    const midRail = makeBox(0.1, 0.1, len, 0x111111); // 中橫桿（黑色）
    midRail.position.set(s * 1.4, TOP_Y + 0.5, 0); // 擺在橋側中間高度
    g.add(midRail); // 加入群組
    const n = 6; // 每側立柱的分段數
    for (let i = 0; i <= n; i++) { // 沿橋長排列立柱
      const post = makeBox(0.14, 1, 0.14, 0x111111); // 黑色立柱
      post.position.set(s * 1.4, TOP_Y + 0.5, -len / 2 + 0.2 + i * (len - 0.4) / n); // 平均分布
      g.add(post); // 加入群組
    } // 結束立柱迴圈
  } // 結束左右迴圈
  threeScene.add(g); // 把整座橋加入場景
} // 結束 makeBridge

// ===== 樹 =====
function makeTree(threeBalls) { // threeBalls 為 true 用三顆球，否則單顆大球
  const g = new THREE.Group(); // 樹的群組
  if (threeBalls) { // 款式一：圓柱樹幹 + 三顆大小不同的多面體球
    const trunk = cyl(0.25, 0.35, 2.2, 6, 0x8b5a2b); // 六角形低多邊形樹幹
    trunk.position.y = 1.1; // 樹幹底部貼地
    g.add(trunk); // 加入樹幹
    const b1 = ball(1.7, 1, 0x3fa34d); // 最大的球（下方）
    b1.position.set(0, 2.8, 0); // 擺在樹幹上方
    g.add(b1); // 加入大球
    const b2 = ball(1.3, 1, 0x58bf5f); // 中型的球
    b2.position.set(0.2, 4, -0.1); // 稍微偏移讓外形自然
    g.add(b2); // 加入中球
    const b3 = ball(0.9, 1, 0x7ed67a); // 最小的球（頂端）
    b3.position.set(-0.2, 4.9, 0.1); // 擺在最上方
    g.add(b3); // 加入小球
  } else { // 款式二：圓柱樹幹 + 單顆綠色多面球體
    const trunk = cyl(0.22, 0.3, 1.6, 6, 0x7a4e24); // 較矮的樹幹
    trunk.position.y = 0.8; // 樹幹底部貼地
    g.add(trunk); // 加入樹幹
    const b = ball(1.9, 1, 0x4caf50); // 一顆大的綠色球體
    b.position.set(0, 2.9, 0); // 擺在樹幹上方
    g.add(b); // 加入球體
  } // 結束款式判斷
  return g; // 回傳整棵樹
} // 結束 makeTree

// ===== 長椅 =====
function makeBench() { // 用方塊拼出長椅
  const g = new THREE.Group(); // 長椅群組
  const seat = makeBox(2.2, 0.15, 0.7, 0xc58b4e); // 椅面
  seat.position.y = 0.55; // 椅面高度
  g.add(seat); // 加入椅面
  const back = makeBox(2.2, 0.6, 0.12, 0xc58b4e); // 椅背
  back.position.set(0, 0.95, -0.3); // 椅背在椅面後方
  g.add(back); // 加入椅背
  for (const s of [-1, 1]) { // 左右各一隻椅腳
    const leg = makeBox(0.12, 0.5, 0.6, 0x333333); // 深灰色椅腳
    leg.position.set(s * 0.9, 0.25, 0); // 擺在椅面下方兩端
    g.add(leg); // 加入椅腳
  } // 結束椅腳迴圈
  return g; // 回傳長椅
} // 結束 makeBench

// ===== 路燈 =====
function makeLamp() { // 用圓柱與球拼出路燈
  const g = new THREE.Group(); // 路燈群組
  const base = cyl(0.25, 0.32, 0.3, 6, 0x444444); // 底座
  base.position.y = 0.15; // 底座貼地
  g.add(base); // 加入底座
  const pole = cyl(0.08, 0.1, 3.6, 6, 0x222222); // 燈柱
  pole.position.y = 2.1; // 燈柱立在底座上
  g.add(pole); // 加入燈柱
  const head = ball(0.4, 1, 0xfff3b0); // 燈泡（小球）
  head.material.emissive.set(0xffe58a); // 設定發光顏色
  head.material.emissiveIntensity = 0.4; // 白天的發光強度（夜晚會調高）
  head.position.y = 4.05; // 燈泡在柱頂
  g.add(head); // 加入燈泡
  lampHeads.push(head); // 登錄到 lampHeads，夜晚時一起發光
  const cap = cyl(0.1, 0.5, 0.25, 6, 0x222222); // 燈罩
  cap.position.y = 4.4; // 燈罩蓋在燈泡上
  g.add(cap); // 加入燈罩
  const pl = new THREE.PointLight(0xffd27a, 0, 16, 2); // 點光源，白天強度為 0
  pl.position.set(0, 4.05, 0); // 光源放在燈泡位置
  g.add(pl); // 加入群組
  lampLights.push(pl); // 登錄光源，夜晚時調亮
  return g; // 回傳路燈
} // 結束 makeLamp

// ===== 校園建築 =====
function addWindows(parent, width, rows, cols, y0, dy, zFace, rotY) { // 在建築的某一面排出窗戶格
  const sub = new THREE.Group(); // 窗戶群組
  sub.rotation.y = rotY; // 旋轉到指定牆面
  for (let r = 0; r < rows; r++) { // 逐列
    for (let c = 0; c < cols; c++) { // 逐欄
      const w = new THREE.Mesh(windowGeo, windowMat); // 共用幾何體與材質（夜晚一起亮燈）
      w.position.set((c - (cols - 1) / 2) * (width / cols), y0 + r * dy, zFace); // 排成格狀
      sub.add(w); // 加入群組
    } // 結束欄迴圈
  } // 結束列迴圈
  parent.add(sub); // 窗戶群組掛到建築上
} // 結束 addWindows

function makeDept() { // 系館：兩層樓的磚色建築
  const g = new THREE.Group(); // 建築群組
  const body = makeBox(4, 4.6, 4, 0xd9c9a8); // 主體
  body.position.y = 2.3; // 主體貼地
  g.add(body); // 加入主體
  const roof = makeBox(4.4, 0.25, 4.4, 0x8a7a62); // 屋頂板
  roof.position.y = 4.72; // 屋頂高度
  g.add(roof); // 加入屋頂
  const door = makeBox(1, 1.5, 0.1, 0x6b4a2f); // 大門
  door.position.set(0, 0.75, 2.03); // 門在正面中央
  g.add(door); // 加入大門
  const sign = makeBox(2.6, 0.5, 0.1, 0x2b5d8a); // 門上方的藍色招牌
  sign.position.set(0, 1.95, 2.03); // 招牌位置
  g.add(sign); // 加入招牌
  addWindows(g, 4, 2, 3, 2.9, 1.1, 2.03, 0); // 正面（+z）窗戶
  addWindows(g, 4, 3, 3, 1.3, 1.2, 2.03, Math.PI / 2); // 右側（+x）窗戶
  const label = makeLabelSprite('資訊系館', 'rgba(43,93,138,0.92)', '#ffffff', false); // 看板
  label.position.set(0, 6.3, 0); // 看板浮在屋頂上方
  g.add(label); // 加入看板
  return g; // 回傳建築
} // 結束 makeDept

function makeLibrary() { // 圖書館：柱廊、三角楣與圓頂
  const g = new THREE.Group(); // 建築群組
  const body = makeBox(4, 3.8, 3.6, 0xeadfce); // 主體
  body.position.y = 1.9; // 主體貼地
  g.add(body); // 加入主體
  const step = makeBox(3.4, 0.25, 0.9, 0xcfc7b8); // 門前台階
  step.position.set(0, 0.125, 2.2); // 台階位置
  g.add(step); // 加入台階
  for (let i = 0; i < 4; i++) { // 四根圓柱
    const col = cyl(0.18, 0.18, 3.3, 8, 0xfaf6ec); // 白色圓柱
    col.position.set(-1.35 + i * 0.9, 1.9, 2.1); // 排在正面前方
    g.add(col); // 加入圓柱
  } // 結束圓柱迴圈
  const beam = makeBox(3.8, 0.35, 0.9, 0xcfc7b8); // 柱頂橫樑
  beam.position.set(0, 3.7, 2.05); // 橫樑位置
  g.add(beam); // 加入橫樑
  const geo = new THREE.CylinderGeometry(1, 1, 3.8, 3); // 三稜柱做三角楣
  geo.rotateZ(Math.PI / 2); // 讓長軸朝向左右
  geo.rotateX(-Math.PI / 2); // 讓三角形尖端朝上
  const pediment = makeMesh(geo, 0xe2d8c5); // 三角楣網格
  pediment.position.set(0, 4.4, 2.05); // 放在橫樑上方
  g.add(pediment); // 加入三角楣
  const dome = ball(1.2, 1, 0x7fb7a4); // 銅綠色圓頂（半顆露出）
  dome.position.set(0, 3.8, -0.4); // 圓頂位置
  g.add(dome); // 加入圓頂
  addWindows(g, 3.6, 2, 2, 1.4, 1.4, 2.03, Math.PI / 2); // 右側（+x）窗戶
  const label = makeLabelSprite('圖書館', 'rgba(60,110,90,0.92)', '#ffffff', false); // 看板
  label.position.set(0, 6.3, 0.5); // 看板浮在上方
  g.add(label); // 加入看板
  return g; // 回傳建築
} // 結束 makeLibrary

function makeCafeteria() { // 學生餐廳：矮建築加紅白遮陽棚
  const g = new THREE.Group(); // 建築群組
  const body = makeBox(4, 2.6, 3.2, 0xf4e3c1); // 主體
  body.position.y = 1.3; // 主體貼地
  g.add(body); // 加入主體
  const door = makeBox(0.9, 1.5, 0.1, 0x6b4a2f); // 大門
  door.position.set(0, 0.75, 1.63); // 門在正面中央
  g.add(door); // 加入大門
  for (let i = 0; i < 6; i++) { // 六條紅白相間的遮陽棚
    const st = makeBox(0.7, 0.12, 1.2, i % 2 === 0 ? 0xd64545 : 0xffffff); // 條紋棚布
    st.position.set((i - 2.5) * 0.72, 2.35, 2.15); // 排在門前上方
    st.rotation.x = 0.25; // 前端微微下傾
    g.add(st); // 加入棚布
  } // 結束條紋迴圈
  addWindows(g, 4, 1, 2, 1.5, 1, 1.63, 0); // 正面（+z）窗戶
  addWindows(g, 3.2, 1, 2, 1.5, 1, 2.03, Math.PI / 2); // 右側（+x）窗戶
  const label = makeLabelSprite('學生餐廳', 'rgba(200,90,50,0.92)', '#ffffff', false); // 看板
  label.position.set(0, 4.2, 0.4); // 看板浮在上方
  g.add(label); // 加入看板
  return g; // 回傳建築
} // 結束 makeCafeteria

function makeTrack() { // 操場：橢圓跑道、草地與中圈
  const g = new THREE.Group(); // 操場群組
  const track = noShadow(cyl(5.5, 5.5, 0.06, 28, 0xc4573a)); // 紅褐色跑道
  track.scale.set(1, 1, 0.78); // 壓成橢圓
  track.position.y = 0.03; // 貼在平台頂面上（群組已放在頂面高度）
  g.add(track); // 加入跑道
  const field = noShadow(cyl(4.2, 4.2, 0.06, 28, 0x58b05a)); // 綠色草地
  field.scale.set(1, 1, 0.78); // 同樣壓成橢圓
  field.position.y = 0.06; // 比跑道略高
  g.add(field); // 加入草地
  const ring = noShadow(makeMesh(new THREE.RingGeometry(1, 1.15, 20), 0xffffff)); // 白色中圈線
  ring.rotation.x = -Math.PI / 2; // 平放在草地上
  ring.position.y = 0.1; // 比草地略高
  g.add(ring); // 加入中圈
  const label = makeLabelSprite('操場', 'rgba(70,130,70,0.92)', '#ffffff', false); // 看板
  label.position.set(0, 3.2, 0); // 看板浮在操場上方
  g.add(label); // 加入看板
  return g; // 回傳操場
} // 結束 makeTrack

function makeHoop() { // 籃球架
  const g = new THREE.Group(); // 籃球架群組
  const pole = cyl(0.08, 0.1, 3.2, 6, 0x555555); // 立柱
  pole.position.y = 1.6; // 立柱貼地
  g.add(pole); // 加入立柱
  const board = makeBox(1.1, 0.7, 0.08, 0xffffff); // 籃板
  board.position.set(0, 3.1, 0.3); // 籃板位置
  g.add(board); // 加入籃板
  const rim = makeMesh(new THREE.TorusGeometry(0.25, 0.03, 6, 10), 0xff6600); // 橘色籃框
  rim.rotation.x = Math.PI / 2; // 讓籃框水平
  rim.position.set(0, 2.85, 0.6); // 籃框位置
  g.add(rim); // 加入籃框
  return g; // 回傳籃球架
} // 結束 makeHoop

function makeTable() { // 餐桌加遮陽傘
  const g = new THREE.Group(); // 桌子群組
  const leg = cyl(0.1, 0.1, 0.8, 6, 0x444444); // 桌腳
  leg.position.y = 0.4; // 桌腳貼地
  g.add(leg); // 加入桌腳
  const topPlate = cyl(0.9, 0.9, 0.1, 10, 0xf2f2f2); // 圓桌面
  topPlate.position.y = 0.85; // 桌面高度
  g.add(topPlate); // 加入桌面
  const pole = cyl(0.05, 0.05, 2.1, 6, 0x666666); // 傘柱
  pole.position.y = 1.05; // 傘柱位置
  g.add(pole); // 加入傘柱
  const umb = makeMesh(new THREE.ConeGeometry(1.3, 0.6, 8), 0xf39c12); // 橘色傘面
  umb.position.y = 2.3; // 傘面位置
  g.add(umb); // 加入傘面
  return g; // 回傳餐桌
} // 結束 makeTable

function makeItem(type) { // 依字串名稱建立道具
  if (type === 'treeA') return makeTree(true); // 三球樹
  if (type === 'treeB') return makeTree(false); // 單球樹
  if (type === 'bench') return makeBench(); // 長椅
  if (type === 'dept') return makeDept(); // 系館
  if (type === 'lib') return makeLibrary(); // 圖書館
  if (type === 'cafe') return makeCafeteria(); // 學生餐廳
  if (type === 'track') return makeTrack(); // 操場
  if (type === 'hoop') return makeHoop(); // 籃球架
  if (type === 'table') return makeTable(); // 餐桌
  return makeLamp(); // 其餘視為路燈
} // 結束 makeItem

// ===== 人物（共用身體）=====
function addHumanBody(g, shirtColor) { // 在群組內建立身體、頭、手腳，原點在腳底、面向 +z
  const body = makeBox(0.6, 0.9, 0.35, shirtColor); // 身體
  body.position.y = 1.25; // 身體位於腿的上方
  g.add(body); // 加入身體
  const head = ball(0.26, 1, 0xf1c27d); // 頭（球）
  head.position.y = 1.95; // 頭在身體上方
  g.add(head); // 加入頭
  const legs = []; // 儲存兩條腿的樞紐供動畫使用
  const arms = []; // 儲存兩隻手的樞紐
  for (const s of [-1, 1]) { // 左右各一
    const legPivot = new THREE.Group(); // 腿的旋轉樞紐
    legPivot.position.set(s * 0.15, 0.8, 0); // 樞紐在髖部
    const leg = makeBox(0.2, 0.8, 0.22, 0x2c3e50); // 深藍色褲管
    leg.position.y = -0.4; // 腿往下延伸
    legPivot.add(leg); // 腿掛在樞紐上
    g.add(legPivot); // 樞紐加入人物
    legs.push(legPivot); // 記錄樞紐
    const armPivot = new THREE.Group(); // 手臂的旋轉樞紐
    armPivot.position.set(s * 0.4, 1.65, 0); // 樞紐在肩膀
    const arm = makeBox(0.15, 0.7, 0.18, shirtColor); // 與上衣同色的手臂
    arm.position.y = -0.35; // 手臂往下延伸
    armPivot.add(arm); // 手臂掛在樞紐上
    g.add(armPivot); // 樞紐加入人物
    arms.push(armPivot); // 記錄樞紐
  } // 結束左右迴圈
  return { legs: legs, arms: arms }; // 回傳可動畫的部件
} // 結束 addHumanBody

function makeWalker(shirtColor) { // 建立走路的 NPC
  const g = new THREE.Group(); // 路人群組
  const p = addHumanBody(g, shirtColor); // 建立身體
  return { group: g, legs: p.legs, arms: p.arms, wheels: [] }; // 回傳外觀與動畫部件
} // 結束 makeWalker

function makeBiker(bodyColor) { // 建立騎機車的 NPC，面向 +z
  const g = new THREE.Group(); // 整台機車群組
  const wheels = []; // 儲存兩個輪子樞紐
  for (const z of [-0.7, 0.7]) { // 前後輪
    const pivot = new THREE.Group(); // 輪子的旋轉樞紐
    pivot.position.set(0, 0.45, z); // 輪子位置
    const tire = cyl(0.45, 0.45, 0.15, 8, 0x222222); // 八邊形輪胎
    tire.rotation.z = Math.PI / 2; // 讓圓柱軸線朝向左右
    pivot.add(tire); // 輪胎掛上樞紐
    const mark = makeBox(0.17, 0.1, 0.1, 0xdddddd); // 白色標記讓人看出輪子在轉
    mark.position.y = 0.38; // 標記靠近輪緣
    pivot.add(mark); // 標記掛上樞紐
    g.add(pivot); // 加入機車
    wheels.push(pivot); // 記錄輪子
  } // 結束輪子迴圈
  const frame = makeBox(0.3, 0.35, 1.5, 0xd32f2f); // 紅色車身
  frame.position.y = 0.8; // 車身高度
  g.add(frame); // 加入車身
  const seat = makeBox(0.35, 0.15, 0.55, 0x222222); // 座墊
  seat.position.set(0, 1.05, -0.2); // 座墊位置
  g.add(seat); // 加入座墊
  const handle = makeBox(0.8, 0.08, 0.08, 0x222222); // 把手
  handle.position.set(0, 1.3, 0.65); // 把手在車頭
  g.add(handle); // 加入把手
  const torso = makeBox(0.5, 0.7, 0.3, bodyColor); // 騎士身體
  torso.position.set(0, 1.5, -0.2); // 坐在座墊上
  g.add(torso); // 加入身體
  const head = ball(0.28, 1, 0xffc107); // 黃色安全帽（球）
  head.position.set(0, 2.1, -0.15); // 頭在身體上方
  g.add(head); // 加入頭
  for (const s of [-1, 1]) { // 左右各一
    const leg = makeBox(0.18, 0.2, 0.7, 0x2c3e50); // 彎曲的大腿（水平）
    leg.position.set(s * 0.28, 1.0, -0.05); // 大腿放在座墊兩側
    g.add(leg); // 加入大腿
    const arm = makeBox(0.12, 0.12, 0.75, bodyColor); // 伸向把手的手臂
    arm.position.set(s * 0.32, 1.5, 0.3); // 手臂位置
    g.add(arm); // 加入手臂
  } // 結束左右迴圈
  return { group: g, legs: [], arms: [], wheels: wheels }; // 回傳外觀與動畫部件
} // 結束 makeBiker

// ===== NPC 移動 =====
function addAgent(parts, points, speed) { // 登錄一個會在多個點之間來回移動的 NPC
  const a = { group: parts.group, legs: parts.legs, arms: parts.arms, wheels: parts.wheels, points: points, idx: 0, dir: 1, speed: speed, phase: Math.random() * 6 }; // NPC 資料
  a.group.position.set(points[0][0], TOP_Y, points[0][1]); // 放在起點
  threeScene.add(a.group); // 加入場景
  agents.push(a); // 記入 NPC 列表
} // 結束 addAgent

function updateAgent(a, dt) { // 每個影格更新一個 NPC
  let next = a.idx + a.dir; // 下一個目標點的索引
  if (next < 0 || next >= a.points.length) { // 已到路徑盡頭
    a.dir *= -1; // 反向
    next = a.idx + a.dir; // 重新計算目標點
  } // 結束盡頭判斷
  const t = a.points[next]; // 目標座標 [x, z]
  const dx = t[0] - a.group.position.x; // x 方向差
  const dz = t[1] - a.group.position.z; // z 方向差
  const dist = Math.hypot(dx, dz); // 與目標的距離
  const step = a.speed * dt; // 這一影格可移動的距離
  if (dist <= step) { // 這一步就能到達
    a.group.position.x = t[0]; // 直接放到目標 x
    a.group.position.z = t[1]; // 直接放到目標 z
    a.idx = next; // 更新目前所在點
  } else { // 還沒到達
    a.group.position.x += dx / dist * step; // 朝目標前進 x
    a.group.position.z += dz / dist * step; // 朝目標前進 z
    a.group.rotation.y = Math.atan2(dx, dz); // 面向行進方向
  } // 結束移動判斷
  const sw = Math.sin(elapsed * a.speed * 2.2 + a.phase) * 0.7; // 擺動角度
  if (a.legs.length === 2) { // 有腿的才做走路動畫
    a.legs[0].rotation.x = sw; // 左腿前後擺
    a.legs[1].rotation.x = -sw; // 右腿反向擺
    a.arms[0].rotation.x = -sw; // 左手與右腿同步
    a.arms[1].rotation.x = sw; // 右手與左腿同步
  } // 結束走路動畫
  for (const w of a.wheels) { // 機車輪子滾動
    w.rotation.x += step / 0.45; // 弧長除以半徑得到轉角
  } // 結束輪子迴圈
} // 結束 updateAgent

// ===== 玩家角色 =====
function sanitizeNick(raw) { // 清理並限制暱稱最多 12 個字
  const clean = String(raw || '').trim(); // 轉字串並去頭尾空白
  const chars = Array.from(clean); // 依 Unicode 字元切分，避免中文字或 emoji 截斷
  const limited = chars.slice(0, MP_MAX_NICK_LEN).join(''); // 最多保留 12 個字
  return limited || '玩家'; // 若為空則回傳預設暱稱
} // 結束 sanitizeNick

function buildPlayerLook() { // 依 playerOpts 重新組出玩家外觀
  const b = player.body; // 玩家外觀群組
  while (b.children.length > 0) b.remove(b.children[0]); // 清掉舊的外觀
  const parts = addHumanBody(b, playerOpts.shirt); // 建立身體（上衣顏色來自設定）
  player.legs = parts.legs; // 記錄腿的樞紐
  player.arms = parts.arms; // 記錄手的樞紐
  const hair = ball(0.29, 1, playerOpts.hair); // 頭髮（略大的球蓋在頭上）
  hair.position.set(0, 2.04, -0.05); // 偏上偏後，露出臉
  hair.scale.set(1, 0.8, 1); // 壓扁成髮型
  b.add(hair); // 加入頭髮
  for (const s of [-1, 1]) { // 左右眼
    const eye = makeBox(0.06, 0.08, 0.04, 0x111111); // 黑色小眼睛
    eye.position.set(s * 0.09, 1.97, 0.26); // 眼睛在臉的正面
    b.add(eye); // 加入眼睛
  } // 結束眼睛迴圈
  if (playerOpts.hat) { // 戴帽子
    const brim = cyl(0.42, 0.42, 0.04, 10, 0x2c3e50); // 帽簷
    brim.position.y = 2.16; // 帽簷高度
    b.add(brim); // 加入帽簷
    const crown = cyl(0.27, 0.27, 0.22, 10, 0x2c3e50); // 帽身
    crown.position.y = 2.28; // 帽身高度
    b.add(crown); // 加入帽身
  } // 結束帽子判斷
  if (playerOpts.backpack) { // 背背包
    const pack = makeBox(0.45, 0.55, 0.22, 0x8d6e4b); // 棕色背包
    pack.position.set(0, 1.3, -0.28); // 背在身體後方
    b.add(pack); // 加入背包
  } // 結束背包判斷
  petObj.group.visible = playerOpts.pet; // 依設定顯示或隱藏寵物
} // 結束 buildPlayerLook

function makePet() { // 用方塊拼出一隻小狗
  const g = new THREE.Group(); // 小狗群組
  const body = makeBox(0.4, 0.3, 0.75, 0xd9a066); // 身體
  body.position.y = 0.5; // 身體高度
  g.add(body); // 加入身體
  const head = makeBox(0.3, 0.3, 0.3, 0xd9a066); // 頭
  head.position.set(0, 0.72, 0.5); // 頭在身體前上方
  g.add(head); // 加入頭
  const snout = makeBox(0.14, 0.12, 0.14, 0x3b2a1a); // 鼻子
  snout.position.set(0, 0.68, 0.7); // 鼻子在頭前方
  g.add(snout); // 加入鼻子
  for (const s of [-1, 1]) { // 左右耳朵
    const ear = makeBox(0.08, 0.14, 0.1, 0x8b5a2b); // 耳朵
    ear.position.set(s * 0.14, 0.92, 0.45); // 耳朵在頭頂兩側
    g.add(ear); // 加入耳朵
  } // 結束耳朵迴圈
  const tail = makeBox(0.07, 0.07, 0.3, 0x8b5a2b); // 尾巴
  tail.position.set(0, 0.62, -0.5); // 尾巴在身體後方
  tail.rotation.x = -0.6; // 尾巴往上翹
  g.add(tail); // 加入尾巴
  const legs = []; // 四條腿的樞紐
  for (const sx of [-1, 1]) { // 左右
    for (const sz of [-1, 1]) { // 前後
      const pv = new THREE.Group(); // 腿的樞紐
      pv.position.set(sx * 0.13, 0.38, sz * 0.27); // 樞紐位置
      const leg = makeBox(0.1, 0.38, 0.1, 0xb9844d); // 腿
      leg.position.y = -0.19; // 腿往下延伸
      pv.add(leg); // 腿掛在樞紐上
      g.add(pv); // 加入小狗
      legs.push(pv); // 記錄樞紐
    } // 結束前後迴圈
  } // 結束左右迴圈
  g.visible = false; // 預設不顯示，勾選後才出現
  return { group: g, legs: legs }; // 回傳小狗
} // 結束 makePet

function createPlayer() { // 建立玩家、寵物與目的地標記
  const g = new THREE.Group(); // 玩家根群組（位置與朝向）
  const body = new THREE.Group(); // 外觀群組（可重建）
  g.add(body); // 外觀掛在根群組下
  const label = makeLabelSprite(playerOpts.nick, 'rgba(255,255,255,0.85)', '#222222', true); // 暱稱標籤
  label.position.set(0, 3.2, 0); // 標籤在頭頂上方
  g.add(label); // 加入標籤
  g.position.set(-9.5, TOP_Y, -9.5); // 起始位置在系館平台上
  threeScene.add(g); // 加入場景
  player = { group: g, body: body, label: label, legs: [], arms: [], path: [], speed: 4.2, stuckT: 0, stuckLast: 1e9, jumpY: 0, vy: 0 }; // 玩家資料（含跳躍高度與垂直速度）
  petObj = makePet(); // 建立寵物
  petObj.group.position.set(-10.5, TOP_Y, -10.5); // 寵物起始位置
  threeScene.add(petObj.group); // 加入場景
  buildPlayerLook(); // 依預設設定組出外觀
  marker = new THREE.Mesh(new THREE.RingGeometry(0.35, 0.5, 16), new THREE.MeshBasicMaterial({ color: 0x2d8cff, side: THREE.DoubleSide, transparent: true, opacity: 0.85 })); // 藍色圓環標記
  marker.rotation.x = -Math.PI / 2; // 平放在地面
  marker.visible = false; // 預設隱藏
  threeScene.add(marker); // 加入場景
} // 結束 createPlayer

// ===== 多人連線：遠端玩家與事件 =====
function createRemotePlayerMesh(nick, shirtHex) { // 建立其他線上玩家的 3D 角色與暱稱標籤
  const g = new THREE.Group(); // 遠端玩家根群組
  const parts = addHumanBody(g, shirtHex || '#3498db'); // 建立身體與四肢
  const label = makeLabelSprite(sanitizeNick(nick), 'rgba(30,41,59,0.88)', '#ffffff', true); // 頭頂暱稱標籤
  label.position.set(0, 3.2, 0); // 放在頭頂上方
  g.add(label); // 加入標籤
  threeScene.add(g); // 加入場景
  return { group: g, label: label, legs: parts.legs, arms: parts.arms, targetX: 0, targetZ: 0, targetYaw: 0, jumpY: 0 }; // 回傳遠端玩家資料
} // 結束 createRemotePlayerMesh

function emitJoin() { // 送出 join（暱稱、角色編號）給伺服器
  if (!socket || !socket.connected) return; // 尚未連線則略過
  playerOpts.nick = sanitizeNick(playerOpts.nick); // 確保暱稱最多 12 個字
  drawLabel(player.label, playerOpts.nick); // 更新自己頭頂暱稱
  socket.emit('join', { // 傳送 join 事件
    nickname: playerOpts.nick, // 暱稱（最多 12 字）
    characterId: Number(playerOpts.characterId) || 0, // 角色編號
    shirt: playerOpts.shirt // 延伸欄位：上衣顏色
  }); // 結束 emit
} // 結束 emitJoin

function emitMove(force) { // 檢查範圍後送出 move（x、z、面向）
  if (!socket || !socket.connected || !player) return; // 未連線或玩家尚未建立
  const now = performance.now(); // 取得目前高精度時間
  if (!force && now - lastMoveEmitAt < MP_MOVE_INTERVAL_MS) return; // 節流避免過於頻繁發送
  const cx = Math.min(MP_POS_LIMIT, Math.max(-MP_POS_LIMIT, Number(player.group.position.x) || 0)); // 限制 x 範圍
  const cz = Math.min(MP_POS_LIMIT, Math.max(-MP_POS_LIMIT, Number(player.group.position.z) || 0)); // 限制 z 範圍
  const cyaw = Number(player.group.rotation.y) || 0; // 取得面向角度
  const key = `${cx.toFixed(2)},${cz.toFixed(2)},${cyaw.toFixed(2)}`; // 組成位置簽名
  if (!force && key === lastSentMoveKey) return; // 位置與面向未變則不重複送出
  lastSentMoveKey = key; // 記錄最新位置簽名
  lastMoveEmitAt = now; // 更新發送時間
  socket.emit('move', { // 送出 move 事件
    x: cx, // X 座標
    z: cz, // Z 座標
    yaw: cyaw, // 面向角度
    jumpY: Math.max(0, Number(player.jumpY) || 0) // 跳躍高度
  }); // 結束 emit
} // 結束 emitMove

function emitProgress(nextCorrect, nextFirstTry) { // 檢查範圍後送出 progress（答對題數、第一次就答對題數）
  if (!socket || !socket.connected) return; // 未連線則略過
  const c = Math.min(6, Math.max(0, Math.floor(Number(nextCorrect) || 0))); // 限制答對題數 0 ~ 6
  const f = Math.min(c, Math.max(0, Math.floor(Number(nextFirstTry) || 0))); // 限制首次答對題數 0 ~ c
  correctCount = c; // 更新本機答對題數
  firstTryCorrectCount = f; // 更新本機首次答對題數
  refreshProgressUI(); // 更新面板顯示
  socket.emit('progress', { // 送出 progress 事件
    correctCount: correctCount, // 答對題數
    firstTryCorrectCount: firstTryCorrectCount // 第一次就答對題數
  }); // 結束 emit
} // 結束 emitProgress

function emitTeacherReset(key) { // 送出老師重設密碼（TEACHER_KEY）
  if (!socket || !socket.connected) { // 未連線提示
    mpStatusText = '尚未連線到伺服器，無法重設'; // 更新狀態
    refreshProgressUI(); // 刷新顯示
    return; // 中止
  } // 結束判斷
  const trimmedKey = String(key || '').trim(); // 去除多餘空白
  if (!trimmedKey) { // 未輸入密碼
    mpStatusText = '請先輸入老師密碼'; // 更新狀態
    refreshProgressUI(); // 刷新顯示
    return; // 中止
  } // 結束判斷
  socket.emit('reset', { key: trimmedKey }); // 送出 reset 事件與密碼
} // 結束 emitTeacherReset

function syncRemotePlayers(positions) { // 依伺服器每 0.1 秒廣播的位置同步遠端玩家
  if (!Array.isArray(positions)) return; // 確保為陣列
  const activeIds = new Set(); // 記錄本輪仍在線上的遠端玩家 ID
  for (const p of positions) { // 走訪每位玩家資料
    if (!p || !p.id || p.id === mySocketId) continue; // 跳過自己或無效資料
    activeIds.add(p.id); // 標記為在線
    let rp = remotePlayers.get(p.id); // 查詢既有遠端玩家物件
    if (!rp) { // 若尚未建立則新增
      const fallbackColor = ['#3498db', '#2ecc71', '#9b59b6', '#e67e22', '#1abc9c'][Math.abs(Number(p.characterId) || 0) % 5]; // 依角色編號挑顏色
      rp = createRemotePlayerMesh(p.nickname, p.shirt || fallbackColor); // 建立 3D 角色
      rp.group.position.set(Number(p.x) || 0, TOP_Y, Number(p.z) || 0); // 設初始位置
      rp.targetX = Number(p.x) || 0; // 設目標 X
      rp.targetZ = Number(p.z) || 0; // 設目標 Z
      rp.targetYaw = Number(p.yaw) || 0; // 設目標面向
      remotePlayers.set(p.id, rp); // 存入 Map
    } else { // 已存在則更新暱稱與目標座標
      drawLabel(rp.label, sanitizeNick(p.nickname)); // 同步暱稱標籤
      rp.targetX = Math.min(MP_POS_LIMIT, Math.max(-MP_POS_LIMIT, Number(p.x) || 0)); // 更新目標 X
      rp.targetZ = Math.min(MP_POS_LIMIT, Math.max(-MP_POS_LIMIT, Number(p.z) || 0)); // 更新目標 Z
      rp.targetYaw = Number(p.yaw) || 0; // 更新目標面向
      rp.jumpY = Math.max(0, Number(p.jumpY) || 0); // 更新跳躍高度
    } // 結束判斷
  } // 結束迴圈
  for (const [id, rp] of remotePlayers.entries()) { // 移除已離線的玩家
    if (!activeIds.has(id)) { // 不在最新線上名單中
      threeScene.remove(rp.group); // 從場景移除
      remotePlayers.delete(id); // 從 Map 刪除
    } // 結束判斷
  } // 結束迴圈
} // 結束 syncRemotePlayers

function updateRemotePlayers(dt) { // 每影格平滑插值移動遠端玩家並播放走路動畫
  for (const rp of remotePlayers.values()) { // 走訪所有遠端玩家
    const dx = rp.targetX - rp.group.position.x; // X 差值
    const dz = rp.targetZ - rp.group.position.z; // Z 差值
    const dist = Math.hypot(dx, dz); // 水平距離
    const lerpFactor = Math.min(1, dt * 14); // 插值係數
    rp.group.position.x += dx * lerpFactor; // 平滑移動 X
    rp.group.position.z += dz * lerpFactor; // 平滑移動 Z
    rp.group.position.y = TOP_Y + (rp.jumpY || 0); // 同步跳躍高度
    rp.group.rotation.y = rp.targetYaw; // 同步面向角度
    if (dist > 0.04) { // 移動中播放四肢擺動
      const sw = Math.sin(elapsed * 9.5) * 0.7; // 擺動角度
      rp.legs[0].rotation.x = sw; // 左腿
      rp.legs[1].rotation.x = -sw; // 右腿
      rp.arms[0].rotation.x = -sw; // 左手
      rp.arms[1].rotation.x = sw; // 右手
    } else { // 靜止時四肢回正
      rp.legs[0].rotation.x = 0; // 左腿回正
      rp.legs[1].rotation.x = 0; // 右腿回正
      rp.arms[0].rotation.x = 0; // 左手回正
      rp.arms[1].rotation.x = 0; // 右手回正
    } // 結束判斷
  } // 結束迴圈
} // 結束 updateRemotePlayers

function renderLeaderboardUI() { // 更新右上角即時排行榜面板
  if (!rankPanel) return; // 面板尚未建立則略過
  let html = '<div style="font-weight:bold;color:#f59e0b;margin-bottom:4px;">即時排行榜（6題全對）</div>'; // 排行榜標題
  if (!rankList || rankList.length === 0) { // 目前無人上榜
    html += '<div style="color:#cbd5e1;font-size:12px;">尚無人完成六題</div>'; // 空榜提示
  } else { // 逐筆列出名次、暱稱、用時與首次答對數
    for (const item of rankList) { // 走訪排行榜
      const sec = (Number(item.elapsedMs || 0) / 1000).toFixed(2); // 毫秒轉秒數
      const isMe = item.id === mySocketId; // 判斷是否為自己
      html += `<div style="font-size:12px;margin:2px 0;color:${isMe ? '#34d399' : '#ffffff'};">#${item.rank} ${sanitizeNick(item.nickname)} · ${sec}s (首對${item.firstTryCorrectCount || 0})</div>`; // 單列排名
    } // 結束迴圈
  } // 結束判斷
  rankPanel.html(html); // 寫入 HTML
} // 結束 renderLeaderboardUI

function initSocketIO() { // 初始化 Socket.IO 連線與事件監聽
  if (typeof io === 'undefined') { // 若未載入 socket.io client
    mpStatusText = '未載入 Socket.IO Client'; // 顯示提示
    return; // 中止
  } // 結束判斷
  socket = SERVER_URL ? io(SERVER_URL) : io(); // 建立 Socket.IO 連線
  socket.on('connect', () => { // 連線成功
    mySocketId = socket.id; // 記錄自己的 socket id
    mpStatusText = '已連線多人伺服器'; // 更新狀態
    refreshProgressUI(); // 刷新顯示
    emitJoin(); // 送出 join
    emitMove(true); // 同步初始位置
  }); // 結束 connect
  socket.on('disconnect', () => { // 斷線通知
    mpStatusText = '與伺服器中斷連線'; // 更新狀態
    refreshProgressUI(); // 刷新顯示
  }); // 結束 disconnect
  socket.on('joined', (data) => { // 伺服器確認加入
    if (data && data.id) mySocketId = data.id; // 記錄 id
  }); // 結束 joined
  socket.on('positions', (positions) => { // 每 0.1 秒收到的全體玩家位置
    syncRemotePlayers(positions); // 更新遠端玩家
  }); // 結束 positions
  socket.on('rank', (ranks) => { // 排行榜變化廣播
    rankList = Array.isArray(ranks) ? ranks : []; // 更新排行榜陣列
    renderLeaderboardUI(); // 重繪排行榜
  }); // 結束 rank
  socket.on('completed', (res) => { // 自己六題全對時的伺服器結算
    const sec = (Number(res.elapsedMs || 0) / 1000).toFixed(2); // 換算秒數
    mpStatusText = `六題全對！第 ${res.rankOrder} 名（${sec}s）`; // 顯示完成名次與用時
    refreshProgressUI(); // 刷新顯示
  }); // 結束 completed
  socket.on('reset_result', (res) => { // 老師重設局數的回應
    if (!res) return; // 忽略空回應
    mpStatusText = res.message || (res.ok ? '已開啟新一局' : '重設失敗'); // 顯示結果訊息
    if (res.ok) { // 重設成功時清空本機進度並回到起點
      correctCount = 0; // 答對題數歸零
      firstTryCorrectCount = 0; // 首次答對題數歸零
      player.group.position.set(-9.5, TOP_Y, -9.5); // 回到系館起點
      player.path = []; // 清除自動尋路
      emitMove(true); // 立即同步新位置
    } // 結束判斷
    refreshProgressUI(); // 刷新顯示
  }); // 結束 reset_result
} // 結束 initSocketIO

// ===== 障礙物與路徑 =====
function addObstacle(x, z, hw, hd) { // 登錄一個矩形障礙物
  obstacles.push({ x: x, z: z, hw: hw, hd: hd }); // 存入清單
} // 結束 addObstacle

function pushOut(pos, r) { // 把位置推出所有障礙物
  for (const o of obstacles) { // 逐一檢查
    const ox = o.hw + r; // 擴大後的半寬（加上角色半徑）
    const oz = o.hd + r; // 擴大後的半深
    const dx = pos.x - o.x; // 與障礙中心的 x 差
    const dz = pos.z - o.z; // 與障礙中心的 z 差
    if (Math.abs(dx) < ox && Math.abs(dz) < oz) { // 位置落在障礙範圍內
      const px = ox - Math.abs(dx); // x 方向的穿入深度
      const pz = oz - Math.abs(dz); // z 方向的穿入深度
      if (px < pz) pos.x += (dx >= 0 ? 1 : -1) * px; // 往較淺的方向推出
      else pos.z += (dz >= 0 ? 1 : -1) * pz; // 或沿 z 方向推出
    } // 結束範圍判斷
  } // 結束迴圈
} // 結束 pushOut

function platIndex(sx, sz) { // 由正負號取得平台編號
  return (sz > 0 ? 2 : 0) + (sx > 0 ? 1 : 0); // 0=左上 1=右上 2=左下 3=右下
} // 結束 platIndex

function zonesOf(x, z) { // 回傳此點所在的平台編號（在橋上則回傳兩端平台）
  for (let i = 0; i < 4; i++) { // 逐一檢查四塊平台
    if (Math.abs(x - CENTERS[i][0]) <= PLATFORM_SIZE / 2 + 0.01 && Math.abs(z - CENTERS[i][1]) <= PLATFORM_SIZE / 2 + 0.01) return [i]; // 落在平台上
  } // 結束迴圈
  const sx = x > 0 ? 1 : -1; // x 的正負號
  const sz = z > 0 ? 1 : -1; // z 的正負號
  if (Math.abs(x) < HALF_GAP - PLATFORM_SIZE / 2) return [platIndex(-1, sz), platIndex(1, sz)]; // 橋沿 x 方向，連接左右平台
  return [platIndex(sx, -1), platIndex(sx, 1)]; // 橋沿 z 方向，連接前後平台
} // 結束 zonesOf

function ringRoute(a, b) { // 在平台環上找出 a 到 b 的最短路線
  const ia = RING.indexOf(a); // a 在環上的位置
  const ib = RING.indexOf(b); // b 在環上的位置
  const f = (ib - ia + 4) % 4; // 順時針步數
  const route = [a]; // 路線從 a 開始
  if (f <= 4 - f) { // 順時針較短或相同
    for (let k = 1; k <= f; k++) route.push(RING[(ia + k) % 4]); // 依序加入平台
  } else { // 逆時針較短
    for (let k = 1; k <= 4 - f; k++) route.push(RING[(ia - k + 4) % 4]); // 依序加入平台
  } // 結束方向判斷
  return route; // 回傳平台編號列表
} // 結束 ringRoute

function computePath(sx, sz, tx, tz) { // 計算從起點到終點的路徑點（保證走在平台與橋上）
  const zs = zonesOf(sx, sz); // 起點所在區域
  const zt = zonesOf(tx, tz); // 終點所在區域
  if (zs.length === 1 && zt.length === 1 && zs[0] === zt[0]) return [[tx, tz]]; // 同一塊平台，直線走
  if (zs.length === 2 && zt.length === 2 && zs[0] === zt[0] && zs[1] === zt[1]) return [[tx, tz]]; // 同一座橋，直線走
  let best = null; // 最佳路線
  let bestCost = 1e9; // 最佳成本
  for (const a of zs) { // 嘗試起點旁的每個平台
    for (const b of zt) { // 嘗試終點旁的每個平台
      const route = ringRoute(a, b); // 平台之間的路線
      const cost = Math.hypot(CENTERS[a][0] - sx, CENTERS[a][1] - sz) + (route.length - 1) * HALF_GAP * 2 + Math.hypot(CENTERS[b][0] - tx, CENTERS[b][1] - tz); // 總距離
      if (cost < bestCost) { bestCost = cost; best = route; } // 記錄較短者
    } // 結束 b 迴圈
  } // 結束 a 迴圈
  const pts = best.map(i => [CENTERS[i][0], CENTERS[i][1]]); // 把平台編號轉成中心座標
  pts.push([tx, tz]); // 最後走到點擊位置
  return pts; // 回傳路徑點
} // 結束 computePath

function setPlayerTarget(x, z) { // 設定玩家要走到的地點
  player.path = computePath(player.group.position.x, player.group.position.z, x, z); // 計算路徑
  player.stuckT = 0; // 重置卡住計時
  player.stuckLast = 1e9; // 重置卡住距離
  marker.position.set(x, TOP_Y + 0.06, z); // 標記放在目的地
} // 結束 setPlayerTarget

function pickGround(clientX, clientY) { // 把畫面座標轉成地面位置並移動
  const ndc = new THREE.Vector2(clientX / window.innerWidth * 2 - 1, -(clientY / window.innerHeight) * 2 + 1); // 轉成標準化座標
  raycaster.setFromCamera(ndc, threeCamera); // 從攝影機射出射線
  const hits = raycaster.intersectObjects(walkMeshes, false); // 只與可行走表面相交
  for (const h of hits) { // 由近到遠
    if (h.point.y > TOP_Y - 0.05) { // 只接受頂面（排除側面）
      setPlayerTarget(h.point.x, h.point.z); // 設定目標
      return; // 完成
    } // 結束判斷
  } // 結束迴圈
} // 結束 pickGround

function typing() { // 是否正在輸入文字（此時不處理快捷鍵）
  const ae = document.activeElement; // 目前取得焦點的元素
  return !!(ae && ae.tagName === 'INPUT' && (ae.type === 'text' || ae.type === 'password')); // 焦點在文字或密碼框就回傳 true
} // 結束 typing

function isWalkable(x, z) { // 判斷某位置是否在平台或橋上（避免走進水裡）
  for (let i = 0; i < 4; i++) { // 檢查四塊平台
    if (Math.abs(x - CENTERS[i][0]) <= PLATFORM_SIZE / 2 - 0.3 && Math.abs(z - CENTERS[i][1]) <= PLATFORM_SIZE / 2 - 0.3) return true; // 在平台內（留邊距）
  } // 結束平台迴圈
  for (const c of [-HALF_GAP, HALF_GAP]) { // 檢查橋
    if (Math.abs(x) <= HALF_GAP - PLATFORM_SIZE / 2 + 0.1 && Math.abs(z - c) <= 1.35) return true; // 沿 x 方向的橋
    if (Math.abs(z) <= HALF_GAP - PLATFORM_SIZE / 2 + 0.1 && Math.abs(x - c) <= 1.35) return true; // 沿 z 方向的橋
  } // 結束橋迴圈
  return false; // 其餘都是水面
} // 結束 isWalkable

function readMoveKeys() { // 讀取 WASD／方向鍵，回傳世界座標的移動方向 [x, z]（依攝影機視角換算）
  if (typing()) return null; // 輸入文字時不移動
  const up = keyIsDown(87) || keyIsDown(38); // W 或 ↑
  const down = keyIsDown(83) || keyIsDown(40); // S 或 ↓
  const left = keyIsDown(65) || keyIsDown(37); // A 或 ←
  const right = keyIsDown(68) || keyIsDown(39); // D 或 →
  const ix = (right ? 1 : 0) - (left ? 1 : 0); // 左右輸入
  const iz = (up ? 1 : 0) - (down ? 1 : 0); // 前後輸入
  if (ix === 0 && iz === 0) return null; // 沒按方向鍵
  const fx = -Math.sin(camYaw); // 畫面「往前」的世界 x 分量
  const fz = -Math.cos(camYaw); // 畫面「往前」的世界 z 分量
  const rx = Math.cos(camYaw); // 畫面「往右」的世界 x 分量
  const rz = -Math.sin(camYaw); // 畫面「往右」的世界 z 分量
  const mx = rx * ix + fx * iz; // 合成世界 x 方向
  const mz = rz * ix + fz * iz; // 合成世界 z 方向
  const l = Math.hypot(mx, mz); // 向量長度
  return [mx / l, mz / l]; // 回傳正規化方向
} // 結束 readMoveKeys

function handleCameraKeys(dt) { // 鍵盤控制視角與縮放
  if (typing()) return; // 輸入文字時不處理
  if (keyIsDown(81)) camYaw += 1.6 * dt; // Q：視角向左轉
  if (keyIsDown(69)) camYaw -= 1.6 * dt; // E：視角向右轉
  if (keyIsDown(90)) viewSize = Math.max(MIN_VIEW, viewSize - 30 * dt); // Z：拉近
  if (keyIsDown(88)) viewSize = Math.min(MAX_VIEW, viewSize + 30 * dt); // X：拉遠
} // 結束 handleCameraKeys

function updatePlayer(dt) { // 每個影格更新玩家
  const g = player.group; // 玩家根群組
  const prevX = g.position.x; // 記錄移動前 X
  const prevZ = g.position.z; // 記錄移動前 Z
  const prevYaw = g.rotation.y; // 記錄移動前朝向
  const kb = readMoveKeys(); // 鍵盤移動方向（沒按則為 null）
  let walking = false; // 是否正在走路（決定手腳動畫）
  if (kb) { // 有按 WASD 或方向鍵
    player.path = []; // 取消滑鼠點擊的路徑
    const step = player.speed * dt; // 本影格移動距離
    const nx = g.position.x + kb[0] * step; // 嘗試移動後的 x
    const nz = g.position.z + kb[1] * step; // 嘗試移動後的 z
    if (isWalkable(nx, nz)) { g.position.x = nx; g.position.z = nz; } // 可走就移動
    else if (isWalkable(nx, g.position.z)) g.position.x = nx; // 否則只沿 x 方向滑動
    else if (isWalkable(g.position.x, nz)) g.position.z = nz; // 或只沿 z 方向滑動
    g.rotation.y = Math.atan2(kb[0], kb[1]); // 面向移動方向
    pushOut(g.position, 0.4); // 不能穿過障礙物
    walking = true; // 播放走路動畫
  } else if (player.path.length > 0) { // 沒按鍵但還有滑鼠路徑要走
    const t = player.path[0]; // 目前的路徑點
    const dx = t[0] - g.position.x; // x 差
    const dz = t[1] - g.position.z; // z 差
    const dist = Math.hypot(dx, dz); // 距離
    const step = player.speed * dt; // 本影格可移動距離
    if (dist <= step) { // 到達路徑點
      g.position.x = t[0]; // 直接放到路徑點 x
      g.position.z = t[1]; // 直接放到路徑點 z
      player.path.shift(); // 換下一個路徑點
      player.stuckT = 0; // 重置卡住計時
      player.stuckLast = 1e9; // 重置卡住距離
    } else { // 還沒到
      g.position.x += dx / dist * step; // 前進 x
      g.position.z += dz / dist * step; // 前進 z
      g.rotation.y = Math.atan2(dx, dz); // 面向行進方向
    } // 結束到達判斷
    pushOut(g.position, 0.4); // 不能穿過障礙物
    if (player.path.length > 0) { // 仍在路上才檢查卡住
      player.stuckT += dt; // 累計時間
      if (player.stuckT > 0.5) { // 每 0.5 秒檢查一次
        const d2 = Math.hypot(player.path[0][0] - g.position.x, player.path[0][1] - g.position.z); // 與目標距離
        if (d2 > player.stuckLast - 0.2) player.path = []; // 幾乎沒前進就放棄這次移動
        player.stuckLast = d2; // 記錄距離
        player.stuckT = 0; // 重置計時
      } // 結束檢查
    } // 結束卡住判斷
    walking = true; // 播放走路動畫
  } // 結束移動判斷
  if (player.jumpY > 0 || player.vy > 0) { // 正在跳躍
    player.vy -= 18 * dt; // 重力
    player.jumpY += player.vy * dt; // 更新高度
    if (player.jumpY <= 0) { player.jumpY = 0; player.vy = 0; } // 落地
  } // 結束跳躍判斷
  g.position.y = TOP_Y + player.jumpY; // 套用跳躍高度
  if (walking) { // 走路時擺動手腳
    const sw = Math.sin(elapsed * player.speed * 2.2) * 0.7; // 擺動角度
    player.legs[0].rotation.x = sw; // 左腿
    player.legs[1].rotation.x = -sw; // 右腿
    player.arms[0].rotation.x = -sw; // 左手
    player.arms[1].rotation.x = sw; // 右手
  } else { // 停下時手腳回正
    for (const p of player.legs.concat(player.arms)) p.rotation.x = 0; // 回到站姿
  } // 結束動畫判斷
  marker.visible = player.path.length > 0; // 移動中才顯示標記
  marker.scale.setScalar(1 + Math.sin(elapsed * 6) * 0.15); // 標記輕微脈動
  if (Math.abs(g.position.x - prevX) > 0.001 || Math.abs(g.position.z - prevZ) > 0.001 || Math.abs(g.rotation.y - prevYaw) > 0.001) { // 若位置或朝向有變化
    emitMove(false); // 節流送出 move 給伺服器
  } // 結束同步判斷
} // 結束 updatePlayer

function updatePet(dt) { // 寵物跟隨玩家
  if (!petObj.group.visible) return; // 沒開寵物就不更新
  const r = player.group.rotation.y; // 玩家朝向
  const tx = player.group.position.x + 0.9 * Math.cos(r) - 1.1 * Math.sin(r); // 玩家後方偏右的 x
  const tz = player.group.position.z - 0.9 * Math.sin(r) - 1.1 * Math.cos(r); // 玩家後方偏右的 z
  const p = petObj.group.position; // 寵物位置
  const dx = tx - p.x; // x 差
  const dz = tz - p.z; // z 差
  const dist = Math.hypot(dx, dz); // 距離
  let sw = 0; // 腿的擺動量
  if (dist > 0.15) { // 距離夠遠才移動
    const step = Math.min(Math.min(dist * 3.5, 7) * dt, dist); // 愈遠跑愈快
    p.x += dx / dist * step; // 前進 x
    p.z += dz / dist * step; // 前進 z
    petObj.group.rotation.y = Math.atan2(dx, dz); // 面向移動方向
    sw = Math.sin(elapsed * 14) * 0.6; // 小跑步的擺動
  } // 結束移動判斷
  pushOut(p, 0.3); // 寵物也不穿過障礙物
  petObj.legs[0].rotation.x = sw; // 左後腿
  petObj.legs[1].rotation.x = -sw; // 左前腿
  petObj.legs[2].rotation.x = -sw; // 右後腿
  petObj.legs[3].rotation.x = sw; // 右前腿
} // 結束 updatePet

// ===== 金幣與答題進度 =====
function refreshScore() { // 更新畫面上的分數
  if (scoreDiv) scoreDiv.html('金幣分數：' + score); // 顯示最新分數
} // 結束 refreshScore

function refreshProgressUI() { // 更新答題進度與多人連線狀態文字
  if (progressDiv) { // 若元素已建立
    progressDiv.html(`答題進度：${correctCount} / 6 題（首對 ${firstTryCorrectCount}）<br><span style="font-size:11px;color:#2563eb;">${mpStatusText}</span>`); // 顯示進度與連線狀態
  } // 結束判斷
} // 結束 refreshProgressUI

function addCoin(x, z) { // 在指定位置放一枚會旋轉的金幣
  const g = new THREE.Group(); // 金幣群組（用來旋轉與上下浮動）
  const disc = cyl(0.5, 0.5, 0.12, 14, 0xffc400); // 金色圓盤
  disc.material.emissive.set(0x6b4a00); // 微微自發光
  disc.material.metalness = 0.5; // 帶一點金屬感
  disc.rotation.x = Math.PI / 2; // 讓圓盤立起來
  g.add(disc); // 加入圓盤
  g.position.set(x, TOP_Y + 1.2, z); // 懸浮在地面上方
  threeScene.add(g); // 加入場景
  coins.push({ group: g, x: x, z: z, active: true, timer: 0, phase: Math.random() * 6 }); // 記錄金幣
} // 結束 addCoin

function updateCoins(dt) { // 旋轉金幣並檢查是否被撿到
  for (const c of coins) { // 逐一處理
    if (c.active) { // 還在場上
      c.group.rotation.y += dt * 2.5; // 旋轉
      c.group.position.y = TOP_Y + 1.2 + Math.sin(elapsed * 2 + c.phase) * 0.15; // 上下浮動
      const d = Math.hypot(player.group.position.x - c.x, player.group.position.z - c.z); // 與玩家的水平距離
      if (d < 0.9) { // 玩家碰到金幣
        c.active = false; // 金幣消失
        c.group.visible = false; // 隱藏
        c.timer = 12; // 12 秒後重新出現
        score += 10; // 加 10 分
        refreshScore(); // 更新分數顯示
        if (correctCount < 6) { // 撿金幣同步推進答題進度（上限 6 題）
          emitProgress(correctCount + 1, firstTryCorrectCount + 1); // 回報進度給伺服器
        } // 結束判斷
      } // 結束碰撞判斷
    } else { // 已被撿走
      c.timer -= dt; // 倒數重生時間
      if (c.timer <= 0) { c.active = true; c.group.visible = true; } // 時間到就重新出現
    } // 結束狀態判斷
  } // 結束迴圈
} // 結束 updateCoins

// ===== 日夜切換 =====
function mixNum(a, b, t) { // 線性內插
  return a + (b - a) * t; // 回傳 a 到 b 之間的值
} // 結束 mixNum

function updateDayNight(dt) { // 依 N 鍵狀態平滑切換白天與夜晚
  const target = isNight ? 1 : 0; // 目標值
  nightMix += (target - nightMix) * Math.min(1, dt * 3); // 平滑接近目標
  threeScene.background.copy(dayBg).lerp(nightBg, nightMix); // 天空變暗
  threeScene.fog.color.copy(threeScene.background); // 霧色跟著天空
  waterMesh.material.color.copy(dayWater).lerp(nightWater, nightMix); // 水面變暗
  hemiLight.intensity = mixNum(0.75, 0.28, nightMix); // 環境光變弱
  sunLight.intensity = mixNum(0.85, 0.25, nightMix); // 太陽光變成微弱月光
  sunLight.color.copy(daySun).lerp(nightSun, nightMix); // 光色轉為偏藍
  windowMat.emissiveIntensity = nightMix * 1.3; // 建築窗戶亮燈
  for (const h of lampHeads) h.material.emissiveIntensity = mixNum(0.4, 2.2, nightMix); // lampHeads 路燈發光
  for (const l of lampLights) l.intensity = nightMix * 1.6; // 路燈照亮周圍
} // 結束 updateDayNight

// ===== 攝影機 =====
function updateCamera() { // 依 viewSize 與視角更新攝影機位置
  const cp = Math.cos(camPitch); // 俯角的水平分量
  threeCamera.position.set(viewSize * cp * Math.sin(camYaw), viewSize * Math.sin(camPitch), viewSize * cp * Math.cos(camYaw)); // 以球座標放置攝影機
  threeCamera.lookAt(0, TOP_Y, 0); // 看向場景中心
} // 結束 updateCamera

function bindMouse() { // 綁定滑鼠：拖曳轉視角、點擊移動、滾輪縮放
  const el = threeRenderer.domElement; // three.js 的畫布
  el.style.touchAction = 'none'; // 避免觸控時頁面被捲動
  el.addEventListener('contextmenu', e => e.preventDefault()); // 關閉右鍵選單
  el.addEventListener('pointerdown', e => { // 按下滑鼠
    ptr.down = true; // 記錄按下
    ptr.dragged = false; // 尚未拖曳
    ptr.sx = ptr.lx = e.clientX; // 記錄起點 x
    ptr.sy = ptr.ly = e.clientY; // 記錄起點 y
    el.setPointerCapture(e.pointerId); // 拖到畫布外也能持續收到事件
  }); // 結束 pointerdown
  el.addEventListener('pointermove', e => { // 移動滑鼠
    if (!ptr.down) return; // 沒按著就不處理
    if (!ptr.dragged && Math.hypot(e.clientX - ptr.sx, e.clientY - ptr.sy) > 5) ptr.dragged = true; // 移動超過 5px 視為拖曳
    if (ptr.dragged) { // 拖曳中
      camYaw -= (e.clientX - ptr.lx) * 0.006; // 左右拖曳繞著場景轉
      camPitch = Math.min(1.45, Math.max(0.15, camPitch + (e.clientY - ptr.ly) * 0.006)); // 上下拖曳改變俯角
    } // 結束拖曳判斷
    ptr.lx = e.clientX; // 記錄上一次 x
    ptr.ly = e.clientY; // 記錄上一次 y
  }); // 結束 pointermove
  el.addEventListener('pointerup', e => { // 放開滑鼠
    if (ptr.down && !ptr.dragged && e.button === 0) pickGround(e.clientX, e.clientY); // 沒拖曳的左鍵點擊 = 移動
    ptr.down = false; // 結束按下狀態
  }); // 結束 pointerup
  el.addEventListener('wheel', e => { // 滾輪
    viewSize = Math.min(MAX_VIEW, Math.max(MIN_VIEW, viewSize + e.deltaY * 0.03)); // 改變 viewSize 並限制範圍
    e.preventDefault(); // 阻止頁面捲動
  }, { passive: false }); // 結束 wheel
} // 結束 bindMouse

// ===== 初始化場景 =====
function initScene(w, h) { // 由 setup 呼叫
  threeScene = new THREE.Scene(); // 建立場景
  threeScene.background = new THREE.Color(0xcfeaf7); // 淡藍天空背景
  threeScene.fog = new THREE.Fog(0xcfeaf7, 90, 220); // 遠處淡霧與背景融合
  threeRenderer = new THREE.WebGLRenderer({ antialias: true }); // 建立抗鋸齒渲染器
  threeRenderer.setPixelRatio(Math.min(window.devicePixelRatio, 2)); // 限制像素比避免太吃效能
  threeRenderer.setSize(w, h); // 設定畫面大小
  threeRenderer.outputEncoding = THREE.sRGBEncoding; // 輸出使用 sRGB
  threeRenderer.shadowMap.enabled = true; // 啟用陰影
  threeRenderer.shadowMap.type = THREE.PCFSoftShadowMap; // 使用柔和陰影
  document.body.appendChild(threeRenderer.domElement); // 把畫布放進頁面
  threeCamera = new THREE.PerspectiveCamera(40, w / h, 0.1, 500); // 透視攝影機
  updateCamera(); // 設定初始位置
  hemiLight = new THREE.HemisphereLight(0xffffff, 0xaed8ee, 0.75); // 天空與水面反光的半球光
  threeScene.add(hemiLight); // 加入場景
  sunLight = new THREE.DirectionalLight(0xffffff, 0.85); // 太陽光
  sunLight.position.set(25, 45, 15); // 太陽位置
  sunLight.castShadow = true; // 太陽產生陰影
  sunLight.shadow.mapSize.set(2048, 2048); // 陰影貼圖解析度
  sunLight.shadow.camera.left = -45; // 陰影範圍左
  sunLight.shadow.camera.right = 45; // 陰影範圍右
  sunLight.shadow.camera.top = 45; // 陰影範圍上
  sunLight.shadow.camera.bottom = -45; // 陰影範圍下
  sunLight.shadow.camera.near = 1; // 陰影近平面
  sunLight.shadow.camera.far = 140; // 陰影遠平面
  sunLight.shadow.radius = 5; // 陰影邊緣模糊程度（柔和）
  sunLight.shadow.bias = -0.0005; // 避免陰影條紋瑕疵
  threeScene.add(sunLight); // 加入場景
  waterMesh = new THREE.Mesh(new THREE.PlaneGeometry(500, 500), new THREE.MeshStandardMaterial({ color: 0x8fd3f4, roughness: 0.35 })); // 淡藍色水面
  waterMesh.rotation.x = -Math.PI / 2; // 平放成水平面
  waterMesh.receiveShadow = true; // 水面接收平台的陰影
  threeScene.add(waterMesh); // 加入場景
  const stripeTex = makeStripeTexture(); // 建立黃黑斜條紋貼圖
  const layouts = [ // 每塊平台上的道具：[種類, 本地x, 本地z, 旋轉]
    [['dept', -4.75, -4.75, 0], ['treeA', 4.75, -4.75, 0], ['lamp', 4.75, 4.75, 0], ['bench', -4.75, 4.75, 0]], // 系館平台
    [['lib', 4.75, -4.75, 0], ['treeB', -4.75, -4.75, 0], ['lamp', 4.75, 4.75, 0], ['bench', -4.75, 4.75, 0]], // 圖書館平台
    [['track', 0, 0, 0], ['treeA', -4.75, -4.75, 0], ['bench', -4.75, 4.75, 0], ['lamp', 4.75, 4.75, 0], ['hoop', 4.75, -4.75, 0]], // 操場平台
    [['cafe', -4.75, -4.75, 0], ['table', 4.75, -4.75, 0], ['treeB', -4.75, 4.75, 0], ['lamp', 4.75, 4.75, 0]] // 學生餐廳平台
  ]; // 結束 layouts
  const coinSpots = [ // 每塊平台上的金幣本地位置
    [[3, -3], [-3, 3], [3, 3]], // 系館平台
    [[-3, -3], [3, 3], [-3, 3]], // 圖書館平台
    [[-4.8, 0], [4.8, 0], [0, -3.4]], // 操場平台（放在跑道上）
    [[-3, 3], [3, 3], [0, -4.5]] // 學生餐廳平台
  ]; // 結束 coinSpots
  for (let i = 0; i < 4; i++) { // 逐一建立四塊平台
    const cx = CENTERS[i][0]; // 平台中心 x
    const cz = CENTERS[i][1]; // 平台中心 z
    makePlatform(cx, cz, stripeTex); // 建立平台
    for (const it of layouts[i]) { // 擺放此平台的道具
      const obj = makeItem(it[0]); // 依種類建立道具
      obj.position.set(cx + it[1], TOP_Y, cz + it[2]); // 放在平台頂面
      obj.rotation.y = it[3]; // 設定朝向
      threeScene.add(obj); // 加入場景
      if (OBST[it[0]]) addObstacle(cx + it[1], cz + it[2], OBST[it[0]][0], OBST[it[0]][1]); // 有體積的道具登錄成障礙物
    } // 結束道具迴圈
    for (const s of coinSpots[i]) addCoin(cx + s[0], cz + s[1]); // 在平台上放金幣
  } // 結束平台迴圈
  const e = HALF_GAP - PLATFORM_SIZE / 2; // 橋的端點離中心的距離（平台邊緣）
  makeBridge(-e, -HALF_GAP, e, -HALF_GAP); // 系館 ↔ 圖書館
  makeBridge(-e, HALF_GAP, e, HALF_GAP); // 操場 ↔ 學生餐廳
  makeBridge(-HALF_GAP, -e, -HALF_GAP, e); // 系館 ↔ 操場
  makeBridge(HALF_GAP, -e, HALF_GAP, e); // 圖書館 ↔ 學生餐廳
  addAgent(makeWalker(0xe74c3c), [[-17, -12.8], [17, -12.8]], 2.2); // 路人1：沿上方橋走
  addAgent(makeWalker(0x3498db), [[12.8, -17], [12.8, 17]], 2.0); // 路人2：沿右側橋走
  addAgent(makeWalker(0x9b59b6), [[-17, 11.2], [17, 11.2]], 1.8); // 路人3：沿下方橋走
  addAgent(makeWalker(0xf39c12), [[-12.8, -17], [-12.8, 17]], 2.4); // 路人4：沿左側橋走
  addAgent(makeBiker(0x16a085), [[-18, -12], [-5, -12], [5, -12], [18, -12]], 6); // 上方：系館 ↔ 圖書館
  addAgent(makeBiker(0x2980b9), [[12, -18], [12, -5], [12, 5], [12, 18]], 6.5); // 右側：圖書館 ↔ 餐廳
  addAgent(makeBiker(0xc0392b), [[-18, 12], [-5, 12], [5, 12], [18, 12]], 5.5); // 下方：操場 ↔ 餐廳
  addAgent(makeBiker(0x8e44ad), [[-12, -18], [-12, -5], [-12, 5], [-12, 18]], 5.8); // 左側：系館 ↔ 操場
  createPlayer(); // 建立玩家角色、寵物與標記
  bindMouse(); // 綁定滑鼠操作
} // 結束 initScene

// ===== 每影格更新與繪製 =====
function updateScene(dt) { // 由 draw 呼叫
  elapsed += dt; // 累加時間
  for (const a of agents) updateAgent(a, dt); // 更新每個 NPC
  updatePlayer(dt); // 更新玩家
  updateRemotePlayers(dt); // 更新其他線上玩家
  updatePet(dt); // 更新寵物
  updateCoins(dt); // 更新金幣
  updateDayNight(dt); // 更新日夜
  handleCameraKeys(dt); // 處理 Q/E/Z/X 視角按鍵
  updateCamera(); // 依最新視角更新攝影機
} // 結束 updateScene

function renderScene() { // 畫出場景
  threeRenderer.render(threeScene, threeCamera); // 以透視攝影機渲染
} // 結束 renderScene

function resizeScene(w, h) { // 視窗大小改變時呼叫
  threeRenderer.setSize(w, h); // 更新渲染器尺寸
  threeCamera.aspect = w / h; // 更新攝影機長寬比
  threeCamera.updateProjectionMatrix(); // 重新計算投影矩陣
} // 結束 resizeScene

// ===== 角色設定面板與排行榜（p5 DOM）=====
function uiRow(text, ctrl) { // 建立「文字 + 控制項」的一列
  const row = createDiv(); // 一列容器
  row.style('display', 'flex'); // 橫向排列
  row.style('justify-content', 'space-between'); // 兩端對齊
  row.style('align-items', 'center'); // 垂直置中
  row.style('margin', '4px 0'); // 上下間距
  row.parent(uiPanel); // 掛到面板上
  createSpan(text).parent(row); // 放入說明文字
  ctrl.parent(row); // 放入控制項
} // 結束 uiRow

function buildUI() { // 建立面板：暱稱、角色編號、外觀、進度、老師重設與排行榜
  uiPanel = createDiv(); // 面板容器
  uiPanel.style('position', 'fixed'); // 固定在畫面上
  uiPanel.style('top', '12px'); // 距離上方
  uiPanel.style('left', '12px'); // 距離左方
  uiPanel.style('width', '225px'); // 面板寬度
  uiPanel.style('padding', '10px 12px'); // 內距
  uiPanel.style('background', 'rgba(255,255,255,0.88)'); // 半透明白底
  uiPanel.style('border-radius', '10px'); // 圓角
  uiPanel.style('font-family', '"Microsoft JhengHei","Noto Sans TC",sans-serif'); // 字體
  uiPanel.style('font-size', '14px'); // 字級
  uiPanel.style('color', '#222'); // 文字色
  uiPanel.style('z-index', '10'); // 蓋在畫布上方
  const title = createDiv('角色設定'); // 標題
  title.style('font-weight', 'bold'); // 粗體
  title.parent(uiPanel); // 掛到面板
  const nickInput = createInput(playerOpts.nick); // 暱稱輸入框
  nickInput.attribute('maxlength', String(MP_MAX_NICK_LEN)); // 最多 12 個字
  nickInput.style('width', '95px'); // 輸入框寬度
  nickInput.input(() => { // 輸入時即時更新並同步 join
    playerOpts.nick = sanitizeNick(nickInput.value()); // 限制最多 12 字
    drawLabel(player.label, playerOpts.nick); // 重畫頭上的暱稱
    emitJoin(); // 同步給伺服器
  }); // 結束 input 事件
  uiRow('暱稱', nickInput); // 加入面板
  const charSelect = createSelect(); // 角色編號下拉選單
  for (let i = 0; i < 6; i++) charSelect.option(`角色 #${i}`, String(i)); // 0 ~ 5 號角色
  charSelect.selected(String(playerOpts.characterId)); // 預設選中角色
  charSelect.style('width', '95px'); // 選單寬度
  charSelect.changed(() => { // 變更角色編號
    playerOpts.characterId = Number(charSelect.value()) || 0; // 更新角色編號
    emitJoin(); // 同步給伺服器
  }); // 結束 changed 事件
  uiRow('角色編號', charSelect); // 加入面板
  const shirtPicker = createColorPicker(playerOpts.shirt); // 上衣顏色選擇器
  shirtPicker.input(() => { playerOpts.shirt = shirtPicker.value(); buildPlayerLook(); emitJoin(); }); // 改色後重建外觀並同步
  uiRow('上衣顏色', shirtPicker); // 加入面板
  const hairPicker = createColorPicker(playerOpts.hair); // 頭髮顏色選擇器
  hairPicker.input(() => { playerOpts.hair = hairPicker.value(); buildPlayerLook(); }); // 改色後重建外觀
  uiRow('頭髮顏色', hairPicker); // 加入面板
  const hatBox = createCheckbox('戴帽子', false); // 帽子勾選
  hatBox.changed(() => { playerOpts.hat = hatBox.checked(); buildPlayerLook(); }); // 切換後重建外觀
  hatBox.parent(uiPanel); // 掛到面板
  const packBox = createCheckbox('背背包', false); // 背包勾選
  packBox.changed(() => { playerOpts.backpack = packBox.checked(); buildPlayerLook(); }); // 切換後重建外觀
  packBox.parent(uiPanel); // 掛到面板
  const petBox = createCheckbox('帶著寵物', false); // 寵物勾選
  petBox.changed(() => { // 切換寵物
    playerOpts.pet = petBox.checked(); // 記錄設定
    if (playerOpts.pet) petObj.group.position.set(player.group.position.x + 1, TOP_Y, player.group.position.z - 1); // 出現在玩家旁邊
    buildPlayerLook(); // 套用顯示狀態
  }); // 結束 changed 事件
  petBox.parent(uiPanel); // 掛到面板
  scoreDiv = createDiv('金幣分數：0'); // 分數顯示
  scoreDiv.style('font-weight', 'bold'); // 粗體
  scoreDiv.style('margin-top', '6px'); // 與上方間距
  scoreDiv.parent(uiPanel); // 掛到面板
  progressDiv = createDiv(''); // 答題進度與連線狀態
  progressDiv.style('margin-top', '4px'); // 與上方間距
  progressDiv.parent(uiPanel); // 掛到面板
  refreshProgressUI(); // 初始化文字
  const teacherKeyInput = createInput('', 'password'); // 老師重設密碼輸入框
  teacherKeyInput.attribute('placeholder', 'TEACHER_KEY'); // 提示文字
  teacherKeyInput.style('width', '110px'); // 輸入框寬度
  const resetBtn = createButton('重設局數'); // 老師重設按鈕
  resetBtn.mousePressed(() => emitTeacherReset(teacherKeyInput.value())); // 點擊送出 reset
  const resetRow = createDiv(); // 老師重設列
  resetRow.style('display', 'flex'); // 橫向排列
  resetRow.style('justify-content', 'space-between'); // 兩端對齊
  resetRow.style('margin-top', '6px'); // 上方間距
  resetRow.parent(uiPanel); // 掛到面板
  teacherKeyInput.parent(resetRow); // 放入密碼框
  resetBtn.parent(resetRow); // 放入按鈕
  const tip = createDiv('WASD／方向鍵：移動（依視角）<br>點擊地面：走到該處<br>Q/E：轉視角 Z/X：縮放<br>空白鍵：跳 R：重置視角<br>N：切換夜晚 拖曳／滾輪也可轉視角與縮放'); // 操作說明
  tip.style('font-size', '12px'); // 較小字級
  tip.style('color', '#555'); // 灰色文字
  tip.style('margin-top', '6px'); // 與上方間距
  tip.parent(uiPanel); // 掛到面板

  rankPanel = createDiv(''); // 右上角排行榜容器
  rankPanel.style('position', 'fixed'); // 固定位置
  rankPanel.style('top', '12px'); // 距離上方
  rankPanel.style('right', '12px'); // 距離右方
  rankPanel.style('min-width', '210px'); // 最小寬度
  rankPanel.style('padding', '10px 12px'); // 內距
  rankPanel.style('background', 'rgba(15,23,42,0.85)'); // 深色半透明底
  rankPanel.style('border-radius', '10px'); // 圓角
  rankPanel.style('font-family', '"Microsoft JhengHei","Noto Sans TC",sans-serif'); // 字體
  rankPanel.style('z-index', '10'); // 蓋在畫布上方
  renderLeaderboardUI(); // 初始繪製排行榜
} // 結束 buildUI

// ===== p5.js 主程式 =====
function setup() { // p5 啟動時執行一次
  noCanvas(); // 不使用 p5 的畫布，畫面交給 three.js
  initScene(windowWidth, windowHeight); // 建立 three.js 場景
  buildUI(); // 建立角色設定面板與排行榜
  initSocketIO(); // 連接多人遊戲伺服器
} // 結束 setup

function draw() { // p5 每個影格都會呼叫
  const dt = Math.min(deltaTime / 1000, 0.1); // 取得影格間隔（秒），並限制上限避免跳動
  updateScene(dt); // 更新所有物件
  renderScene(); // 繪製 three.js 場景
} // 結束 draw

function keyPressed() { // 鍵盤事件（單次按下）
  if (typing()) return; // 正在輸入文字時不處理快捷鍵
  if (key === 'n' || key === 'N') isNight = !isNight; // N：切換白天與夜晚
  if (key === 'r' || key === 'R') { camYaw = DEFAULT_YAW; camPitch = DEFAULT_PITCH; viewSize = 48; } // R：重置視角
  if (key === ' ') { // 空白鍵：跳躍
    if (player.jumpY === 0) { player.vy = 6.5; player.jumpY = 0.001; emitMove(true); } // 在地面才能起跳並立即同步
    return false; // 避免空白鍵捲動頁面或觸發按鈕
  } // 結束跳躍判斷
} // 結束 keyPressed

function windowResized() { // 視窗大小改變
  resizeScene(windowWidth, windowHeight); // 同步更新 three.js 尺寸
} // 結束 windowResized