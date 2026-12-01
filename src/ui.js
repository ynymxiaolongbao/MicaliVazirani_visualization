(() => {
'use strict';
const PRESETS = [
  { id: 'flower', name: '花を回り込む増加路（14頂点・初期マッチング付き）', text:
`14 14
0 1
1 2
2 3
2 4
3 5
4 6
5 6
3 13
7 8
8 9
9 10
10 11
11 12
12 13
6
1 2
3 5
4 6
8 9
10 11
12 13` },
  { id: 's3', name: 'sample_03（14頂点・petal 2個、長さ13の増加路）', text:
`14 17
0 1
2 3
4 5
6 7
8 9
10 11
1 3
7 9
0 13
6 12
1 2
3 4
0 6
7 8
9 10
5 13
11 12` },
  { id: 's1', name: 'sample_01（7頂点）', text:
`7 8
2 0
0 5
5 6
6 1
1 0
1 3
3 4
1 4` },
  { id: 's2', name: 'sample_02（星形・5頂点）', text:
`5 4
0 1
0 2
0 3
0 4` },
  { id: 'petals3', name: 'petal が 3 個できる例（9頂点・初期マッチング付き）', text:
`9 14
0 2
0 3
1 4
1 7
1 8
2 3
3 4
3 5
3 6
4 5
4 6
5 6
5 8
7 8
3
4 6
2 3
7 8` },
  { id: 'support', name: 'regression_support（5頂点）', text:
`5 6
0 2
0 3
0 4
1 3
1 4
2 4` },
  { id: 'nested', name: 'regression_nested（18頂点）', text:
`18 16
4 15
6 2
17 1
1 4
16 12
14 5
5 0
12 6
9 8
13 2
3 7
14 15
4 0
16 11
10 0
10 13` },
  { id: 'tri', name: '三角形と3本の足（6頂点）', text:
`6 6
0 1
1 2
2 0
0 3
1 4
2 5` },
  { id: 'petersen', name: 'Petersen グラフ（10頂点）', text:
`10 15
0 1
1 2
2 3
3 4
4 0
0 5
1 6
2 7
3 8
4 9
5 7
6 8
7 9
8 5
9 6` },
];
const TYPE_LABEL = { phase: 'フェーズ開始', level: 'BFS・レベル付け', bucket: 'bridge の処理開始', bridge: 'DDFS 開始', 'bridge-skip': 'bridge を飛ばす',
  ddfs: 'DDFS', found: '増加路を検出', findpath: '経路の復元', path: '増加路', augment: '増加', erase: 'topological erase', petal: 'petal 形成', 'phase-end': 'フェーズ終了', done: '完了' };
const PETAL_COLORS = ['#2a9d8f', '#e0a400', '#b15ee8', '#5fa83a', '#e8606a', '#2f9fd8', '#c27c3a', '#7a7fe0'];
const INF = 1e14;
const $ = id => document.getElementById(id);
const ekey = (a, b) => a < b ? a + '-' + b : b + '-' + a;

let G = null, R = null, steps = [], pos = 0, gpos = [], lcache = new Map(), playing = false, timer = null, currentText = '';

// ---------- input ----------
function parseInput(text) {
  const tok = text.trim().split(/\s+/).filter(Boolean);
  if (!tok.length) throw new Error('入力が空です。');
  const nums = tok.map(t => { if (!/^-?\d+$/.test(t)) throw new Error(`整数ではない値があります：「${t}」`); return parseInt(t, 10); });
  let p = 0;
  const need = (what) => { if (p >= nums.length) throw new Error(`${what}が足りません。`); return nums[p++]; };
  const n = need('頂点数 n'), m = need('辺数 m');
  if (n < 1 || n > 60) throw new Error('頂点数 n は 1〜60 にしてください（可視化のための制限）。');
  if (m < 0 || m > 400) throw new Error('辺数 m は 0〜400 にしてください。');
  const edges = [];
  for (let k = 0; k < m; k++) {
    const a = need(`${k + 1} 本目の辺の端点`), b = need(`${k + 1} 本目の辺の端点`);
    if (a < 0 || a >= n || b < 0 || b >= n) throw new Error(`${k + 1} 本目の辺 (${a}, ${b}) の頂点番号が 0〜${n - 1} の範囲外です。`);
    edges.push([a, b]);
  }
  const M = [];
  if (p < nums.length) {
    const k = need('初期マッチングの辺数');
    const used = new Set(), es = new Set(edges.filter(([a, b]) => a !== b).map(([a, b]) => ekey(a, b)));
    for (let j = 0; j < k; j++) {
      const a = need('初期マッチングの辺'), b = need('初期マッチングの辺');
      if (!es.has(ekey(a, b))) throw new Error(`初期マッチングの辺 (${a}, ${b}) はグラフの辺ではありません。`);
      if (used.has(a) || used.has(b)) throw new Error(`初期マッチングで頂点 ${used.has(a) ? a : b} が 2 回使われています。`);
      used.add(a); used.add(b); M.push([a, b]);
    }
    if (p < nums.length) throw new Error('余分な値が末尾にあります。');
  }
  return { n, edges, M };
}

function randomGraph(n, prob, withM) {
  const e = [];
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (Math.random() < prob) e.push(Math.random() < .5 ? [a, b] : [b, a]);
  for (let k = e.length - 1; k > 0; k--) { const j = Math.floor(Math.random() * (k + 1)); [e[k], e[j]] = [e[j], e[k]]; }
  let s = `${n} ${e.length}\n` + e.map(x => x.join(' ')).join('\n');
  if (withM) {
    const mate = new Array(n).fill(-1), M = [];
    for (const [a, b] of e.slice().sort(() => Math.random() - .5)) if (mate[a] < 0 && mate[b] < 0 && Math.random() < .75) { mate[a] = b; mate[b] = a; M.push([a, b]); }
    s += `\n${M.length}\n` + M.map(x => x.join(' ')).join('\n');
  }
  return s.trim();
}

// ---------- layouts ----------
function stressLayout(n, edges) {
  const adj = Array.from({ length: n }, () => []);
  for (const [a, b] of edges) if (a !== b) { adj[a].push(b); adj[b].push(a); }
  const D = [];
  let maxd = 1;
  for (let s = 0; s < n; s++) {
    const d = new Array(n).fill(-1); d[s] = 0; const q = [s];
    for (let h = 0; h < q.length; h++) for (const w of adj[q[h]]) if (d[w] < 0) { d[w] = d[q[h]] + 1; q.push(w); }
    for (const x of d) maxd = Math.max(maxd, x);
    D.push(d);
  }
  for (const d of D) for (let j = 0; j < n; j++) if (d[j] < 0) d[j] = maxd + 1;
  const P = [];
  for (let k = 0; k < n; k++) { const t = 2 * Math.PI * k / n; P.push([Math.cos(t) * n * 0.3 + (k % 3) * 0.01, Math.sin(t) * n * 0.3]); }
  for (let it = 0; it < 400; it++) {
    for (let i = 0; i < n; i++) {
      let nx = 0, ny = 0, den = 0;
      for (let j = 0; j < n; j++) {
        if (i === j) continue;
        const d = D[i][j], w = 1 / (d * d);
        const dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1];
        const dist = Math.hypot(dx, dy) || 1e-6;
        nx += w * (P[j][0] + d * dx / dist); ny += w * (P[j][1] + d * dy / dist); den += w;
      }
      if (den) P[i] = [nx / den, ny / den];
    }
  }
  return normalize(P);
}
function normalize(P) {
  if (!P.length) return P;
  // rotate so the wider spread is horizontal (PCA)
  let mx = 0, my = 0; for (const p of P) { mx += p[0]; my += p[1]; } mx /= P.length; my /= P.length;
  let sxx = 0, syy = 0, sxy = 0; for (const [x, y] of P) { sxx += (x - mx) ** 2; syy += (y - my) ** 2; sxy += (x - mx) * (y - my); }
  const th = 0.5 * Math.atan2(2 * sxy, sxx - syy), c = Math.cos(-th), s = Math.sin(-th);
  const Q = P.map(([x, y]) => [(x - mx) * c - (y - my) * s, (x - mx) * s + (y - my) * c]);
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  for (const [x, y] of Q) { x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y); }
  const sc = Math.max(x1 - x0, y1 - y0) || 1;
  return Q.map(([x, y]) => [(x - x0) / sc, (y - y0) / sc]);
}
function levelLayout(phase) {
  if (lcache.has(phase)) return lcache.get(phase);
  let last = null;
  for (const s of R.trace) if (s.phase === phase) last = s;
  const n = G.n, lev = new Array(n);
  let maxL = 0, unreached = false;
  for (let v = 0; v < n; v++) { const l = Math.min(last.even[v], last.odd[v]); lev[v] = l >= INF ? -1 : l; if (lev[v] < 0) unreached = true; else maxL = Math.max(maxL, lev[v]); }
  const rows = new Map();
  for (let v = 0; v < n; v++) { if (!rows.has(lev[v])) rows.set(lev[v], []); rows.get(lev[v]).push(v); }
  const xo = new Array(n);
  for (const [, list] of rows) { list.sort((a, b) => gpos[a][0] - gpos[b][0]); list.forEach((v, k) => xo[v] = (k + 1) / (list.length + 1)); }
  const preds = Array.from({ length: n }, () => []), succs = Array.from({ length: n }, () => []);
  for (let k = 0; k < last.predCount; k++) { const [v, u] = last.predLog[k]; preds[u].push(v); succs[v].push(u); }
  const sweep = (nb) => {
    for (const [, list] of rows) {
      const key = new Map();
      for (const v of list) { const ns = nb[v]; key.set(v, ns.length ? ns.reduce((a, w) => a + xo[w], 0) / ns.length : xo[v]); }
      list.sort((a, b) => key.get(a) - key.get(b) || a - b);
      list.forEach((v, k) => xo[v] = (k + 1) / (list.length + 1));
    }
  };
  for (let it = 0; it < 6; it++) { sweep(preds); sweep(succs); }
  sweep(preds);
  const res = { lev, xo, maxL, unreached, rows };
  lcache.set(phase, res);
  return res;
}

// ---------- run ----------
function load(text) {
  const inp = parseInput(text);
  currentText = text;
  G = inp;
  R = runMV(inp.n, inp.edges, inp.M);
  gpos = stressLayout(inp.n, inp.edges);
  lcache = new Map();
  rebuildSteps(0);
  if (R.error) $('steptext').textContent = '実装の実行中にエラーが発生しました：' + R.error;
}
function rebuildSteps(keepIdx) {
  const detail = $('detail').checked;
  steps = [];
  R.trace.forEach((s, k) => { if (detail || !s.detail) steps.push(k); });
  let best = 0;
  for (let k = 0; k < steps.length; k++) if (steps[k] <= keepIdx) best = k;
  pos = best;
  const sl = $('slider'); sl.max = steps.length - 1; sl.value = pos;
  const mk = $('marks'); mk.innerHTML = '';
  const N = Math.max(1, steps.length - 1);
  steps.forEach((ti, k) => {
    const t = R.trace[ti].type; let c = null;
    if (t === 'phase') c = 'p'; else if (t === 'augment') c = 'a'; else if (t === 'petal') c = 'f';
    if (c) { const i = document.createElement('i'); i.className = c; i.style.left = `calc(${(k / N) * 100}% )`; mk.appendChild(i); }
  });
  buildLog();
  render();
}

// ---------- derived state ----------
function derive(s) {
  const n = G.n;
  const lev = v => { const a = Math.min(s.even[v], s.odd[v]); return a >= INF ? -1 : a; };
  const pred = new Set(), predsOf = Array.from({ length: n }, () => []);
  for (let k = 0; k < s.predCount; k++) { const [v, u] = s.predLog[k]; pred.add(ekey(v, u)); predsOf[u].push(v); }
  const cur = s.bridgeCur, doneAll = s.type === 'phase-end' || s.type === 'done';
  const rank = { done: 0, pending: 1, cur: 2 };
  const br = new Map();
  for (let k = 0; k < s.bridgeCount; k++) {
    const e = s.bridgeLog[k];
    let st;
    if (cur) st = (e.t < cur.t || (e.t === cur.t && e.idx < cur.idx)) ? 'done' : (e.t === cur.t && e.idx === cur.idx ? 'cur' : 'pending');
    else st = (doneAll ? e.t <= 2 * s.i + 1 : e.t < 2 * s.i + 1) ? 'done' : 'pending';
    const kk = ekey(e.u, e.v) + '|' + e.t;
    const ex = br.get(kk);
    if (!ex) br.set(kk, { u: e.u, v: e.v, t: e.t, st });
    else if (rank[st] > rank[ex.st]) ex.st = st;
  }
  const brEdge = new Map(); // edge -> best bridge record to show
  for (const b of br.values()) {
    const k = ekey(b.u, b.v), ex = brEdge.get(k);
    if (!ex || rank[b.st] > rank[ex.st] || (b.st === ex.st && b.t < ex.t)) brEdge.set(k, b);
  }
  const dd = new Map(), jumps = [];
  if (s.ddfs) for (const t of s.ddfs.tree) { dd.set(ekey(t.from, t.via), t.side); if (t.via !== t.to) jumps.push(t); }
  const pathE = new Set();
  if (s.path) for (let k = 0; k + 1 < s.path.length; k++) pathE.add(ekey(s.path[k], s.path[k + 1]));
  const hlE = new Set(s.hlE.map(([a, b]) => ekey(a, b)));
  const hlV = new Set(s.hlV), newV = new Set(s.newV);
  const petalOf = new Array(n).fill(-1);
  for (const p of s.petals) for (const v of p.members) petalOf[v] = p.id; // later (outer) petals overwrite? members are disjoint
  const budOf = new Map();
  for (const p of s.petals) { if (!budOf.has(p.bud)) budOf.set(p.bud, []); budOf.get(p.bud).push(p.id); }
  return { lev, pred, predsOf, br, brEdge, dd, jumps, pathE, hlE, hlV, newV, petalOf, budOf };
}
const uniqEdges = () => { const seen = new Set(), r = []; for (const [a, b] of G.edges) { if (a === b) continue; const k = ekey(a, b); if (!seen.has(k)) { seen.add(k); r.push([a, b]); } } return r; };

// ---------- rendering helpers ----------
function svgSize(svg) { const r = svg.getBoundingClientRect(); return [Math.max(200, r.width), Math.max(200, r.height)]; }
function hullPath(pts, pad) {
  if (pts.length === 1) { const [x, y] = pts[0]; return `M${x - 0.01},${y}L${x + 0.01},${y}`; }
  const P = pts.slice().sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const cross = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]);
  const lo = [], up = [];
  for (const p of P) { while (lo.length >= 2 && cross(lo[lo.length - 2], lo[lo.length - 1], p) <= 0) lo.pop(); lo.push(p); }
  for (let i = P.length - 1; i >= 0; i--) { const p = P[i]; while (up.length >= 2 && cross(up[up.length - 2], up[up.length - 1], p) <= 0) up.pop(); up.push(p); }
  const h = lo.slice(0, -1).concat(up.slice(0, -1));
  return 'M' + h.map(p => p.join(',')).join('L') + 'Z';
}
function badge(x, y, text, color) {
  const w = text.length * 6.2 + 8;
  return `<g class="badge"><rect x="${x - w / 2}" y="${y - 7}" width="${w}" height="14" fill="${color}"/><text x="${x}" y="${y}">${text}</text></g>`;
}
function vertexSVG(s, d, v, x, y, r, showLv) {
  const cls = ['v'];
  if (s.mate[v] === -1) cls.push('free');
  const active = s.ddfs || s.type === 'findpath' || s.type === 'found';
  if (active && s.mark[v] === 'left') cls.push('L');
  if (active && s.mark[v] === 'right') cls.push('R');
  if (s.erased[v]) cls.push('gone');
  if (d.newV.has(v)) cls.push('new');
  let o = `<g class="${cls.join(' ')}" data-v="${v}" transform="translate(${x.toFixed(1)},${y.toFixed(1)})">`;
  if (d.hlV.has(v)) o += `<circle class="halo" r="${r + 4}"/>`;
  const pid = d.petalOf[v];
  if (pid >= 0) o += `<circle r="${r + 3.2}" fill="none" stroke="${PETAL_COLORS[pid % PETAL_COLORS.length]}" stroke-width="3"/>`;
  if (d.budOf.has(v)) { const c = PETAL_COLORS[d.budOf.get(v)[0] % PETAL_COLORS.length]; o += `<circle r="${r + 3.2}" fill="none" stroke="${c}" stroke-width="2.4" stroke-dasharray="3 2.5"/>`; }
  o += `<circle class="body" r="${r}"/><text class="id">${v}</text>`;
  if (showLv) {
    const e = s.even[v] < INF ? s.even[v] : null, od = s.odd[v] < INF ? s.odd[v] : null;
    if (e !== null || od !== null) {
      const mn = Math.min(s.even[v], s.odd[v]);
      const part = (lab, val) => val === null ? '' : (val === mn ? `<tspan class="min">${lab}${val}</tspan>` : `<tspan>${lab}${val}</tspan>`);
      o += `<text class="lv" y="${r + 11}">${part('e', e)}${e !== null && od !== null ? ' ' : ''}${part('o', od)}</text>`;
    }
  }
  o += '</g>';
  return o;
}
function badgesFor(s, P, r) {
  let o = '';
  const add = (v, txt, col, k) => { if (v == null || v < 0) return; const [x, y] = P[v]; o += badge(x + r * 0.2, y - r - 9 - k * 15, txt, col); };
  const used = new Map();
  const put = (v, txt, col) => { const k = used.get(v) || 0; used.set(v, k + 1); add(v, txt, col, k); };
  if (s.ddfs) {
    const dd = s.ddfs;
    put(dd.vl, 'vl', 'var(--left)'); put(dd.vr, 'vr', 'var(--right)');
    if (dd.DCV >= 0) put(dd.DCV, 'DCV', '#1b2130');
    if (dd.state > 0 && dd.barrier !== dd.vr && dd.barrier >= 0) put(dd.barrier, 'barrier', '#6a7080');
  }
  for (const p of s.petals) put(p.bud, 'bud#' + p.id, PETAL_COLORS[p.id % PETAL_COLORS.length]);
  return o;
}
function edgesSVG(s, d, P, curveFn, withArrows, showT) {
  const E = uniqEdges();
  const layers = { plain: '', prop: '', bridge: '', match: '', dd: '', path: '', hl: '', lab: '' };
  for (const [a, b] of E) {
    const k = ekey(a, b);
    const geo = curveFn(a, b);
    const gone = (s.erased[a] || s.erased[b]) ? ' gone' : '';
    const matched = s.mate[a] === b;
    const isPred = d.pred.has(k);
    const bb = d.brEdge.get(k);
    if (matched) layers.match += `<path class="e match${gone}" d="${geo.d}"/>`;
    else if (isPred) layers.prop += `<path class="e prop${gone}" d="${geo.d}"${withArrows ? ` marker-end="url(#arr)"` : ''}/>`;
    else if (bb) layers.bridge += `<path class="e bridge ${bb.st}${gone}" d="${geo.d}"/>`;
    else layers.plain += `<path class="e plain${gone}" d="${geo.d}"/>`;
    if (matched && isPred && withArrows) layers.match += `<path class="e" d="${geo.d}" stroke="none" marker-end="url(#arrM)"/>`;
    if (matched && bb) layers.bridge += `<path class="e bridge ${bb.st}" d="${geo.d}" style="stroke-width:${bb.st === 'cur' ? 8 : 7};opacity:.35"/>`;
    if (bb && showT) layers.lab += `<text class="tlab ${bb.st}" x="${geo.mx.toFixed(1)}" y="${(geo.my - 4).toFixed(1)}" text-anchor="middle">t=${bb.t}</text>`;
    if (d.dd.has(k)) layers.dd += `<path class="e d${d.dd.get(k)}" d="${geo.d}"/>`;
    if (d.pathE.has(k)) layers.path += `<path class="e path" d="${geo.d}"/>`;
    if (d.hlE.has(k)) layers.hl += `<path class="e hl" d="${geo.d}"/>`;
  }
  for (const t of d.jumps) {
    const [x1, y1] = P[t.via], [x2, y2] = P[t.to];
    layers.dd += `<path class="e jump" stroke="${t.side === 'L' ? 'var(--left)' : 'var(--right)'}" d="M${x1},${y1}L${x2},${y2}"/>`;
  }
  return layers.hl + layers.path + layers.plain + layers.prop + layers.bridge + layers.match + layers.dd + layers.lab;
}
const DEFS = `<defs>
<marker id="arr" viewBox="0 0 10 10" refX="10" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,1L10,5L0,9z" fill="#5d6577"/></marker>
<marker id="arrM" viewBox="0 0 10 10" refX="10" refY="5" markerWidth="5" markerHeight="5" orient="auto-start-reverse"><path d="M0,1L10,5L0,9z" fill="#1e2a48"/></marker>
</defs>`;

// ---------- graph panel ----------
let gMap = null;
function renderGraph(s, d) {
  const svg = $('gsvg');
  const [W, H] = svgSize(svg);
  const r = G.n > 30 ? 11 : 14, pad = 34;
  const sc = Math.min(W - 2 * pad, H - 2 * pad);
  let x1 = 0, y1 = 0; for (const [x, y] of gpos) { x1 = Math.max(x1, x); y1 = Math.max(y1, y); }
  const ox = (W - sc * x1) / 2, oy = (H - sc * y1) / 2;
  const P = gpos.map(([x, y]) => [ox + x * sc, oy + y * sc]);
  gMap = { ox, oy, sc };
  let o = DEFS;
  // petal hulls (outer petals first so inner ones sit on top)
  for (const p of s.petals.slice().reverse()) {
    const pts = p.members.concat([p.bud]).map(v => P[v]);
    const c = PETAL_COLORS[p.id % PETAL_COLORS.length];
    o += `<g opacity=".16"><path class="hull" d="${hullPath(pts)}" fill="${c}" stroke="${c}" stroke-width="${2 * r + 18}"/></g>`;
  }
  // edge geometry: straight for the plain graph
  const straight = (a, b) => { const [xa, ya] = P[a], [xb, yb] = P[b]; return { d: `M${xa.toFixed(1)},${ya.toFixed(1)}L${xb.toFixed(1)},${yb.toFixed(1)}`, mx: (xa + xb) / 2, my: (ya + yb) / 2 }; };
  o += edgesSVG(s, d, P, straight, false, false);
  for (const p of s.petals) {
    const c = PETAL_COLORS[p.id % PETAL_COLORS.length];
    const pts = p.members.map(v => P[v]);
    let cx = 0, cy = 0; for (const [x, y] of pts) { cx += x; cy += y; } cx /= pts.length; cy /= pts.length;
    o += `<text class="hlab" x="${cx}" y="${cy + 4}" text-anchor="middle" fill="${c}">#${p.id}</text>`;
  }
  for (let v = 0; v < G.n; v++) o += vertexSVG(s, d, v, P[v][0], P[v][1], r, false);
  o += badgesFor(s, P, r);
  svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
  svg.innerHTML = o;
}

// ---------- level panel ----------
function renderLevel(s, d) {
  const svg = $('lsvg');
  const [W, H] = svgSize(svg);
  const L = levelLayout(s.phase);
  const r = G.n > 30 ? 10 : 13;
  const gut = 50, padX = 22, padTop = 30, padBot = 34;
  const rowsN = L.maxL + 2; // top row is reserved for vertices not yet reached
  const rowY = l => { // l = -1 → unreached band on top
    const idx = l < 0 ? rowsN - 1 : l;
    if (rowsN === 1) return (H) / 2;
    return H - padBot - idx * (H - padTop - padBot) / (rowsN - 1);
  };
  const P = [];
  for (let v = 0; v < G.n; v++) {
    const l = d.lev(v); // current level (−1 if not yet reached at this step)
    const fl = L.lev[v];
    const y = l >= 0 ? rowY(l) : rowY(-1);
    let x = gut + padX + L.xo[v] * (W - gut - 2 * padX);
    if (l < 0 && fl >= 0) { // reached later in the phase: park in the top band, keep order
      x = gut + padX + ((v + 1) / (G.n + 1)) * (W - gut - 2 * padX);
    }
    P.push([x, y]);
  }
  // spread parked vertices in top band evenly
  const parked = []; for (let v = 0; v < G.n; v++) if (d.lev(v) < 0) parked.push(v);
  parked.sort((a, b) => gpos[a][0] - gpos[b][0]).forEach((v, k) => P[v][0] = gut + padX + (k + 1) / (parked.length + 1) * (W - gut - 2 * padX));
  const needTop = parked.length > 0;
  let o = DEFS;
  // row guides
  const curRow = (s.type === 'phase' || s.type === 'done') ? -2 : s.i;
  for (let l = 0; l <= L.maxL; l++) {
    const y = rowY(l);
    if (l === curRow) o += `<rect class="rowband" x="0" y="${y - 16}" width="${W}" height="32"/>`;
    o += `<line class="rowline" x1="${gut - 6}" x2="${W - 8}" y1="${y}" y2="${y}"/>`;
    o += `<text class="rowlab" x="10" y="${y + 4}">L${l} ${l % 2 ? '奇' : '偶'}</text>`;
  }
  if (needTop) {
    const y = rowY(-1);
    o += `<line class="rowline" x1="${gut - 6}" x2="${W - 8}" y1="${y}" y2="${y}" stroke-dasharray="3 4"/>`;
    o += `<text class="rowlab" x="10" y="${y + 4}">未到達</text>`;
  }
  const curve = (a, b) => {
    let [xa, ya] = P[a], [xb, yb] = P[b];
    if (Math.abs(ya - yb) < 1) {
      const mx = (xa + xb) / 2, dx = Math.abs(xb - xa);
      const cy = ya - Math.min(60, 12 + dx * 0.22);
      return { d: `M${xa.toFixed(1)},${ya.toFixed(1)}Q${mx.toFixed(1)},${cy.toFixed(1)} ${xb.toFixed(1)},${yb.toFixed(1)}`, mx, my: (ya + cy) / 2 };
    }
    // orient prop edges from successor toward predecessor so the arrow points at the predecessor
    const k = ekey(a, b);
    if (d.pred.has(k)) {
      const la = d.lev(a), lb = d.lev(b);
      if (la < lb) { [xa, ya, xb, yb] = [xb, yb, xa, ya]; } // now (xa,ya)=successor (higher), (xb,yb)=predecessor
      const len = Math.hypot(xb - xa, yb - ya) || 1;
      const ex = xb - (xb - xa) / len * (r + 2), ey = yb - (yb - ya) / len * (r + 2);
      return { d: `M${xa.toFixed(1)},${ya.toFixed(1)}L${ex.toFixed(1)},${ey.toFixed(1)}`, mx: (xa + xb) / 2, my: (ya + yb) / 2 };
    }
    return { d: `M${xa.toFixed(1)},${ya.toFixed(1)}L${xb.toFixed(1)},${yb.toFixed(1)}`, mx: (xa + xb) / 2, my: (ya + yb) / 2 };
  };
  o += edgesSVG(s, d, P, curve, true, true);
  for (let v = 0; v < G.n; v++) o += vertexSVG(s, d, v, P[v][0], P[v][1], r, true);
  o += badgesFor(s, P, r);
  svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
  svg.innerHTML = o;
}

// ---------- side panels ----------
function renderSide(s, d) {
  const chip = $('chip');
  chip.className = 'chip ' + s.type; chip.textContent = TYPE_LABEL[s.type] || s.type;
  $('phasechip').textContent = `フェーズ ${s.phase}` + (s.type === 'phase' ? '' : ` · i = ${s.i}`);
  $('stepno').textContent = `${pos + 1} / ${steps.length}`;
  $('steptext').innerHTML = s.text.replace(/(\d+)/g, '<b>$1</b>');
  const stat = (k, v) => `<div class="stat"><div class="k">${k}</div><div class="v">${v}</div></div>`;
  $('stats').innerHTML =
    stat('マッチングの辺数', s.matchSize) + stat('フェーズ', s.phase) + stat('レベル i', s.type === 'phase' ? '–' : s.i) +
    stat('探す増加路の長さ', s.type === 'phase' ? '–' : 2 * s.i + 1) + stat('このフェーズの増加', s.augCount - augBeforePhase(s)) + stat('petal 数', s.petals.length);
  // DDFS
  const dd = s.ddfs, box = $('ddfs');
  if (!dd) {
    box.innerHTML = `<div class="empty">${s.type === 'findpath' || s.type === 'found' ? 'DDFS は終了し、経路を復元中です。' : '実行中の DDFS はありません。bridge の処理が始まると、ここに左右の探索の状態が出ます。'}</div>`;
  } else {
    const stName = ['state 0：通常（高い方を進める）', 'state 1：右が DCV の下へ回り込み中', 'state 2：左が DCV の下へ回り込み中'][dd.state];
    const lv = v => { const l = d.lev(v); return l < 0 ? '' : ` <span style="color:var(--muted);font-size:11px">L${l}</span>`; };
    box.innerHTML = `<div class="ddfsgrid">
      <span class="k">bridge</span><span class="mono">(${dd.w1}, ${dd.w2})  tenacity ${2 * s.i + 1}</span>
      <span class="k">状態</span><span><span class="statebadge">${stName}</span></span>
      <span class="k">左 vl</span><span><span class="vt L">${dd.vl}</span>${lv(dd.vl)}</span>
      <span class="k">右 vr</span><span><span class="vt R">${dd.vr}</span>${lv(dd.vr)}</span>
      <span class="k">DCV</span><span>${dd.DCV >= 0 ? `<span class="vt">${dd.DCV}</span>${lv(dd.DCV)}` : '<span class="empty">まだ衝突していません</span>'}</span>
      <span class="k">barrier</span><span><span class="vt">${dd.barrier}</span></span>
      <span class="k">訪問済み</span><span>${dd.supports.map(v => `<span class="vt ${s.mark[v] === 'left' ? 'L' : s.mark[v] === 'right' ? 'R' : ''}">${v}</span>`).join('')}</span>
    </div>`;
  }
  // bridges
  const byT = new Map();
  for (const b of d.br.values()) { if (!byT.has(b.t)) byT.set(b.t, []); byT.get(b.t).push(b); }
  const ts = [...byT.keys()].sort((a, b) => a - b);
  $('bridges').innerHTML = ts.length ? ts.map(t => `<div class="brow"><span class="t">t=${t}</span><span class="bchips">${byT.get(t).map(b => `<span class="bchip ${b.st}">${b.u}–${b.v}</span>`).join('')}</span></div>`).join('')
    : '<div class="empty">まだ bridge はありません。</div>';
  // petals
  $('petals').innerHTML = s.petals.length ? s.petals.map(p => {
    const c = PETAL_COLORS[p.id % PETAL_COLORS.length];
    return `<div class="petrow"><span class="sw" style="background:${c}"></span><span class="mono">#${p.id}</span><span>bud <span class="vt">${p.bud}</span> peak <span class="mono">(${p.peakL},${p.peakR})</span> · {${p.members.join(', ')}}</span></div>`;
  }).join('') : '<div class="empty">まだ petal はありません。</div>';
  // log active
  const cur = steps[pos];
  let active = null;
  for (const el of $('log').children) { const ti = +el.dataset.t; if (ti <= cur) active = el; el.classList.remove('on'); }
  if (active) { active.classList.add('on'); const lg = $('log'); const top = active.offsetTop - lg.offsetTop; if (top < lg.scrollTop || top > lg.scrollTop + lg.clientHeight - 30) lg.scrollTop = top - 60; }
}
const phaseAug = new Map();
function augBeforePhase(s) {
  if (!phaseAug.has(R) ) phaseAug.set(R, new Map());
  const m = phaseAug.get(R);
  if (!m.has(s.phase)) { const f = R.trace.find(x => x.phase === s.phase); m.set(s.phase, f.augCount); }
  return m.get(s.phase);
}
function buildLog() {
  const box = $('log'); box.innerHTML = '';
  const short = s => {
    switch (s.type) {
      case 'phase': return `フェーズ ${s.phase} 開始（${s.matchSize} 辺）`;
      case 'level': return `レベル ${s.i} → ${s.i + 1} を探索`;
      case 'bucket': return `tenacity ${2 * s.i + 1} の bridge を処理`;
      case 'bridge': return `DDFS：bridge (${s.ddfs.w1}, ${s.ddfs.w2})`;
      case 'bridge-skip': return 'bridge を飛ばす';
      case 'found': return '増加路を検出';
      case 'path': return `増加路 ${s.path.join('–')}`;
      case 'augment': return `増加 → ${s.matchSize} 辺`;
      case 'erase': return 'topological erase';
      case 'petal': { const p = s.petals[s.petals.length - 1]; return `petal #${p.id}（bud ${p.bud}）`; }
      case 'phase-end': return `フェーズ ${s.phase} 終了`;
      case 'done': return `完了：最大マッチング ${s.matchSize} 辺`;
      default: return TYPE_LABEL[s.type];
    }
  };
  R.trace.forEach((s, ti) => {
    if (s.detail) return;
    const el = document.createElement('div');
    el.dataset.t = ti;
    if (s.type === 'phase' || s.type === 'done') el.className = 'ph';
    el.innerHTML = `<span class="n">${ti + 1}</span><span>${short(s)}</span>`;
    el.onclick = () => { stop(); let k = steps.indexOf(ti); if (k < 0) k = 0; go(k); };
    box.appendChild(el);
  });
}

// ---------- main render ----------
function render() {
  if (!R || !steps.length) return;
  const s = R.trace[steps[pos]];
  const d = derive(s);
  renderGraph(s, d); renderLevel(s, d); renderSide(s, d);
  $('slider').value = pos;
}
function go(k) { pos = Math.max(0, Math.min(steps.length - 1, k)); render(); }
function jumpMajor(dir) {
  const isMark = t => ['phase', 'augment', 'petal', 'phase-end', 'done', 'bridge'].includes(R.trace[t].type);
  let k = pos + dir;
  while (k >= 0 && k < steps.length && !isMark(steps[k])) k += dir;
  go(k);
}
function play() {
  if (pos >= steps.length - 1) pos = 0;
  playing = true; $('playIcon').innerHTML = '<path d="M3 2h4v12H3zM9 2h4v12H9z"/>';
  const tick = () => { if (!playing) return; if (pos >= steps.length - 1) { stop(); return; } go(pos + 1); timer = setTimeout(tick, +$('speed').value); };
  timer = setTimeout(tick, 150);
}
function stop() { playing = false; clearTimeout(timer); $('playIcon').innerHTML = '<path d="M4 2v12l10-6z"/>'; }

// ---------- legend ----------
function legend() {
  const L = (svg, t) => `<span><svg width="26" height="14">${svg}</svg>${t}</span>`;
  $('legend').innerHTML =
    L('<line x1="2" y1="7" x2="24" y2="7" stroke="#1e2a48" stroke-width="4.2" stroke-linecap="round"/>', 'マッチ辺') +
    L('<line x1="2" y1="7" x2="24" y2="7" stroke="#c3c6cd" stroke-width="1.6"/>', '非マッチ辺') +
    L('<line x1="2" y1="7" x2="20" y2="7" stroke="#5d6577" stroke-width="1.5"/><path d="M18,3L25,7L18,11z" fill="#5d6577"/>', 'predecessor（prop 辺）') +
    L('<line x1="2" y1="7" x2="24" y2="7" stroke="#7c4dde" stroke-width="1.6" stroke-dasharray="5 4"/>', 'bridge（t=tenacity）') +
    L('<line x1="2" y1="7" x2="24" y2="7" stroke="#2563eb" stroke-width="3.6"/>', 'DDFS 左') +
    L('<line x1="2" y1="7" x2="24" y2="7" stroke="#e46c0b" stroke-width="3.6"/>', 'DDFS 右') +
    L('<line x1="2" y1="7" x2="24" y2="7" stroke="#d61f69" stroke-width="7" opacity=".35"/>', '増加路') +
    L('<circle cx="13" cy="7" r="5.5" fill="#fff" stroke="#0f9d76" stroke-width="2.4"/>', '未マッチ頂点') +
    L('<circle cx="13" cy="7" r="5" fill="#fff" stroke="#1b2130" stroke-width="1.4"/><circle cx="13" cy="7" r="7.5" fill="none" stroke="#2a9d8f" stroke-width="2.4"/>', 'petal のメンバー') +
    L('<circle cx="13" cy="7" r="5.5" fill="#eef0f2" stroke="#cfd2d8" opacity=".6"/>', '削除済み') +
    L('<circle cx="13" cy="7" r="7" fill="none" stroke="#f5b700" stroke-width="4" opacity=".55"/>', '注目');
}

// ---------- tooltip & drag ----------
function vertexInfo(v) {
  const s = R.trace[steps[pos]], d = derive(s);
  const f = x => x >= INF ? '∞' : x;
  const preds = d.predsOf[v];
  return `<b>頂点 ${v}</b><br>相手：<span class="mono">${s.mate[v] < 0 ? '未マッチ' : s.mate[v]}</span><br>` +
    `evenlevel <span class="mono">${f(s.even[v])}</span> ／ oddlevel <span class="mono">${f(s.odd[v])}</span><br>` +
    `predecessor：<span class="mono">${preds.length ? preds.join(', ') : 'なし'}</span>` +
    (d.petalOf[v] >= 0 ? `<br>petal #${d.petalOf[v]} のメンバー` : '') +
    (d.budOf.has(v) ? `<br>petal #${d.budOf.get(v).join(', #')} の bud` : '') +
    (s.mark[v] !== 'undefined' ? `<br>DDFS の色：${s.mark[v] === 'left' ? '左' : '右'}` : '') +
    (s.erased[v] ? '<br>削除済み（このフェーズ）' : '');
}
function setupPointer() {
  const tip = $('tip');
  for (const id of ['gsvg', 'lsvg']) {
    const svg = $(id);
    svg.addEventListener('pointermove', ev => {
      const g = ev.target.closest && ev.target.closest('.v');
      if (g && !drag) { tip.innerHTML = vertexInfo(+g.dataset.v); tip.style.display = 'block'; tip.style.left = (ev.clientX + 14) + 'px'; tip.style.top = (ev.clientY + 12) + 'px'; }
      else tip.style.display = 'none';
    });
    svg.addEventListener('pointerleave', () => tip.style.display = 'none');
  }
  let drag = null;
  const gs = $('gsvg');
  gs.addEventListener('pointerdown', ev => {
    const g = ev.target.closest('.v'); if (!g) return;
    drag = +g.dataset.v; gs.setPointerCapture(ev.pointerId); tip.style.display = 'none';
  });
  gs.addEventListener('pointermove', ev => {
    if (drag === null) return;
    const r = gs.getBoundingClientRect();
    const x = (ev.clientX - r.left - gMap.ox) / gMap.sc, y = (ev.clientY - r.top - gMap.oy) / gMap.sc;
    gpos[drag] = [x, y];
    const s = R.trace[steps[pos]]; renderGraph(s, derive(s));
  });
  const end = () => { if (drag !== null) { drag = null; } };
  gs.addEventListener('pointerup', end); gs.addEventListener('pointercancel', end);
}

// ---------- wiring ----------
function init() {
  const sel = $('preset');
  for (const p of PRESETS) { const o = document.createElement('option'); o.value = p.id; o.textContent = p.name; sel.appendChild(o); }
  const custom = document.createElement('option'); custom.value = 'custom'; custom.textContent = '（入力したグラフ）'; custom.hidden = true; sel.appendChild(custom);
  sel.onchange = () => { const p = PRESETS.find(x => x.id === sel.value); if (p) { stop(); load(p.text); } };
  $('editBtn').onclick = () => { $('inputText').value = currentText; $('inputErr').textContent = ''; $('editDlg').showModal(); };
  $('cancelBtn').onclick = () => $('editDlg').close();
  $('genBtn').onclick = () => { const n = Math.max(2, Math.min(40, +$('rn').value || 12)), p = Math.max(0.02, Math.min(1, +$('rp').value || .25)); $('inputText').value = randomGraph(n, p, $('rm').checked); $('inputErr').textContent = ''; };
  $('runBtn').onclick = () => {
    try { parseInput($('inputText').value); } catch (e) { $('inputErr').textContent = e.message; return; }
    stop(); load($('inputText').value); sel.value = 'custom'; $('editDlg').close();
  };
  $('randBtn').onclick = () => { stop(); let t, r; for (let k = 0; k < 40; k++) { t = randomGraph(12, 0.22, true); const g = parseInput(t); r = runMV(g.n, g.edges, g.M); if (r.trace.some(s => s.type === 'petal')) break; } load(t); sel.value = 'custom'; };
  $('helpBtn').onclick = () => $('helpDlg').showModal();
  $('helpClose').onclick = () => $('helpDlg').close();
  $('bPrev').onclick = () => { stop(); go(pos - 1); };
  $('bNext').onclick = () => { stop(); go(pos + 1); };
  $('bPhPrev').onclick = () => { stop(); jumpMajor(-1); };
  $('bPhNext').onclick = () => { stop(); jumpMajor(1); };
  $('bPlay').onclick = () => playing ? stop() : play();
  $('slider').oninput = e => { stop(); go(+e.target.value); };
  $('detail').onchange = () => rebuildSteps(steps[pos]);
  document.addEventListener('keydown', e => {
    if (document.querySelector('dialog[open]') || /INPUT|TEXTAREA|SELECT/.test(e.target.tagName) && e.target.type !== 'range' && e.target.type !== 'checkbox') return;
    if (e.key === 'ArrowRight') { stop(); go(pos + 1); e.preventDefault(); }
    else if (e.key === 'ArrowLeft') { stop(); go(pos - 1); e.preventDefault(); }
    else if (e.key === ' ') { playing ? stop() : play(); e.preventDefault(); }
    else if (e.key === 'PageDown') { stop(); jumpMajor(1); e.preventDefault(); }
    else if (e.key === 'PageUp') { stop(); jumpMajor(-1); e.preventDefault(); }
    else if (e.key === 'Home') { stop(); go(0); e.preventDefault(); }
    else if (e.key === 'End') { stop(); go(steps.length - 1); e.preventDefault(); }
  });
  new ResizeObserver(() => render()).observe($('gsvg'));
  legend(); setupPointer();
  load(PRESETS[0].text);
}
init();
})();
