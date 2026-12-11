(() => {
'use strict';
const PRESETS = [
  { id: 'all', name: '場合 1・2・3 と入れ子の縮約（9頂点・3クラス）', text:
`9 11
0 5
1 2
1 3
2 5
2 6
2 7
3 4
3 8
4 6
6 7
7 8
A: 6
B: 1 3
C: 5 7` },
  { id: 'c1', name: '場合 1 の縮約（7頂点・3クラス）', text:
`7 6
0 4
1 4
2 4
2 5
4 5
5 6
A: 2
B: 0 1
C: 3 6` },
  { id: 'cyc', name: '奇閉路と rod の縮約（7頂点・3クラス）', text:
`7 9
0 1
0 3
0 4
0 6
2 5
3 4
3 6
4 5
5 6
A: 3 4
B: 5 6
C: 1` },
  { id: 'claw', name: '爪（場合 3）の最小例（5頂点・3クラス）', text:
`5 5
0 1
0 4
1 2
1 3
3 4
A: 2
B: 0
C: 3` },
  { id: 't3', name: 'T-path：場合 3 を含む例（8頂点）', text:
`8 9
0 4
0 5
1 4
1 5
2 6
2 7
3 4
3 6
4 6
*: 0 1 2 6 7` },
  { id: 't6', name: 'T-path の小さな例（6頂点）', text:
`6 6
0 4
0 5
1 5
2 3
2 4
3 5
*: 0 1 2 3 4` },
  { id: 'star', name: 'T-path：星（tests/t_path_cases/bottleneck）', text:
`5 4
0 1
0 2
0 3
0 4
*: 1 2 3 4` },
  { id: 'oddc', name: 'T-path：三角形と 3 本の足（tests/t_path_cases/odd_cycle）', text:
`6 6
0 1
1 2
2 0
0 3
1 4
2 5
*: 3 4 5` },
];
const TYPE_LABEL = { start: '入力', run: 'アルゴリズム A', 'tw-call': '3-way 補題', 'tw-walk': '非回帰 A-walk', 'tw-case': '場合分け', 'tw-reduce': '縮約して再帰',
  'tw-result': '補題の結論', contract: 'dragon の縮約', grow: 'パッキング増加', expand: '展開', augment: '更新', done: '終了（最大）' };
const CLASS_COLORS = ['#2563eb', '#e46c0b', '#0f9d76', '#c0267a', '#7c4dde', '#b08900', '#0e8fb3', '#8a5a2b'];
const PATH_COLORS = ['#d61f69', '#2b6cd4', '#13946f', '#c46a00', '#7c4dde', '#008c9e', '#a3124d', '#4d7c0f'];
const DRAGON_COLORS = ['#2a9d8f', '#e0a400', '#b15ee8', '#5fa83a', '#e8606a', '#2f9fd8', '#c27c3a', '#7a7fe0'];
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

let IN = null, R = null, steps = [], pos = 0, gpos = [], playing = false, timer = null, currentText = '', classColor = new Map();

// ---------- input ----------
function parseInput(text) {
  const lines = text.split('\n').map(l => l.replace(/#.*/, '').trim()).filter(Boolean);
  if (!lines.length) throw new Error('入力が空です。');
  const head = lines[0].split(/\s+/).map(Number);
  if (head.length !== 2 || head.some(x => !Number.isInteger(x))) throw new Error('1 行目は「n m」にしてください。');
  const [n, m] = head;
  if (n < 1 || n > 24) throw new Error('頂点数 n は 1〜24 にしてください（可視化のための制限）。');
  if (m < 0 || m > 80) throw new Error('辺数 m は 0〜80 にしてください。');
  if (lines.length < 1 + m) throw new Error('辺の行が足りません。');
  const edges = [], seen = new Set();
  for (let k = 0; k < m; k++) {
    const t = lines[1 + k].split(/\s+/).map(Number);
    if (t.length !== 2 || t.some(x => !Number.isInteger(x))) throw new Error(`${k + 1} 本目の辺「${lines[1 + k]}」は「u v」の形にしてください。`);
    const [a, b] = t;
    if (a < 0 || a >= n || b < 0 || b >= n) throw new Error(`${k + 1} 本目の辺 (${a}, ${b}) の頂点番号が 0〜${n - 1} の範囲外です。`);
    if (a === b) continue;
    const key = Math.min(a, b) + ',' + Math.max(a, b);
    if (seen.has(key)) continue;
    seen.add(key); edges.push([a, b]);
  }
  const cls = new Map();
  for (const line of lines.slice(1 + m)) {
    const mm = line.match(/^([^:]+):\s*(.*)$/);
    if (!mm) throw new Error(`端点の行「${line}」は「クラス名: 頂点 …」の形にしてください。`);
    const name = mm[1].trim(), vs = mm[2].trim() ? mm[2].trim().split(/[\s,]+/).map(Number) : [];
    for (const v of vs) {
      if (!Number.isInteger(v) || v < 0 || v >= n) throw new Error(`端点 ${v} の頂点番号が範囲外です。`);
      if (cls.has(v)) throw new Error(`頂点 ${v} が 2 つのクラスに入っています。`);
      cls.set(v, name === '*' ? 't' + v : name);
    }
  }
  if (!cls.size) throw new Error('端点がありません。「A: 0 3」のように端点のクラスを書いてください。');
  return { n, edges, cls };
}
function randomText(n, p, k) {
  const e = [];
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (Math.random() < p) e.push([a, b]);
  const groups = new Map();
  for (let v = 0; v < n; v++) if (Math.random() < 0.5) { const c = 'ABCDEF'[Math.floor(Math.random() * k)]; if (!groups.has(c)) groups.set(c, []); groups.get(c).push(v); }
  return `${n} ${e.length}\n` + e.map(x => x.join(' ')).join('\n') + '\n' + [...groups].sort().map(([c, vs]) => `${c}: ${vs.join(' ')}`).join('\n');
}

// ---------- layout ----------
function stressLayout(n, edges) {
  const adj = Array.from({ length: n }, () => []);
  for (const [a, b] of edges) { adj[a].push(b); adj[b].push(a); }
  const D = []; let maxd = 1;
  for (let s = 0; s < n; s++) {
    const d = new Array(n).fill(-1); d[s] = 0; const q = [s];
    for (let h = 0; h < q.length; h++) for (const w of adj[q[h]]) if (d[w] < 0) { d[w] = d[q[h]] + 1; q.push(w); }
    for (const x of d) maxd = Math.max(maxd, x); D.push(d);
  }
  for (const d of D) for (let j = 0; j < n; j++) if (d[j] < 0) d[j] = maxd + 1;
  let P = [];
  for (let k = 0; k < n; k++) { const t = 2 * Math.PI * k / n; P.push([Math.cos(t) * n * 0.3 + (k % 3) * 0.01, Math.sin(t) * n * 0.3]); }
  for (let it = 0; it < 400; it++) for (let i = 0; i < n; i++) {
    let nx = 0, ny = 0, den = 0;
    for (let j = 0; j < n; j++) {
      if (i === j) continue;
      const d = D[i][j], w = 1 / (d * d), dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], dist = Math.hypot(dx, dy) || 1e-6;
      nx += w * (P[j][0] + d * dx / dist); ny += w * (P[j][1] + d * dy / dist); den += w;
    }
    if (den) P[i] = [nx / den, ny / den];
  }
  let mx = 0, my = 0; for (const p of P) { mx += p[0]; my += p[1]; } mx /= n; my /= n;
  let sxx = 0, syy = 0, sxy = 0; for (const [x, y] of P) { sxx += (x - mx) ** 2; syy += (y - my) ** 2; sxy += (x - mx) * (y - my); }
  const th = 0.5 * Math.atan2(2 * sxy, sxx - syy), c = Math.cos(-th), s = Math.sin(-th);
  P = P.map(([x, y]) => [(x - mx) * c - (y - my) * s, (x - mx) * s + (y - my) * c]);
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  for (const [x, y] of P) { x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y); }
  const sc = Math.max(x1 - x0, y1 - y0) || 1;
  return P.map(([x, y]) => [(x - x0) / sc, (y - y0) / sc]);
}

// ---------- run ----------
function load(text) {
  const inp = parseInput(text);
  currentText = text; IN = inp;
  classColor = new Map();
  [...new Set([...inp.cls.values()])].sort((a, b) => a.localeCompare(b, 'ja', { numeric: true })).forEach((c, i) => classColor.set(c, CLASS_COLORS[i % CLASS_COLORS.length]));
  gpos = stressLayout(inp.n, inp.edges);
  try { R = runPap(inp.n, inp.edges, inp.cls); }
  catch (e) { R = null; $('steptext').textContent = '実行中にエラーが発生しました：' + e.message; return; }
  rebuildSteps(0);
}
function rebuildSteps(keepIdx) {
  const detail = $('detail').checked;
  steps = [];
  R.trace.forEach((s, k) => { if (detail || !s.detail) steps.push(k); });
  let best = 0; for (let k = 0; k < steps.length; k++) if (steps[k] <= keepIdx) best = k;
  pos = best;
  const sl = $('slider'); sl.max = steps.length - 1; sl.value = pos;
  const mk = $('marks'); mk.innerHTML = '';
  const N = Math.max(1, steps.length - 1);
  steps.forEach((ti, k) => {
    const t = R.trace[ti].type; let c = null;
    if (t === 'run') c = 'p'; else if (t === 'augment') c = 'a'; else if (t === 'contract') c = 'f';
    if (c) { const i = document.createElement('i'); i.className = c; i.style.left = (k / N * 100) + '%'; mk.appendChild(i); }
  });
  buildLog(); render();
}

// ---------- helpers ----------
const potColor = p => classColor.get(p) || (String(p).startsWith('•') ? '#3b3f4c' : '#888');
const potText = p => String(p).startsWith('t') && /^t\d+$/.test(p) ? 'T' + p.slice(1) : p;
function svgSize(svg) { const r = svg.getBoundingClientRect(); return [Math.max(200, r.width), Math.max(200, r.height)]; }
function hullPath(pts) {
  if (pts.length === 1) { const [x, y] = pts[0]; return `M${x - 0.01},${y}L${x + 0.01},${y}`; }
  const P = pts.slice().sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const cross = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]);
  const lo = [], up = [];
  for (const p of P) { while (lo.length >= 2 && cross(lo[lo.length - 2], lo[lo.length - 1], p) <= 0) lo.pop(); lo.push(p); }
  for (let i = P.length - 1; i >= 0; i--) { const p = P[i]; while (up.length >= 2 && cross(up[up.length - 2], up[up.length - 1], p) <= 0) up.pop(); up.push(p); }
  return 'M' + lo.slice(0, -1).concat(up.slice(0, -1)).map(p => p.map(z => z.toFixed(1)).join(',')).join('L') + 'Z';
}
let gMap = null;
function fitPoints(W, H, pad) {
  const sc = Math.min(W - 2 * pad, H - 2 * pad);
  let x1 = 0, y1 = 0; for (const [x, y] of gpos) { x1 = Math.max(x1, x); y1 = Math.max(y1, y); }
  const ox = (W - sc * x1) / 2, oy = (H - sc * y1) / 2;
  return { ox, oy, sc, P: gpos.map(([x, y]) => [ox + x * sc, oy + y * sc]) };
}
function nodeShape(x, y, o) {
  // o: {term, label, pot, cls[], r, dashed, halo, cover, faded}
  const r = o.r;
  let s = `<g class="v ${o.cls || ''}" data-v="${o.key}" transform="translate(${x.toFixed(1)},${y.toFixed(1)})"${o.faded ? ' opacity=".28"' : ''}>`;
  if (o.halo) s += `<circle r="${r + 7}" fill="none" stroke="#f5b700" stroke-width="7" opacity=".55"/>`;
  if (o.sHalo) s += `<circle r="${r + 7}" fill="none" stroke="#2a9d8f" stroke-width="6" opacity=".45"/>`;
  const label = String(o.label);
  const w = Math.max(2 * r, label.length * 7 + 10);
  if (o.term) {
    const col = potColor(o.pot);
    s += `<rect class="body" x="${-w / 2}" y="${-r}" width="${w}" height="${2 * r}" rx="5" style="fill:${tint(col)};stroke:${col};stroke-width:2.4${o.dashed ? ';stroke-dasharray:4 3' : ''}"/>`;
    s += `<text class="id" style="font-size:${label.length > 3 ? 10.5 : 12}px">${esc(label)}</text>`;
    s += `<text class="pot" x="${w / 2 + 2}" y="${-r - 3}" style="fill:${col};text-anchor:start">${esc(potText(o.pot))}</text>`;
  } else {
    s += `<circle class="body" r="${r}"${o.dashed ? ' style="stroke-dasharray:4 3"' : ''}/>`;
    s += `<text class="id" style="font-size:${label.length > 3 ? 10.5 : 12}px">${esc(label)}</text>`;
  }
  if (o.cover) s += `<circle cx="${-w / 2 - 2}" cy="${-r - 2}" r="8" fill="#1b2130"/><text class="cov" x="${-w / 2 - 2}" y="${-r + 1.5}">${o.cover}</text>`;
  return s + '</g>';
}
const DEFS = '';
function tint(hex) { const n = parseInt(hex.slice(1), 16), f = c => Math.round(c + (255 - c) * 0.86); return `rgb(${f(n >> 16 & 255)},${f(n >> 8 & 255)},${f(n & 255)})`; }

// ---------- left panel: original graph ----------
function renderOrig(s) {
  const svg = $('gsvg'); const [W, H] = svgSize(svg);
  const F = fitPoints(W, H, 40), P = F.P; gMap = F;
  const r = IN.n > 16 ? 11 : 13;
  let o = '';
  // dragons (larger first)
  const ds = s.dragons.slice().sort((a, b) => b.mem.length - a.mem.length);
  for (const d of ds) {
    const c = DRAGON_COLORS[(parseInt(d.name.slice(1)) - 1) % DRAGON_COLORS.length];
    o += `<g opacity=".18"><path d="${hullPath(d.mem.map(v => P[v]))}" fill="${c}" stroke="${c}" stroke-width="${2 * r + 22}" stroke-linejoin="round" stroke-linecap="round"/></g>`;
  }
  // which original vertices still exist in the working graph (for reductions inside the lemma)
  const alive = new Set(); if (s.G) for (const v of s.G.nodes) for (const x of v.mem) alive.add(x);
  const deep = s.depth >= 2;
  for (const [a, b] of IN.edges) o += `<path class="e plain" d="M${P[a][0].toFixed(1)},${P[a][1].toFixed(1)}L${P[b][0].toFixed(1)},${P[b][1].toFixed(1)}"/>`;
  s.topP.forEach((p, i) => {
    const d = 'M' + p.nodes.map(v => P[v].map(z => z.toFixed(1)).join(',')).join('L');
    o += `<path class="e pk" d="${d}" style="stroke:${PATH_COLORS[i % PATH_COLORS.length]}"/>`;
  });
  for (const d of ds) {
    const c = DRAGON_COLORS[(parseInt(d.name.slice(1)) - 1) % DRAGON_COLORS.length];
    let cx = 0, cy = 0; for (const v of d.mem) { cx += P[v][0]; cy += P[v][1]; } cx /= d.mem.length; cy /= d.mem.length;
    let top = Infinity; for (const v of d.mem) top = Math.min(top, P[v][1]);
    o += `<text class="hlab" x="${cx.toFixed(1)}" y="${(top - r - 16).toFixed(1)}" text-anchor="middle" fill="${c}">${esc(d.name)}</text>`;
  }
  const hl = new Set(); if (s.G) for (const v of s.hlV) { const nd = s.G.nodeMap.get(v); if (nd) for (const x of nd.mem) hl.add(x); }
  const multi = new Set([].concat(...s.dragons.map(d => d.multi)));
  for (let v = 0; v < IN.n; v++) {
    const term = IN.cls.has(v);
    o += nodeShape(P[v][0], P[v][1], { key: 'o' + v, term, label: v, pot: IN.cls.get(v), r, halo: hl.has(v), faded: deep && !alive.has(v) && s.G !== R.G0, dashed: multi.has(v) });
  }
  svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
  svg.innerHTML = o;
}

// ---------- right panel: working p-graph ----------
function renderWork(s) {
  const svg = $('lsvg'); const [W, H] = svgSize(svg);
  const G = s.G; if (!G) { svg.innerHTML = ''; return; }
  const r = IN.n > 16 ? 11 : 13;
  const L = workLayout(G), pad = 50;
  let x1 = 0, y1 = 0; for (const [x, y] of L.values()) { x1 = Math.max(x1, x); y1 = Math.max(y1, y); }
  const sc = Math.min(W - 2 * pad, H - 2 * pad), ox = (W - sc * x1) / 2, oy = (H - sc * y1) / 2;
  const pos = new Map();
  for (const v of G.nodes) { const [x, y] = L.get(v.id); pos.set(v.id, [ox + x * sc, oy + y * sc]); }
  // separate coincident nodes
  const ids = G.nodes.map(v => v.id);
  for (let it = 0; it < 30; it++) for (let i = 0; i < ids.length; i++) for (let j = i + 1; j < ids.length; j++) {
    const a = pos.get(ids[i]), b = pos.get(ids[j]); const dx = b[0] - a[0], dy = b[1] - a[1], d = Math.hypot(dx, dy);
    if (d < 2.6 * r) { const k = (2.6 * r - d) / 2 / (d || 1), ux = d ? dx : 1, uy = d ? dy : 0; a[0] -= ux * k; a[1] -= uy * k; b[0] += ux * k; b[1] += uy * k; }
  }
  const P = id => pos.get(id);
  // edge geometry with parallel-edge offsets and loops
  const groups = new Map();
  for (const e of G.edges) { const k = e.u === e.v ? 'L' + e.u : (String(e.u) < String(e.v) ? e.u + '|' + e.v : e.v + '|' + e.u); if (!groups.has(k)) groups.set(k, []); groups.get(k).push(e); }
  const geo = new Map();
  for (const [, list] of groups) list.forEach((e, i) => {
    if (e.u === e.v) {
      const [x, y] = P(e.u), rr = 13 + i * 6;
      geo.set(e.id, { d: `M${x - 6},${y - r}C${x - rr * 1.6},${y - r - rr * 2.4} ${x + rr * 1.6},${y - r - rr * 2.4} ${x + 6},${y - r}`, mx: x, my: y - r - rr * 1.9 });
      return;
    }
    const [x1, y1] = P(e.u), [x2, y2] = P(e.v);
    const off = (i - (list.length - 1) / 2) * 22;
    const mx = (x1 + x2) / 2, my = (y1 + y2) / 2, len = Math.hypot(x2 - x1, y2 - y1) || 1;
    const nx = -(y2 - y1) / len, ny = (x2 - x1) / len;
    const cx = mx + nx * off * 1.6, cy = my + ny * off * 1.6;
    geo.set(e.id, { d: off ? `M${x1.toFixed(1)},${y1.toFixed(1)}Q${cx.toFixed(1)},${cy.toFixed(1)} ${x2.toFixed(1)},${y2.toFixed(1)}` : `M${x1.toFixed(1)},${y1.toFixed(1)}L${x2.toFixed(1)},${y2.toFixed(1)}`, mx: mx + nx * off * 0.8, my: my + ny * off * 0.8 });
  });
  let o = '';
  const walkE = s.walk ? s.walk.edges : [];
  const sE = s.S ? s.S.edges : [];
  const hlE = new Set(s.hlE);
  for (const e of walkE) o += `<path class="e walk" d="${geo.get(e).d}"/>`;
  for (const e of sE) if (geo.has(e)) o += `<path class="e sS" d="${geo.get(e).d}"/>`;
  for (const e of G.edges) o += `<path class="e plain" d="${geo.get(e.id).d}"${hlE.has(e.id) ? ' style="stroke:#7a7f8c;stroke-width:2.4"' : ''}/>`;
  (s.P || []).forEach((p, i) => { for (const e of p.edges) o += `<path class="e pk" d="${geo.get(e).d}" style="stroke:${PATH_COLORS[i % PATH_COLORS.length]}"/>`; });
  for (const e of G.edges) { const t = labStr(e.lab); if (t) { const g = geo.get(e.id); o += `<text class="e lab" x="${g.mx.toFixed(1)}" y="${(g.my - 3).toFixed(1)}" text-anchor="middle">${esc(t)}</text>`; } }
  const hl = new Set(s.hlV), sN = new Set(s.S ? (s.S.type === 'rod' ? [s.S.t, s.S.u] : s.S.nodes) : []);
  for (const v of G.nodes) {
    const [x, y] = P(v.id);
    o += nodeShape(x, y, { key: 'w' + v.id, term: G.term.has(v.id), label: v.name, pot: G.term.get(v.id), r, halo: hl.has(v.id), sHalo: sN.has(v.id), dashed: v.kind !== 'orig', cover: s.c ? s.c.get(v.id) : 0 });
  }
  svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
  svg.innerHTML = o;
  wMap = { G, pos };
}
let wMap = null;
const layoutCache = new WeakMap();
function workLayout(G) { // stress layout of the working graph, started from the centroids of its members
  if (layoutCache.has(G) && layoutCache.get(G).ver === layoutVer) return layoutCache.get(G).pos;
  const ids = G.nodes.map(v => v.id), k = ids.length, idx = new Map(ids.map((v, i) => [v, i]));
  let P = G.nodes.map(v => { let x = 0, y = 0; for (const m of v.mem) { x += gpos[m][0]; y += gpos[m][1]; } return [x / v.mem.length, y / v.mem.length]; });
  if (G.nodes.every(v => v.kind === 'orig')) { const pos = new Map(ids.map((v, i) => [v, P[i]])); layoutCache.set(G, { pos, ver: layoutVer }); return pos; }
  const D = ids.map(s => { const d = new Array(k).fill(-1); d[idx.get(s)] = 0; const q = [s];
    for (let h = 0; h < q.length; h++) for (const a of G.adj.get(q[h])) { const j = idx.get(a.to); if (d[j] < 0) { d[j] = d[idx.get(q[h])] + 1; q.push(a.to); } }
    return d; });
  let maxd = 1; for (const d of D) for (const x of d) maxd = Math.max(maxd, x);
  for (const d of D) for (let j = 0; j < k; j++) if (d[j] < 0) d[j] = maxd + 1;
  // scale initial positions to graph-distance units
  let span = 0; for (let i = 0; i < k; i++) for (let j = 0; j < k; j++) span = Math.max(span, Math.hypot(P[i][0] - P[j][0], P[i][1] - P[j][1]));
  const f = span ? maxd / span : 1; P = P.map(([x, y], i) => [x * f + (i % 3) * 0.01, y * f + (i % 2) * 0.01]);
  for (let it = 0; it < 200; it++) for (let i = 0; i < k; i++) {
    let nx = 0, ny = 0, den = 0;
    for (let j = 0; j < k; j++) { if (i === j) continue; const d = D[i][j], w = 1 / (d * d), dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], dist = Math.hypot(dx, dy) || 1e-6;
      nx += w * (P[j][0] + d * dx / dist); ny += w * (P[j][1] + d * dy / dist); den += w; }
    if (den) P[i] = [nx / den, ny / den];
  }
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  for (const [x, y] of P) { x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y); }
  const sc = Math.max(x1 - x0, y1 - y0) || 1;
  const pos = new Map(ids.map((v, i) => [v, [(P[i][0] - x0) / sc, (P[i][1] - y0) / sc]]));
  layoutCache.set(G, { pos, ver: layoutVer });
  return pos;
}
let layoutVer = 0;

// ---------- side ----------
function workTitle(s) {
  if (s.frames.length) return s.frames.map(f => f.title);
  return [{ start: '元のグラフ G', run: 'G₁ = G', contract: `G${s.m + 1}（${s.m} 回縮約）`, grow: `G${s.m + 1}（${s.m} 回縮約）`, expand: '元のグラフ G', augment: '元のグラフ G', done: `G${s.m + 1}（${s.m} 回縮約）` }[s.type] || ''];
}
function renderSide(s) {
  const chip = $('chip'); chip.className = 'chip ' + s.type; chip.textContent = TYPE_LABEL[s.type] || s.type;
  $('phasechip').textContent = `A の ${s.run} 回目 · 縮約 ${s.m}` + (s.depth ? ` · 補題の深さ ${s.depth}` : '');
  $('stepno').textContent = `${pos + 1} / ${steps.length}`;
  $('steptext').innerHTML = esc(s.text) + (s.alt ? `<span class="altbadge alt${s.alt}">結論 (${s.alt})</span>` : '');
  const titles = workTitle(s);
  $('crumbs').innerHTML = titles.map((t, i) => `<span class="c${i === titles.length - 1 ? ' on' : ''}">${esc(t)}</span>`).join('<span>→</span>');
  $('wcap').textContent = s.depth ? '3-way 補題が今見ているグラフとパッキング' : (s.type === 'expand' || s.type === 'augment' || s.type === 'start' ? '元のグラフ' : '縮約の列の現在の段');
  const stat = (k, v) => `<div class="stat"><div class="k">${k}</div><div class="v">${v}</div></div>`;
  $('stats').innerHTML = stat('元のグラフのパッキング', s.topP.length) + stat('アルゴリズム A', s.run + ' 回目') + stat('縮約の段数 m', s.m) +
    stat('補題の再帰の深さ', s.depth || '–') + stat('作業中のパッキング', s.P ? s.P.length : '–') + stat('dragon の数', s.dragons.length);
  $('frames').innerHTML = s.frames.length ? s.frames.map((f, i) => `<div class="${i === s.frames.length - 1 ? 'top' : ''}">深さ ${i + 1}：${esc(f.title)}（端点 ${f.G.term.size}、道 ${f.P.length} 本）</div>`).join('')
    : '<div class="empty" style="background:none;font-family:var(--sans)">補題は呼び出されていません。</div>';
  $('dragons').innerHTML = s.dragons.length ? s.dragons.map(d => {
    const c = DRAGON_COLORS[(parseInt(d.name.slice(1)) - 1) % DRAGON_COLORS.length];
    return `<div class="petrow"><span class="sw" style="background:${c}"></span><span class="mono">${esc(d.name)}</span><span>${d.type === 'rod' ? 'rod' : '奇閉路'}から · {${d.mem.join(', ')}}${d.multi.length ? ` · 複数到達 {${d.multi.join(', ')}}` : ''}</span></div>`;
  }).join('') : '<div class="empty">まだ縮約していません。</div>';
  const cur = steps[pos]; let active = null;
  for (const el of $('log').children) { if (+el.dataset.t <= cur) active = el; el.classList.remove('on'); }
  if (active) { active.classList.add('on'); const lg = $('log'), top = active.offsetTop - lg.offsetTop; if (top < lg.scrollTop || top > lg.scrollTop + lg.clientHeight - 30) lg.scrollTop = top - 60; }
}
function buildLog() {
  const box = $('log'); box.innerHTML = '';
  const short = s => {
    switch (s.type) {
      case 'start': return '入力';
      case 'run': return `アルゴリズム A ${s.run} 回目（${s.topP.length} 本）`;
      case 'tw-walk': return `${'　'.repeat(s.depth - 1)}walk を発見`;
      case 'tw-case': return `${'　'.repeat(s.depth - 1)}${s.tag === 'case1' ? '場合 1' : s.tag === 'case2' ? '場合 2' : '場合 3'}`;
      case 'tw-reduce': return `${'　'.repeat(s.depth - 1)}縮約して深さ ${s.depth + 1} へ`;
      case 'tw-result': return `${'　'.repeat(s.depth - 1)}深さ ${s.depth} の結論 (${s.alt})`;
      case 'contract': return `縮約 → ${s.dragons[s.dragons.length - 1].name}`;
      case 'grow': return '1 本増加';
      case 'expand': return '展開';
      case 'augment': return `パッキング ${s.topP.length} 本`;
      case 'done': return `終了：最大 ${s.topP.length} 本`;
      default: return TYPE_LABEL[s.type];
    }
  };
  R.trace.forEach((s, ti) => {
    if (s.detail) return;
    const el = document.createElement('div'); el.dataset.t = ti;
    if (s.type === 'run' || s.type === 'done') el.className = 'ph';
    el.innerHTML = `<span class="n">${ti + 1}</span><span>${esc(short(s))}</span>`;
    el.onclick = () => { stop(); let k = steps.indexOf(ti); if (k < 0) k = 0; go(k); };
    box.appendChild(el);
  });
}

// ---------- main ----------
function render() {
  if (!R || !steps.length) return;
  const s = R.trace[steps[pos]];
  renderOrig(s); renderWork(s); renderSide(s);
  $('slider').value = pos;
}
function go(k) { pos = Math.max(0, Math.min(steps.length - 1, k)); render(); }
function jumpMajor(dir) {
  const isMark = t => ['run', 'contract', 'grow', 'augment', 'done', 'tw-reduce', 'tw-result'].includes(R.trace[t].type);
  let k = pos + dir; while (k >= 0 && k < steps.length && !isMark(steps[k])) k += dir; go(k);
}
function play() {
  if (pos >= steps.length - 1) pos = 0;
  playing = true; $('playIcon').innerHTML = '<path d="M3 2h4v12H3zM9 2h4v12H9z"/>';
  const tick = () => { if (!playing) return; if (pos >= steps.length - 1) { stop(); return; } go(pos + 1); timer = setTimeout(tick, +$('speed').value); };
  timer = setTimeout(tick, 150);
}
function stop() { playing = false; clearTimeout(timer); $('playIcon').innerHTML = '<path d="M4 2v12l10-6z"/>'; }
function legend() {
  const L = (svg, t) => `<span><svg width="26" height="14">${svg}</svg>${t}</span>`;
  $('legend').innerHTML =
    L('<rect x="5" y="2" width="16" height="10" rx="3" fill="#2563eb22" stroke="#2563eb" stroke-width="2"/>', '端点（色・文字＝クラス／ポテンシャル）') +
    L('<circle cx="13" cy="7" r="5.5" fill="#fff" stroke="#1b2130" stroke-width="1.5"/>', '非端点') +
    L('<line x1="2" y1="7" x2="24" y2="7" stroke="#d61f69" stroke-width="5"/>', 'パッキングの道') +
    L('<line x1="2" y1="7" x2="24" y2="7" stroke="#f5b700" stroke-width="8" opacity=".55"/>', '非回帰 A-walk') +
    L('<line x1="2" y1="7" x2="24" y2="7" stroke="#2a9d8f" stroke-width="8" opacity=".4"/>', 'rod・奇閉路') +
    L('<rect x="5" y="2" width="16" height="10" rx="3" fill="#fff" stroke="#3b3f4c" stroke-width="2" stroke-dasharray="3 2"/>', '縮約でできた点／複数到達の点') +
    L('<text x="2" y="11" style="font:700 9px var(--mono);fill:#7c4dde">•1↔A</text>', '辺のラベル') +
    L('<circle cx="13" cy="7" r="6.5" fill="#1b2130"/><text x="13" y="10" text-anchor="middle" style="font:700 9px var(--mono);fill:#fff">1</text>', '2-被覆の値');
}
function setupPointer() {
  const tip = $('tip');
  const info = key => {
    const s = R.trace[steps[pos]];
    if (key[0] === 'o') {
      const v = +key.slice(1);
      const d = s.dragons.find(x => x.mem.includes(v));
      return `<b>頂点 ${v}</b><br>${IN.cls.has(v) ? `端点・クラス ${esc(potText(IN.cls.get(v)))}` : '非端点'}` + (d ? `<br>${esc(d.name)} に含まれる${d.multi.includes(v) ? '（複数のポテンシャルで到達可能）' : ''}` : '');
    }
    const G = s.G, id = isNaN(+key.slice(1)) ? key.slice(1) : +key.slice(1), nd = G.nodeMap.get(id);
    if (!nd) return '';
    const deg = G.adj.get(id).length;
    return `<b>${esc(nd.name)}</b><br>元の頂点 {${nd.mem.join(', ')}}<br>${G.term.has(id) ? `端点・ポテンシャル <span class="mono">${esc(potText(G.term.get(id)))}</span>` : '非端点'}<br>次数 ${deg}` + (s.c && s.c.get(id) ? `<br>2-被覆の値 ${s.c.get(id)}` : '');
  };
  let drag = null;
  for (const id of ['gsvg', 'lsvg']) {
    const svg = $(id);
    svg.addEventListener('pointermove', ev => {
      const g = ev.target.closest && ev.target.closest('.v');
      if (g && drag === null) { tip.innerHTML = info(g.dataset.v); tip.style.display = 'block'; tip.style.left = (ev.clientX + 14) + 'px'; tip.style.top = (ev.clientY + 12) + 'px'; }
      else tip.style.display = 'none';
    });
    svg.addEventListener('pointerleave', () => tip.style.display = 'none');
  }
  const gs = $('gsvg');
  gs.addEventListener('pointerdown', ev => { const g = ev.target.closest('.v'); if (!g) return; drag = +g.dataset.v.slice(1); gs.setPointerCapture(ev.pointerId); tip.style.display = 'none'; });
  gs.addEventListener('pointermove', ev => {
    if (drag === null) return;
    const r = gs.getBoundingClientRect();
    gpos[drag] = [(ev.clientX - r.left - gMap.ox) / gMap.sc, (ev.clientY - r.top - gMap.oy) / gMap.sc]; layoutVer++;
    render();
  });
  const end = () => { drag = null; };
  gs.addEventListener('pointerup', end); gs.addEventListener('pointercancel', end);
}
function init() {
  const sel = $('preset');
  for (const p of PRESETS) { const o = document.createElement('option'); o.value = p.id; o.textContent = p.name; sel.appendChild(o); }
  const custom = document.createElement('option'); custom.value = 'custom'; custom.textContent = '（入力したグラフ）'; custom.hidden = true; sel.appendChild(custom);
  sel.onchange = () => { const p = PRESETS.find(x => x.id === sel.value); if (p) { stop(); load(p.text); } };
  $('editBtn').onclick = () => { $('inputText').value = currentText; $('inputErr').textContent = ''; $('editDlg').showModal(); };
  $('cancelBtn').onclick = () => $('editDlg').close();
  $('genBtn').onclick = () => { const n = Math.max(3, Math.min(18, +$('rn').value || 9)), p = Math.max(0.05, Math.min(1, +$('rp').value || .3)), k = Math.max(1, Math.min(6, +$('rk').value || 3)); $('inputText').value = randomText(n, p, k); $('inputErr').textContent = ''; };
  $('runBtn').onclick = () => { try { parseInput($('inputText').value); } catch (e) { $('inputErr').textContent = e.message; return; } stop(); load($('inputText').value); sel.value = 'custom'; $('editDlg').close(); };
  $('randBtn').onclick = () => {
    stop(); let t = null;
    for (let k = 0; k < 60; k++) {
      const c = randomText(8 + Math.floor(Math.random() * 3), 0.28, 3);
      try { const g = parseInput(c); if (g.cls.size < 4) continue; const r = runPap(g.n, g.edges, g.cls); t = c; if (r.trace.some(s => s.type === 'contract') && r.trace.some(s => s.type === 'tw-reduce')) break; } catch (e) { }
    }
    if (t) { load(t); sel.value = 'custom'; }
  };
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
    if (document.querySelector('dialog[open]') || (/INPUT|TEXTAREA|SELECT/.test(e.target.tagName) && e.target.type !== 'range' && e.target.type !== 'checkbox')) return;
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
