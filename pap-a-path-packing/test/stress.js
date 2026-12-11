// 使い方: node test/stress.js [seed] [件数]   （環境変数 NR で頂点数の幅を変更）
// random graphs + random (non-maximum) initial packings to exercise all lemma cases
const { runPap } = require('../src/engine.js');
function mulberry(a) { return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
const rnd = mulberry(+(process.argv[2] || 1));
const { brute } = require('./brute.js');
const cnt = {}; let bad = 0;
const N = +(process.argv[3] || 5000);
for (let it = 0; it < N; it++) {
  const n = 4 + Math.floor(rnd() * (+process.env.NR||9)), p = 0.12 + rnd() * 0.35; const edges = [];
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (rnd() < p) edges.push(rnd() < .5 ? [a, b] : [b, a]);
  const cls = new Map(); const k = 2 + Math.floor(rnd() * 3); const single = rnd() < .3;
  for (let v = 0; v < n; v++) if (rnd() < 0.2 + rnd() * 0.5) cls.set(v, single ? 'T' + v : 'ABCD'[Math.floor(rnd() * k)]);
  // random initial packing: random greedy paths (random DFS)
  const adj = Array.from({ length: n }, () => []); for (const [u, v] of edges) { adj[u].push(v); adj[v].push(u); }
  const used = new Set(), initP = [];
  for (const t of [...cls.keys()].sort(() => rnd() - .5)) {
    if (used.has(t) || rnd() < 0.3) continue;
    // random walk search for a path to another-class terminal
    for (let tries = 0; tries < 6; tries++) {
      const path = [t], seen = new Set([t]); let cur = t, ok = false;
      for (let st = 0; st < n; st++) {
        const nb = adj[cur].filter(w => !seen.has(w) && !used.has(w)); if (!nb.length) break;
        const w = nb[Math.floor(rnd() * nb.length)]; path.push(w); seen.add(w);
        if (cls.has(w)) { ok = cls.get(w) !== cls.get(t); break; }
        cur = w;
      }
      if (ok) { initP.push(path); path.forEach(v => used.add(v)); break; }
    }
  }
  let r; try { r = runPap(n, edges, cls, { initP }); } catch (e) { bad++; if (bad < 4) console.log('ERR', e.message, JSON.stringify({ n, edges, cls: [...cls], initP })); continue; }
  const b = brute(n, edges, cls);
  if (b !== r.packing.length) { bad++; if (bad < 4) console.log('WRONG', b, r.packing.length, JSON.stringify({ n, edges, cls: [...cls], initP })); }
  for (const s of r.trace) {
    if (s.type === 'tw-result') { const m = s.text.match(/^(引き戻し（場合 \d）：G' の[^、。]{0,6}|[^→]{0,14})/); const key = (m ? m[1] : '?') + ' →alt' + s.alt; cnt[key] = (cnt[key] || 0) + 1; }
  }
}
console.log('bad', bad); console.log(cnt);
