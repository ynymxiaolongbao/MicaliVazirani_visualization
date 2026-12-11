// Pap (2008) "Packing non-returning A-paths algorithmically" — the algorithm of Section 7
// (sequence of contractions + the 3-way lemma of Section 8), with step tracing.
// p-graph: nodes, terminals with potentials psi, edge labels = permutations (sparse) or JJ.
'use strict';

// ---------- labels ----------
const ID = null;                       // identity label
const JJ = { jj: true };
function swapLab(x, y) {               // transposition (x y)
  if (x === y) return ID;
  const f = new Map([[x, y], [y, x]]);
  return { f, b: f };
}
function labStr(lab) {
  if (lab === ID) return '';
  if (lab.jj) return 'JJ';
  const seen = new Set(), parts = [];
  for (const [x, y] of lab.f) { if (seen.has(x)) continue; seen.add(x); seen.add(y); parts.push(`${x}↔${y}`); }
  return parts.join(' ');
}

// ---------- p-graph ----------
let NODE_SEQ = 0;
function mkGraph(nodes, term, edges) {
  const g = { nodes, term, edges, nodeMap: new Map(), edgeMap: new Map(), adj: new Map() };
  for (const v of nodes) { g.nodeMap.set(v.id, v); g.adj.set(v.id, []); }
  for (const e of edges) {
    g.edgeMap.set(e.id, e);
    if (e.u === e.v) { g.adj.get(e.u).push({ e: e.id, to: e.u }); continue; }
    g.adj.get(e.u).push({ e: e.id, to: e.v });
    g.adj.get(e.v).push({ e: e.id, to: e.u });
  }
  return g;
}
const isTerm = (g, v) => g.term.has(v);
function applyEdge(g, eid, from, x) {
  if (x === 'jj') return 'jj';
  const e = g.edgeMap.get(eid), lab = e.lab;
  if (lab === ID) return x;
  if (lab.jj) return 'jj';
  const m = from === e.u ? lab.f : lab.b;
  return m.has(x) ? m.get(x) : x;
}
const other = (g, eid, v) => { const e = g.edgeMap.get(eid); return e.u === v ? e.v : e.u; };
function edgesBetween(g, x, y) { return g.adj.get(x).filter(a => a.to === y).map(a => a.e); }

// path = { nodes:[...], edges:[...] }
function walkEnd(g, nodes, edges) {
  let x = g.term.get(nodes[0]);
  for (let i = 0; i < edges.length; i++) x = applyEdge(g, edges[i], nodes[i], x);
  return x;
}
function nonReturning(g, nodes, edges) { return walkEnd(g, nodes, edges) !== g.term.get(nodes[nodes.length - 1]); }
function pathErr(g, p) {
  const { nodes, edges } = p;
  if (nodes.length < 2 || edges.length !== nodes.length - 1) return 'shape';
  if (!isTerm(g, nodes[0]) || !isTerm(g, nodes[nodes.length - 1])) return 'ends not terminals';
  for (let i = 1; i < nodes.length - 1; i++) if (isTerm(g, nodes[i])) return 'internal terminal';
  if (new Set(nodes).size !== nodes.length) return 'repeats node';
  for (let i = 0; i < edges.length; i++) {
    const e = g.edgeMap.get(edges[i]);
    if (!e) return 'missing edge ' + edges[i];
    if (!((e.u === nodes[i] && e.v === nodes[i + 1]) || (e.v === nodes[i] && e.u === nodes[i + 1]))) return 'edge mismatch';
  }
  if (!nonReturning(g, nodes, edges)) return 'returning';
  return null;
}
function packingErr(g, P) {
  const used = new Set();
  for (const p of P) {
    const er = pathErr(g, p); if (er) return er + ' in [' + p.nodes.join(',') + ']';
    for (const v of p.nodes) { if (used.has(v)) return 'not disjoint at ' + v; used.add(v); }
  }
  return null;
}
const rev = p => ({ nodes: p.nodes.slice().reverse(), edges: p.edges.slice().reverse() });
const covered = P => { const s = new Set(); for (const p of P) for (const v of p.nodes) s.add(v); return s; };

// structure S: {type:'rod', t, u, edges} | {type:'cycle', nodes, edges}  (edges[i] joins nodes[i], nodes[i+1])
function structNodes(S) { return S.type === 'rod' ? [S.t, S.u] : S.nodes.slice(); }
function structErr(g, S, R) {
  if (S.type === 'rod') {
    if (!isTerm(g, S.t) || isTerm(g, S.u) || S.t === S.u) return 'rod shape';
    if (!edgesBetween(g, S.t, S.u).length) return 'rod no edge';
  } else {
    const k = S.nodes.length;
    if (k % 2 !== 1 || new Set(S.nodes).size !== k) return 'cycle shape';
    for (let i = 0; i < k; i++) {
      const a = S.nodes[i], b = S.nodes[(i + 1) % k], e = g.edgeMap.get(S.edges[i]);
      if (!isTerm(g, a)) return 'cycle non-terminal';
      if (!e || !((e.u === a && e.v === b) || (e.u === b && e.v === a))) return 'cycle edge mismatch';
      if (!nonReturning(g, [a, b], [S.edges[i]])) return 'cycle edge returning';
    }
  }
  const Sn = new Set(structNodes(S));
  const inside = R.filter(p => p.nodes.some(v => Sn.has(v)));
  for (const p of inside) if (!p.nodes.every(v => Sn.has(v))) return 'path crosses S';
  const need = S.type === 'rod' ? 0 : (S.nodes.length - 1) / 2;
  if (inside.length !== need) return `inside ${inside.length} != ${need}`;
  return null;
}

// non-returning A-walk search from exposed terminals (BFS over (node, potential))
function findWalk(g, P) {
  const cov = covered(P);
  const starts = g.nodes.map(v => v.id).filter(v => isTerm(g, v) && !cov.has(v));
  for (const s of starts) {
    const start = { v: s, x: g.term.get(s), prev: null, e: null };
    const q = [start], seen = new Set([s + '|' + start.x]);
    for (let h = 0; h < q.length; h++) {
      const st = q[h];
      if (st !== start && isTerm(g, st.v)) continue;
      for (const { e, to } of g.adj.get(st.v)) {
        const x = applyEdge(g, e, st.v, st.x);
        if (isTerm(g, to)) {
          if (x !== g.term.get(to)) {
            const nodes = [to], edges = [e];
            for (let c = st; c; c = c.prev) { nodes.push(c.v); if (c.e !== null) edges.push(c.e); }
            return { nodes: nodes.reverse(), edges: edges.reverse() };
          }
          continue;
        }
        const k = to + '|' + x;
        if (seen.has(k)) continue;
        seen.add(k); q.push({ v: to, x, prev: st, e });
      }
    }
  }
  return null;
}
// 2-cover check: c·W >= 2 for every non-returning A-walk
function coverErr(g, c) {
  // search walks with total c-weight <= 1
  for (const s of g.nodes.map(v => v.id).filter(v => isTerm(g, v))) {
    const w0 = c.get(s) || 0; if (w0 > 1) continue;
    const st0 = { v: s, x: g.term.get(s), w: w0 };
    const q = [st0], seen = new Set();
    for (let h = 0; h < q.length; h++) {
      const st = q[h];
      if (st !== st0 && isTerm(g, st.v)) continue;
      for (const { e, to } of g.adj.get(st.v)) {
        const x = applyEdge(g, e, st.v, st.x), w = st.w + (c.get(to) || 0);
        if (w > 1) continue;
        if (isTerm(g, to)) { if (x !== g.term.get(to)) return `walk from ${s} to ${to}`; continue; }
        const k = to + '|' + x + '|' + w;
        if (seen.has(k)) continue; seen.add(k); q.push({ v: to, x, w });
      }
    }
  }
  return null;
}

// ---------- main ----------
function runPap(n, edgeList, classes, opts) {
  const DBG = opts && opts.debug;
  opts = opts || {};
  NODE_SEQ = n;
  let FRESH = 0;
  const freshPot = () => '•' + (++FRESH);
  const trace = [];
  const nodes0 = [];
  for (let v = 0; v < n; v++) nodes0.push({ id: v, mem: [v], name: String(v), kind: 'orig' });
  const term0 = new Map();
  for (const [v, cls] of classes) term0.set(v, cls);
  const edges0 = edgeList.map(([u, v], i) => ({ id: i, u, v, lab: ID }));
  const G0 = mkGraph(nodes0, term0, edges0);

  let topP = [];            // packing in G0
  if (opts.initP) { // optional initial packing given as vertex lists (testing)
    topP = opts.initP.map(ns => ({ nodes: ns.slice(), edges: ns.slice(1).map((v, i) => edgesBetween(G0, ns[i], v)[0]) }));
    const er = packingErr(G0, topP); if (er) throw new Error('initial packing invalid: ' + er);
  }
  let dragons = [];         // current family Z_i of pre-image dragons {id, mem, pot, dot, name, type}
  let mCount = 0;           // number of contractions in the current run
  let runNo = 0;
  const stack = [];         // 3-way lemma recursion frames {G, P, title, depth}
  let work = null;

  const toOrig = (G, v) => G.nodeMap.get(v).mem;
  function snap(type, text, o) {
    o = o || {};
    if (opts.debug) console.log('['+stack.length+'] '+type+': '+text);
    trace.push({
      type, text, detail: o.detail || 0, run: runNo, m: mCount, depth: stack.length,
      topP: topP.map(p => ({ nodes: p.nodes.slice(), edges: p.edges.slice() })),
      dragons: dragons.map(D => ({ id: D.id, mem: D.mem.slice(), type: D.type, name: D.name, multi: D.mem.filter(v => D.pot.get(v) === 'multi') })),
      frames: stack.map(f => ({ G: f.G, P: f.P, title: f.title, red: f.red || null })),
      G: o.G || (stack.length ? stack[stack.length - 1].G : null),
      P: o.P || (stack.length ? stack[stack.length - 1].P : null),
      walk: o.walk || null, S: o.S || null, c: o.c || null, hlV: o.hlV || [], hlE: o.hlE || [],
      newP: o.newP || null, tag: o.tag || null, alt: o.alt || null,
    });
  }
  const nm = (G, v) => G.nodeMap.get(v).name;
  const pstr = (G, p) => p.nodes.map(v => nm(G, v)).join('–');

  // ---- dragons of the current sequence of contractions: pre-images Z in the ORIGINAL graph ----
  // Reachability inside G[Z] is taken from the definition (Section 5). The paper maintains it with
  // dragon-decompositions (Section 10); here it is computed exactly by search, which is fine for small graphs.
  const cls0 = v => term0.get(v);
  const eBetween0 = new Map(); for (const e of edges0) eBetween0.set(Math.min(e.u, e.v) + ',' + Math.max(e.u, e.v), e.id);
  const eid0 = (x, y) => eBetween0.get(Math.min(x, y) + ',' + Math.max(x, y));
  const adj0 = Array.from({ length: n }, () => []); for (const e of edges0) { adj0[e.u].push(e.v); adj0[e.v].push(e.u); }
  const packMemo = new Map();
  // maximum S-path packing inside vertex mask (BigInt-free: masks as numbers, n <= 30)
  function maxPack(mask) {
    if (packMemo.has(mask)) return packMemo.get(mask);
    let t = -1;
    for (let v = 0; v < n; v++) if ((mask >> v & 1) && term0.has(v)) { t = v; break; }
    let best = { val: 0, path: null, rest: 0 };
    if (t >= 0) {
      const m1 = mask & ~(1 << t);
      const r0 = maxPack(m1); best = { val: r0.val, path: null, rest: m1 };
      const path = [t];
      const dfs = (v, m) => {
        for (const w of adj0[v]) {
          if (!(m >> w & 1)) continue;
          if (term0.has(w)) {
            if (cls0(w) !== cls0(t)) {
              const m2 = m & ~(1 << w), r = maxPack(m2);
              if (r.val + 1 > best.val) best = { val: r.val + 1, path: path.concat([w]), rest: m2 };
            }
            continue;
          }
          path.push(w); dfs(w, m & ~(1 << w)); path.pop();
        }
      };
      dfs(t, m1);
    }
    packMemo.set(mask, best);
    return best;
  }
  function packOf(mask) { const out = []; let m = mask; for (;;) { const r = maxPack(m); if (!r.val) break; if (r.path) out.push(pathFromNodes(r.path)); m = r.rest; } return out; }
  function pathFromNodes(ns) { return { nodes: ns.slice(), edges: ns.slice(1).map((v, i) => eid0(ns[i], v)) }; }
  const maskOf = set => set.reduce((m, v) => m | (1 << v), 0);
  // half-A-paths inside Z ending at x, grouped by the class of their start: returns Map class -> {H, inner}
  function halfOptions(Z, x) {
    const mZ = maskOf(Z), mu = (Z.filter(v => term0.has(v)).length - 1) / 2;
    const opts = new Map();
    if (term0.has(x)) { // only the empty half-path
      const rest = mZ & ~(1 << x);
      if (maxPack(rest).val >= mu) opts.set(cls0(x), { H: [x], rest });
      return opts;
    }
    for (const s of Z) {
      if (!term0.has(s) || opts.has(cls0(s))) continue;
      const path = [s];
      const dfs = (v, m) => {
        if (opts.has(cls0(s))) return;
        for (const w of adj0[v]) {
          if (!(m >> w & 1) || term0.has(w)) continue;
          if (w === x) { const rest = m & ~(1 << w); if (maxPack(rest).val >= mu) { opts.set(cls0(s), { H: path.concat([w]), rest }); return; } continue; }
          path.push(w); dfs(w, m & ~(1 << w)); path.pop();
          if (opts.has(cls0(s))) return;
        }
      };
      dfs(s, mZ & ~(1 << s));
    }
    return opts;
  }
  function reachMap(Z) {
    const pot = new Map();
    for (const v of Z) {
      const o = halfOptions(Z, v);
      if (!o.size) throw new Error('not a dragon: ' + v + ' unreachable');
      pot.set(v, o.size === 1 ? [...o.keys()][0] : 'multi');
    }
    return pot;
  }
  // G_i = G / Z_i  (Definition 8 applied to each pre-image dragon, in any order)
  function buildContracted(dragons) {
    const owner = new Map(); for (const D of dragons) for (const v of D.mem) owner.set(v, D);
    const nodes = [];
    for (let v = 0; v < n; v++) if (!owner.has(v)) nodes.push(nodes0[v]);
    for (const D of dragons) nodes.push({ id: D.id, mem: D.mem.slice(), name: D.name, kind: 'dragon' });
    const term = new Map();
    for (const [v, c] of term0) if (!owner.has(v)) term.set(v, c);
    for (const D of dragons) term.set(D.id, D.dot);
    const edges = [];
    for (const e of edges0) {
      const du = owner.get(e.u), dv = owner.get(e.v);
      if (du && du === dv) continue;
      if (!du && !dv) { edges.push(e); continue; }
      if (du && dv) {
        const px = du.pot.get(e.u), py = dv.pot.get(e.v);
        let lab;
        if (px === 'multi' || py === 'multi') lab = JJ;
        else lab = swapLab(dv.dot, py === px ? du.dot : py);
        edges.push({ id: e.id, u: du.id, v: dv.id, lab });
        continue;
      }
      const D = du || dv, x = du ? e.u : e.v, px = D.pot.get(x);
      edges.push({ id: e.id, u: du ? D.id : e.u, v: dv ? D.id : e.v, lab: px === 'multi' ? JJ : swapLab(D.dot, px) });
    }
    return mkGraph(nodes, term, edges);
  }
  // expansion of a packing of G/Z to the original graph (Claims 9, 10)
  function expandAll(dragons, Gc, Q) {
    const byId = new Map(dragons.map(D => [D.id, D]));
    const usedEnd = new Map(); // dragon id -> {x, cls, H, rest}
    const out = [];
    for (const p of Q) {
      const ends = [0, p.nodes.length - 1].map(k => {
        const v = p.nodes[k], D = byId.get(v);
        if (!D) return { fixed: cls0(v) };
        const e = G0.edgeMap.get(p.edges[k === 0 ? 0 : p.edges.length - 1]);
        const x = D.mem.includes(e.u) ? e.u : e.v;
        return { D, x, opts: halfOptions(D.mem, x) };
      });
      const choices = ends.map(E => E.fixed !== undefined ? [[E.fixed, null]] : [...E.opts.entries()]);
      let pick = null;
      for (const c0 of choices[0]) { for (const c1 of choices[1]) if (c0[0] !== c1[0]) { pick = [c0, c1]; break; } if (pick) break; }
      if (!pick) throw new Error('expansion failed');
      let nodes = p.nodes.slice(1, -1), edges = p.edges.slice();
      const head = pick[0][1] ? pick[0][1].H : [p.nodes[0]];
      const tail = pick[1][1] ? pick[1][1].H.slice().reverse() : [p.nodes[p.nodes.length - 1]];
      const full = head.concat(nodes, tail);
      out.push(pathFromNodes(full));
      ends.forEach((E, k) => { if (E.D) usedEnd.set(E.D.id, pick[k][1]); });
    }
    const perDragon = [];
    for (const D of dragons) {
      const u = usedEnd.get(D.id);
      const inner = packOf(u ? u.rest : maxPackMask(D));
      out.push(...inner);
      perDragon.push({ D, inner, end: u ? u.H : null });
    }
    return { P: out, perDragon };
  }
  function maxPackMask(D) { // dragon untouched: a maximum packing inside it (|A∩Z|-1)/2 paths
    return maskOf(D.mem);
  }
  function cyclePairs(S, j) { // pairs around the cycle leaving nodes[j] exposed
    const k = S.nodes.length, out = [];
    for (let t = 1; t < k; t += 2) {
      const i1 = (j + t) % k, i2 = (j + t + 1) % k;
      out.push({ nodes: [S.nodes[i1], S.nodes[i2]], edges: [S.edges[i1]] });
    }
    return out;
  }
  function pairPath(nodes, edges) { // nodes even count, edges[i] joins nodes[i], nodes[i+1]
    const out = [];
    for (let i = 0; i + 1 < nodes.length; i += 2) out.push({ nodes: [nodes[i], nodes[i + 1]], edges: [edges[i]] });
    return out;
  }

  // ---- merging nodes for the reductions of Section 8 ----
  function mergeReduce(G, removeEdges, removeNodes, mergeSet, name, newTerm) {
    // newTerm: Map of extra terminal assignments (b becomes terminal in case 1)
    const rmE = new Set(removeEdges), rmN = new Set(removeNodes), M = new Set(mergeSet);
    const id = NODE_SEQ++, dot = freshPot();
    const mem = []; for (const v of mergeSet) mem.push(...toOrig(G, v));
    const nodes = G.nodes.filter(v => !rmN.has(v.id) && !M.has(v.id)).concat([{ id, mem: mem.sort((a, b) => a - b), name, kind: 'merge' }]);
    const term = new Map([...G.term].filter(([v]) => !rmN.has(v) && !M.has(v)));
    term.set(id, dot);
    for (const [v, x] of (newTerm || [])) term.set(v, x);
    const edges = [];
    for (const e of G.edges) {
      if (rmE.has(e.id) || rmN.has(e.u) || rmN.has(e.v)) continue;
      const iu = M.has(e.u), iv = M.has(e.v);
      if (iu && iv) { // edge between two merged terminals: keep it as a loop (a 1-edge A-walk on the new terminal)
        edges.push({ id: e.id, u: id, v: id, lab: nonReturning(G, [e.u, e.v], [e.id]) ? JJ : ID });
        continue;
      }
      if (!iu && !iv) { edges.push(e); continue; }
      const x = iu ? e.u : e.v;
      const c = applyEdge(G, e.id, x, G.term.get(x));
      edges.push({ id: e.id, u: iu ? id : e.u, v: iv ? id : e.v, lab: c === 'jj' ? JJ : swapLab(dot, c) });
    }
    return { G2: mkGraph(nodes, term, edges), node: id, dot };
  }
  // side of an edge of G2 incident to merged node N: its endpoint (in G) inside mergeSet
  const sideIn = (G, eid, set) => { const e = G.edgeMap.get(eid); return set.includes(e.u) ? e.u : e.v; };
  // map a path of G2 to G replacing the merged node N by the side of its edge
  function mapEnds(G, p, N, set) {
    const nodes = p.nodes.slice();
    if (nodes[0] === N) nodes[0] = sideIn(G, p.edges[0], set);
    if (nodes[nodes.length - 1] === N) nodes[nodes.length - 1] = sideIn(G, p.edges[p.edges.length - 1], set);
    return { nodes, edges: p.edges.slice() };
  }
  function cycleAt(S, N) { // rotate so nodes[0] = N
    const k = S.nodes.length, j = S.nodes.indexOf(N);
    return { nodes: S.nodes.slice(j).concat(S.nodes.slice(0, j)), edges: S.edges.slice(j).concat(S.edges.slice(0, j)) };
  }
  function cycSides(G, C, set) { // sides of the two cycle edges at the merged node (C rotated to start there)
    const k = C.nodes.length;
    if (k === 1) { const e = G.edgeMap.get(C.edges[0]); return [e.u, e.v]; }
    return [sideIn(G, C.edges[0], set), sideIn(G, C.edges[k - 1], set)];
  }
  const rodOn = (G, t, u) => ({ type: 'rod', t, u, edges: edgesBetween(G, t, u) });

  // ---------- the 3-way lemma (Section 8), recursive ----------
  function threeWay(G, P, title) {
    stack.push({ G, P, title });
    const fr = stack[stack.length - 1];
    const res = threeWayBody(G, P, fr);
    // sanity checks
    if (res.alt === 1) { const er = packingErr(G, res.R); if (er || res.R.length !== P.length + 1) throw new Error('alt1 invalid: ' + (er || 'size')); }
    if (res.alt === 2) { const er = packingErr(G, res.R) || structErr(G, res.S, res.R); if (er || res.R.length !== P.length) throw new Error('alt2 invalid: ' + (er || 'size')); }
    if (res.alt === 3) { let s = 0; for (const x of res.c.values()) s += x; const er = coverErr(G, res.c); if (er || s !== 2 * P.length) throw new Error('alt3 invalid: ' + (er || 'sum')); }
    stack.pop();
    return res;
  }
  const altName = r => r.alt === 1 ? '（1）1 本多いパッキング' : r.alt === 2 ? `（2）同じ本数で ${r.S.type === 'rod' ? 'rod' : '奇閉路'} を備えたパッキング` : '（3）2-被覆（最大性の証拠）';
  function result(G, r, text) {
    snap('tw-result', text + ` → 補題の結論 ${altName(r)}。`, { G, P: r.R || null, S: r.S || null, c: r.c || null, alt: r.alt, tag: 'alt' + r.alt,
      hlV: r.S ? structNodes(r.S) : [] });
    return r;
  }

  function threeWayBody(G, P, fr) {
    const d = stack.length;
    const cov = covered(P);
    snap('tw-call', `3-way 補題（深さ ${d}）を ${fr.title} とパッキング（${P.length} 本）に適用します。まず「被覆されている端点に 1、それ以外に 0」を置いた c が 2-被覆か、つまり露出した端点から出る非回帰 A-walk がないかを調べます。`, { tag: 'call', detail: 1 });
    const W = findWalk(G, P);
    if (!W) {
      const c = new Map(); for (const v of cov) if (isTerm(G, v)) c.set(v, 1);
      return result(G, { alt: 3, c }, `露出した端点から出る非回帰 A-walk はありません。したがって c（被覆された端点 ${[...c.keys()].map(v => nm(G, v)).join(', ') || 'なし'} に 1）は 2-被覆で、Σc = ${2 * P.length} = 2|P|`);
    }
    const a = W.nodes[0], eab = W.edges[0], b = W.nodes[1];
    snap('tw-walk', `露出した端点 ${nm(G, a)} から非回帰 A-walk ${W.nodes.map(v => nm(G, v)).join('–')} が見つかりました。最初の辺 ${nm(G, a)}–${nm(G, b)} が既存の道とどう交わるかで場合分けします。`, { walk: W, hlV: [a, b], tag: 'walk' });
    if (!cov.has(b)) {
      if (W.edges.length === 1) {
        if (a === b) return result(G, { alt: 2, R: P, S: { type: 'cycle', nodes: [a], edges: [eab] } }, `walk は露出した端点 ${nm(G, a)} のループ 1 本で、非回帰的です。これは 1 点の奇閉路なので、P はこれを備えています`);
        const R = P.concat([{ nodes: [a, b], edges: [eab] }]);
        return result(G, { alt: 1, R }, `walk は 1 辺で、両端 ${nm(G, a)}, ${nm(G, b)} はどちらも露出した端点です。この辺をそのまま新しい道として加えます`);
      }
      const S = rodOn(G, a, b);
      return result(G, { alt: 2, R: P, S }, `最初の辺の先 ${nm(G, b)} はどの道にも使われていない非端点です。端点 ${nm(G, a)} と ${nm(G, b)} は rod をなし、P はこれと交わりません`);
    }
    const pi = P.findIndex(p => p.nodes.includes(b));
    const Pp = P[pi], others = P.filter((_, i) => i !== pi);
    if (isTerm(G, b)) {
      // ---- Case 2 ----
      const Q = Pp.nodes[Pp.nodes.length - 1] === b ? Pp : rev(Pp);
      const s1 = Q.nodes[0];
      snap('tw-case', `場合 2：${nm(G, b)} は端点で、道 ${pstr(G, Pp)} の端です。辺 ${nm(G, a)}–${nm(G, b)} は 1 辺の非回帰 A-path です。`, { hlV: Q.nodes.concat([a]), hlE: [eab].concat(Q.edges), tag: 'case2' });
      if (Q.edges.length > 1) {
        const R = others.concat([{ nodes: [a, b], edges: [eab] }]);
        const S = rodOn(G, s1, Q.nodes[1]);
        return result(G, { alt: 2, R, S }, `道が 2 辺以上あるので、道を ${nm(G, a)}–${nm(G, b)} に取り替えると、空いた ${nm(G, s1)}–${nm(G, Q.nodes[1])} が rod になります`);
      }
      const eP = Q.edges[0];
      const set = [s1, a];
      const red = mergeReduce(G, [], [b], set, `⟨${nm(G, s1)},${nm(G, a)}⟩`);
      const P2 = others;
      snap('tw-reduce', `道が 1 辺（${nm(G, s1)}–${nm(G, b)}）なので縮約します：G' = (G − ${nm(G, b)}) / {${nm(G, s1)}, ${nm(G, a)}}。${nm(G, b)} を消し、${nm(G, s1)} と ${nm(G, a)} を新しい端点 ${red.G2.nodeMap.get(red.node).name}（ポテンシャル ${red.dot}）にまとめ、この道を除いたパッキングで補題を再帰的に適用します。`, { hlV: [a, b, s1], tag: 'reduce' });
      const r2 = threeWay(red.G2, P2, `G'（深さ ${d + 1}）`);
      return lift2(G, red, set, b, { [a]: eab, [s1]: eP }, r2, d);
    }
    // b non-terminal on path Pp
    const i = Pp.nodes.indexOf(b);
    const side1 = { nodes: [a, b].concat(Pp.nodes.slice(0, i).reverse()), edges: [eab].concat(Pp.edges.slice(0, i).reverse()) };
    const side2 = { nodes: [a, b].concat(Pp.nodes.slice(i + 1)), edges: [eab].concat(Pp.edges.slice(i)) };
    const r1 = !nonReturning(G, side1.nodes, side1.edges), r2_ = !nonReturning(G, side2.nodes, side2.edges);
    if (r1 && r2_) throw new Error('both returning');
    if (r1 || r2_) {
      // ---- Case 1 ----
      const Q = r1 ? Pp : rev(Pp);
      const j = Q.nodes.indexOf(b), s1 = Q.nodes[0];
      const good = r1 ? side2 : side1;
      snap('tw-case', `場合 1：${nm(G, b)} は道 ${pstr(G, Pp)} 上の非端点です。${nm(G, a)}–${nm(G, b)} から ${nm(G, s1)} 側へ進む A-path は回帰的、反対側 ${nm(G, Q.nodes[Q.nodes.length - 1])} へ進む A-path は非回帰的です。`, { hlV: Q.nodes.concat([a]), hlE: [eab].concat(Q.edges), tag: 'case1' });
      if (j > 1) {
        const R = others.concat([good]);
        const S = rodOn(G, s1, Q.nodes[1]);
        return result(G, { alt: 2, R, S }, `${nm(G, s1)} 側の区間が 2 辺以上あるので、道を ${pstr(G, good)} に取り替えると、空いた ${nm(G, s1)}–${nm(G, Q.nodes[1])} が rod になります`);
      }
      const esb = Q.edges[0];
      const z = applyEdge(G, eab, a, G.term.get(a));
      const set = [s1, a];
      const red = mergeReduce(G, [eab, esb], [], set, `⟨${nm(G, s1)},${nm(G, a)}⟩`, [[b, z]]);
      const P2 = others.concat([{ nodes: Q.nodes.slice(1), edges: Q.edges.slice(1) }]);
      snap('tw-reduce', `${nm(G, s1)} 側の区間が 1 辺なので縮約します：G' = (G − ${nm(G, a)}${nm(G, b)} − ${nm(G, s1)}${nm(G, b)}) / {${nm(G, s1)}, ${nm(G, a)}}。まとめた点 ${red.G2.nodeMap.get(red.node).name} を端点（ポテンシャル ${red.dot}）にし、${nm(G, b)} も端点（ポテンシャル ${z}）にします。道は ${nm(G, b)} から先の部分だけを残し、補題を再帰的に適用します。`, { hlV: [a, b, s1], tag: 'reduce' });
      const rr = threeWay(red.G2, P2, `G'（深さ ${d + 1}）`);
      return lift1(G, red, set, a, s1, b, eab, esb, rr, d);
    }
    // ---- Case 3 ----
    snap('tw-case', `場合 3：${nm(G, b)} は道 ${pstr(G, Pp)} 上の非端点で、${nm(G, a)}–${nm(G, b)} からどちらの側へ進む A-path も非回帰的です。`, { hlV: Pp.nodes.concat([a]), hlE: [eab].concat(Pp.edges), tag: 'case3' });
    const s1 = Pp.nodes[0], s2 = Pp.nodes[Pp.nodes.length - 1];
    if (i > 1) {
      const S = rodOn(G, s1, Pp.nodes[1]);
      return result(G, { alt: 2, R: others.concat([side2]), S }, `${nm(G, s1)} 側の区間が 2 辺以上あるので、道を ${pstr(G, side2)} に取り替えると、空いた ${nm(G, s1)}–${nm(G, Pp.nodes[1])} が rod になります`);
    }
    if (Pp.nodes.length - 1 - i > 1) {
      const S = rodOn(G, s2, Pp.nodes[Pp.nodes.length - 2]);
      return result(G, { alt: 2, R: others.concat([side1]), S }, `${nm(G, s2)} 側の区間が 2 辺以上あるので、道を ${pstr(G, side1)} に取り替えると、空いた ${nm(G, s2)}–${nm(G, Pp.nodes[Pp.nodes.length - 2])} が rod になります`);
    }
    const set = [s1, s2, a];
    const red = mergeReduce(G, [], [b], set, `⟨${nm(G, s1)},${nm(G, s2)},${nm(G, a)}⟩`);
    snap('tw-reduce', `道 ${pstr(G, Pp)} と辺 ${nm(G, a)}–${nm(G, b)} は中心 ${nm(G, b)} の爪（claw）をなし、3 本の A-path がすべて非回帰的です。縮約します：G' = (G − ${nm(G, b)}) / {${nm(G, s1)}, ${nm(G, s2)}, ${nm(G, a)}}。3 つの先端を端点 ${red.G2.nodeMap.get(red.node).name}（ポテンシャル ${red.dot}）にまとめ、この道を除いて補題を再帰的に適用します。`, { hlV: [a, b, s1, s2], tag: 'reduce' });
    const rr = threeWay(red.G2, others, `G'（深さ ${d + 1}）`);
    return lift3(G, red, set, b, { [a]: eab, [s1]: Pp.edges[0], [s2]: Pp.edges[1] }, rr, d);
  }

  // usage of merged node N in a G2-solution
  function usageOf(G2, r, N) {
    const R = (r.R || []).filter(p => !(r.alt === 2 && r.S.type === 'cycle' && p.nodes.every(v => r.S.nodes.includes(v))));
    const pN = R.find(p => p.nodes[0] === N || p.nodes[p.nodes.length - 1] === N) || null;
    let inS = null;
    if (r.alt === 2) {
      if (r.S.type === 'rod' && r.S.t === N) inS = 'rod';
      if (r.S.type === 'cycle' && r.S.nodes.includes(N)) inS = 'cycle';
    }
    return { pN, inS };
  }
  const liftAlt3 = (G, r, zeros, twos) => {
    const c = new Map();
    for (const [v, x] of r.c) if (G.nodeMap.has(v) && x) c.set(v, x);
    for (const v of zeros) c.delete(v);
    for (const v of twos) c.set(v, 2);
    return { alt: 3, c };
  };

  // ---- lifting for Case 2 (b terminal, path s1-b, G' = (G-b)/{s1,a}) ----
  function lift2(G, red, set, b, edgeTo, r, d) {
    const N = red.node, G2 = red.G2;
    const tipEdge = t => edgeTo[t];
    if (r.alt === 3) {
      const out = liftAlt3(G, r, set, [b]);
      return result(G, out, `G' での 2-被覆を戻し、${nm(G, b)} に 2、${set.map(v => nm(G, v)).join(', ')} に 0 を置きます`);
    }
    const { pN, inS } = usageOf(G2, r, N);
    const base = r.R.filter(p => p !== pN && !(inS === 'cycle' && p.nodes.every(v => r.S.nodes.includes(v))));
    let R = base.map(p => mapEnds(G, p, N, set));
    let used = null, S = null, extra = [];
    if (pN) { R.push(mapEnds(G, pN, N, set)); used = sideIn(G, pN.nodes[0] === N ? pN.edges[0] : pN.edges[pN.edges.length - 1], set); }
    if (r.alt === 2 && !inS) S = r.S;
    if (inS === 'rod') { used = sideIn(G, r.S.edges[0], set); S = rodOn(G, used, r.S.u); }
    if (inS === 'cycle') {
      const C = cycleAt(r.S, N), k = C.nodes.length;
      const [x0, x1] = cycSides(G, C, set);
      if (x0 === x1) {
        used = x0; S = { type: 'cycle', nodes: [x0].concat(C.nodes.slice(1)), edges: C.edges.slice() };
        R.push(...cyclePairs(S, 0));
      } else {
        S = { type: 'cycle', nodes: [x0].concat(C.nodes.slice(1), [x1, b]), edges: C.edges.slice(0, k - 1).concat([C.edges[k - 1], tipEdge(x1), tipEdge(x0)]) };
        R.push(...cyclePairs(S, S.nodes.length - 1));
        const out = { alt: 2, R, S };
        return result(G, out, `引き戻し（場合 2）：G' の奇閉路は ${red.G2.nodeMap.get(N).name} の両側で別の点（${nm(G, x0)} と ${nm(G, x1)}）につながっていました。G では端点 ${nm(G, b)} を挟んで閉じ、長さ ${S.nodes.length} の奇閉路になります`);
      }
    }
    const Y = set.find(t => t !== used) ;
    R.push({ nodes: [Y, b], edges: [tipEdge(Y)] });
    const out = r.alt === 1 ? { alt: 1, R } : { alt: 2, R, S };
    return result(G, out, `引き戻し（場合 2）：G' の解で ${red.G2.nodeMap.get(N).name} を ${used === null ? '使っていない' : `${nm(G, used)} として使っている`} ので、残った ${nm(G, Y)} と ${nm(G, b)} を結ぶ辺を道として加えます`);
  }

  // ---- lifting for Case 3 (claw at b, G' = (G-b)/{s1,s2,a}) ----
  function lift3(G, red, set, b, edgeTo, r, d) {
    const N = red.node, G2 = red.G2;
    if (r.alt === 3) {
      const out = liftAlt3(G, r, set, [b]);
      return result(G, out, `G' での 2-被覆を戻し、爪の中心 ${nm(G, b)} に 2、先端 ${set.map(v => nm(G, v)).join(', ')} に 0 を置きます`);
    }
    const { pN, inS } = usageOf(G2, r, N);
    const base = r.R.filter(p => p !== pN && !(inS === 'cycle' && p.nodes.every(v => r.S.nodes.includes(v))));
    let R = base.map(p => mapEnds(G, p, N, set));
    let used = null, S = null;
    if (pN) { R.push(mapEnds(G, pN, N, set)); used = sideIn(G, pN.nodes[0] === N ? pN.edges[0] : pN.edges[pN.edges.length - 1], set); }
    if (r.alt === 2 && !inS) S = r.S;
    if (inS === 'rod') { used = sideIn(G, r.S.edges[0], set); S = rodOn(G, used, r.S.u); }
    if (inS === 'cycle') {
      const C = cycleAt(r.S, N), k = C.nodes.length;
      const [x0, x1] = cycSides(G, C, set);
      if (x0 === x1) { used = x0; S = { type: 'cycle', nodes: [x0].concat(C.nodes.slice(1)), edges: C.edges.slice() }; R.push(...cyclePairs(S, 0)); }
      else {
        const Z = set.find(t => t !== x0 && t !== x1);
        const nodes = [x0].concat(C.nodes.slice(1), [x1]);
        R.push(...pairPath(nodes, C.edges.slice()));
        S = rodOn(G, Z, b);
        return result(G, { alt: 2, R, S }, `引き戻し（場合 3）：G' の奇閉路は ${red.G2.nodeMap.get(N).name} の両側で別の先端（${nm(G, x0)} と ${nm(G, x1)}）につながっていました。G ではこれが偶数個の端点の列になるので全部を組にでき、残った先端 ${nm(G, Z)} と中心 ${nm(G, b)} が rod になります`);
      }
    }
    const rest = set.filter(t => t !== used).slice(0, 2);
    R.push({ nodes: [rest[0], b, rest[1]], edges: [edgeTo[rest[0]], edgeTo[rest[1]]] });
    const out = r.alt === 1 ? { alt: 1, R } : { alt: 2, R, S };
    return result(G, out, `引き戻し（場合 3）：G' の解で ${red.G2.nodeMap.get(N).name} を ${used === null ? '使っていない' : `先端 ${nm(G, used)} として使っている`} ので、残りの 2 つの先端を中心 ${nm(G, b)} 経由で結ぶ道 ${nm(G, rest[0])}–${nm(G, b)}–${nm(G, rest[1])} を加えます`);
  }

  // ---- lifting for Case 1 (G' = (G - ab - s1b)/{s1,a}, b becomes terminal) ----
  function lift1(G, red, set, a, s1, b, eab, esb, r, d) {
    const N = red.node, G2 = red.G2, Nn = G2.nodeMap.get(N).name;
    const ext = Y => Y === a ? eab : esb;
    const oth = X => X === a ? s1 : a;
    if (r.alt === 3) {
      const out = liftAlt3(G, r, set, []);
      return result(G, out, `G' での 2-被覆をそのまま戻し、${nm(G, a)}, ${nm(G, s1)} には 0 を置きます`);
    }
    const S2_ = r.alt === 2 ? r.S : null;
    const R2 = r.R, R2out = R2.filter(p => !(S2_ && S2_.type === 'cycle' && p.nodes.every(v => S2_.nodes.includes(v))));
    const pN = R2out.find(p => p.nodes[0] === N || p.nodes[p.nodes.length - 1] === N) || null;
    const pB = R2out.find(p => p.nodes[0] === b || p.nodes[p.nodes.length - 1] === b) || null;
    const S2 = r.alt === 2 ? r.S : null;
    const inCycle = v => S2 && S2.type === 'cycle' && S2.nodes.includes(v);
    const rodAt = v => S2 && S2.type === 'rod' && S2.t === v;
    const insideS = p => S2 && S2.type === 'cycle' && p.nodes.every(v => S2.nodes.includes(v));
    const endEdgeAt = (p, v) => p.nodes[0] === v ? p.edges[0] : p.edges[p.edges.length - 1];
    const toG = p => mapEnds(G, p, N, set);
    const extendB = (p, Y) => { // p ends at b in G' (b non-terminal in G): extend by b–Y
      let q = toG(p); if (q.nodes[0] === b) q = rev(q);
      return { nodes: q.nodes.concat([Y]), edges: q.edges.concat([ext(Y)]) };
    };
    let R = R2.filter(p => p !== pN && p !== pB && !insideS(p)).map(toG);
    let S = null, msg;
    let X = null; // side of a/s1 used by N's role
    if (pN && pN === pB) {
      X = sideIn(G, endEdgeAt(pN, N), set);
      R.push(extendB(pN, oth(X)));
      msg = `G' の道 ${Nn}…${nm(G, b)} は G では ${nm(G, X)} から ${nm(G, b)} までの道になるので、辺 ${nm(G, b)}–${nm(G, oth(X))} で延ばします（${nm(G, b)} への到着ポテンシャルが ${nm(G, a)}–${nm(G, b)}–${nm(G, s1)} のものと違うので非回帰）`;
      if (S2) { S = S2; R.push(...R2.filter(insideS).map(toG)); }
      return result(G, r.alt === 1 ? { alt: 1, R } : { alt: 2, R, S }, '引き戻し（場合 1）：' + msg);
    }
    if (pN) { X = sideIn(G, endEdgeAt(pN, N), set); R.push(toG(pN)); }
    if (!S2 || (!inCycle(N) && !inCycle(b) && !rodAt(N) && !rodAt(b))) {
      if (S2) { S = S2; R.push(...R2.filter(insideS).map(toG)); }
      if (pB) { const Y = X !== null ? oth(X) : a; R.push(extendB(pB, Y)); msg = `${nm(G, b)} で終わる道を辺 ${nm(G, b)}–${nm(G, Y)} で延ばします`; }
      else msg = pN ? `${Nn} を使う道を ${nm(G, X)} で終わる道に戻します` : `${Nn} と ${nm(G, b)} は使われていないので、解はそのまま G でも成り立ちます`;
      return result(G, r.alt === 1 ? { alt: 1, R } : { alt: 2, R, S }, '引き戻し（場合 1）：' + msg);
    }
    if (rodAt(N)) {
      X = sideIn(G, S2.edges[0], set);
      S = rodOn(G, X, S2.u);
      if (pB) R.push(extendB(pB, oth(X)));
      return result(G, { alt: 2, R, S }, `引き戻し（場合 1）：G' の rod ${Nn}–${nm(G2, S2.u)} は G の rod ${nm(G, X)}–${nm(G, S2.u)} になります` + (pB ? `。${nm(G, b)} で終わる道は ${nm(G, oth(X))} まで延ばします` : ''));
    }
    if (rodAt(b)) {
      const Y = X !== null ? oth(X) : a;
      S = rodOn(G, Y, b);
      return result(G, { alt: 2, R, S }, `引き戻し（場合 1）：G' の rod の端点 ${nm(G, b)} は G では非端点なので、代わりに端点 ${nm(G, Y)} と ${nm(G, b)} を rod にします`);
    }
    // S2 is an odd cycle through N and/or b
    if (inCycle(N) && !inCycle(b)) {
      const C = cycleAt(S2, N), k = C.nodes.length;
      const [x0, x1] = cycSides(G, C, set);
      if (x0 === x1) {
        S = { type: 'cycle', nodes: [x0].concat(C.nodes.slice(1)), edges: C.edges.slice() };
        R.push(...cyclePairs(S, 0));
        if (pB) R.push(extendB(pB, oth(x0)));
        return result(G, { alt: 2, R, S }, `引き戻し（場合 1）：G' の奇閉路は ${Nn} の両側とも ${nm(G, x0)} から出ているので、G でも ${nm(G, x0)} を通る奇閉路です` + (pB ? `。${nm(G, b)} で終わる道は ${nm(G, oth(x0))} まで延ばします` : ''));
      }
      const nodes = [x0].concat(C.nodes.slice(1), [x1]);
      R.push(...pairPath(nodes, C.edges.slice()));
      if (!pB) return result(G, { alt: 1, R }, `引き戻し（場合 1）：G' の奇閉路は ${Nn} の両側で別の点（${nm(G, x0)} と ${nm(G, x1)}）につながっていました。G ではこれが ${nodes.length} 個（偶数）の端点の列になり、全部を組にできるので 1 本増えます`);
      let q = toG(pB); if (q.nodes[q.nodes.length - 1] !== b) q = rev(q);
      S = rodOn(G, q.nodes[0], q.nodes[1]);
      return result(G, { alt: 2, R, S }, `引き戻し（場合 1）：G' の奇閉路は G では偶数個の端点の列 ${nodes.map(v => nm(G, v)).join('–')} になるので全部を組にします。代わりに ${nm(G, b)} で終わっていた道を外すと、その端 ${nm(G, q.nodes[0])} と隣の ${nm(G, q.nodes[1])} が rod になります`);
    }
    if (inCycle(b) && !inCycle(N)) {
      const C = cycleAt(S2, b);
      const Y = X !== null ? oth(X) : a;
      S = rodOn(G, Y, b);
      R.push(...pairPath(C.nodes.slice(1), C.edges.slice(1)));
      return result(G, { alt: 2, R, S }, `引き戻し（場合 1）：G' の奇閉路は G では非端点 ${nm(G, b)} を含むので閉路になりません。${nm(G, b)} を除いた偶数個の端点を組にし、端点 ${nm(G, Y)} と ${nm(G, b)} を rod にします`);
    }
    // both N and b on the cycle
    const C = cycleAt(S2, N), k = C.nodes.length, jb = C.nodes.indexOf(b);
    const [x0, x1] = cycSides(G, C, set);
    if (x0 === x1) {
      const Y = oth(x0);
      S = rodOn(G, Y, b);
      // path from b's successor around through x0 to b's predecessor
      const ns = C.nodes.slice(jb + 1).concat([x0], C.nodes.slice(1, jb));
      const es = C.edges.slice(jb + 1).concat(C.edges.slice(0, jb - 1));
      R.push(...pairPath(ns, es));
      return result(G, { alt: 2, R, S }, `引き戻し（場合 1）：G' の奇閉路は ${Nn} と ${nm(G, b)} を通ります。G では ${nm(G, b)} が非端点なので、${nm(G, b)} を除いた偶数個の端点を組にし、空いている端点 ${nm(G, Y)} と ${nm(G, b)} を rod にします`);
    }
    const path1 = [x0].concat(C.nodes.slice(1, jb)), e1 = C.edges.slice(0, jb - 1);
    const path2 = C.nodes.slice(jb + 1).concat([x1]), e2 = C.edges.slice(jb + 1);
    let T;
    if (path1.length % 2 === 1) { T = x0; R.push(...pairPath(path1.slice(1), e1.slice(1)), ...pairPath(path2, e2)); }
    else { T = x1; R.push(...pairPath(path1, e1), ...pairPath(path2.slice(0, -1), e2.slice(0, -1))); }
    S = rodOn(G, T, b);
    return result(G, { alt: 2, R, S }, `引き戻し（場合 1）：G' の奇閉路は ${Nn} と ${nm(G, b)} を通り、${Nn} の両側は別の点につながっていました。G では ${nm(G, b)} を除くと端点の列が 2 本に分かれ、奇数個の側の端 ${nm(G, T)} を ${nm(G, b)} と組ませて rod にし、残りを組にします`);
  }

  // ---------- algorithm "A" (Section 7) ----------
  const nTerm = term0.size;
  snap('start', `入力：頂点 ${n}、辺 ${edgeList.length}、端点 ${nTerm}（${[...new Set(term0.values())].length} クラス）。S-path（異なるクラスの端点を結ぶ道）は、各端点のポテンシャルをクラス名、各辺のラベルを恒等置換とした p-graph で「非回帰的な A-path」にちょうど一致します。空のパッキングから始め、アルゴリズム A を繰り返して 1 本ずつ増やします。`, { G: G0, P: [], tag: 'start' });
  let guard = 0;
  for (;;) {
    runNo++;
    dragons = []; mCount = 0;
    let Gc = G0, Pc = topP;
    snap('run', `アルゴリズム A の ${runNo} 回目：現在のパッキングは ${topP.length} 本。縮約の列を空（m = 0, G₁ = G）から始めます。`, { G: Gc, P: Pc, tag: 'run' });
    let finished = false;
    for (;;) {
      if (++guard > 5000) throw new Error('too many steps');
      const title = mCount ? `G${mCount + 1}（${mCount} 回縮約）` : 'G₁ = G';
      const r = threeWay(Gc, Pc, title);
      if (r.alt === 3) {
        snap('done', `補題が（3）を返しました：${title} の 2-被覆 c の総和が 2|P| = ${2 * Pc.length} に等しいので、Lemma 12 により縮約の列の各段のパッキングは最大です。元のグラフの最大 S-path パッキングは ${topP.length} 本です。`, { G: Gc, P: Pc, c: r.c, tag: 'done' });
        finished = true; break;
      }
      if (r.alt === 1) {
        snap('grow', `補題が（1）を返しました：${title} で 1 本多いパッキング（${r.R.length} 本）が得られました。縮約した dragon を展開して、元のグラフのパッキングに戻します。`, { G: Gc, P: r.R, tag: 'grow' });
        const ex = expandAll(dragons, Gc, r.R);
        const er = packingErr(G0, ex.P); if (er || ex.P.length !== topP.length + 1) throw new Error('augment invalid ' + er);
        if (dragons.length) snap('expand', `展開（Claim 9, 10）：dragon で終わる道は、その dragon の中で「端点から到達できる半 A-path」につなげて延ばします。残りの部分は dragon 内の最大パッキング（端点数 2k+1 なら k 本）で埋めます。` +
          ex.perDragon.map(o => `${o.D.name}：${o.end ? `道を ${o.end.join('–')} につなぎ、` : ''}内部に ${o.inner.length} 本`).join('、') + '。', { G: G0, P: ex.P, hlV: [].concat(...dragons.map(D => D.mem)), tag: 'expand' });
        topP = ex.P;
        dragons = []; mCount = 0;
        snap('augment', `元のグラフのパッキングが ${topP.length} 本になりました。`, { G: G0, P: topP, tag: 'augment' });
        break;
      }
      // alt 2: contract S; its pre-image becomes a new dragon of the family
      mCount++;
      const name = 'D' + mCount;
      const Snodes = structNodes(r.S);
      const merged = dragons.filter(D => Snodes.includes(D.id));
      const mem = [].concat(...Snodes.map(v => Gc.nodeMap.get(v).mem)).sort((x, y) => x - y);
      const D = { id: NODE_SEQ++, mem, dot: freshPot(), name, type: r.S.type };
      D.pot = reachMap(mem);
      dragons = dragons.filter(X => !Snodes.includes(X.id)).concat([D]);
      const Pnext = r.R.filter(p => !p.nodes.some(v => Snodes.includes(v)));
      const G2 = buildContracted(dragons);
      const uniq = mem.filter(v => D.pot.get(v) !== 'multi'), multi = mem.filter(v => D.pot.get(v) === 'multi');
      snap('contract', `補題が（2）を返しました：${r.S.type === 'rod' ? 'rod' : '奇閉路'} {${Snodes.map(v => nm(Gc, v)).join(', ')}} の元のグラフでの原像 {${mem.join(', ')}} は dragon なので、1 点 ${name}（新しいポテンシャル ${D.dot}）に縮約します（Definition 8）。` +
        (merged.length ? `これは既存の ${merged.map(X => X.name).join(', ')} を含みます。` : '') +
        `G[{${mem.join(', ')}}] の中で一意に到達可能な点は ${uniq.map(v => `${v}（${D.pot.get(v)}）`).join(', ')}` + (multi.length ? `、複数のポテンシャルで到達可能な点は ${multi.join(', ')} です。後者から外へ出る辺のラベルは JJ` : '') +
        `。前者から出る辺のラベルは「${D.dot} ↦ その点の到達ポテンシャル」です。`, { G: G2, P: Pnext, hlV: [D.id], tag: 'contract' });
      Gc = G2; Pc = Pnext;
    }
    if (finished) break;
  }
  return { trace, packing: topP, G0 };
}

if (typeof module !== 'undefined') module.exports = { runPap, labStr, packingErr, coverErr, mkGraph };
