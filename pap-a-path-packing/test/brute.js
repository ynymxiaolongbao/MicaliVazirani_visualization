function brute(n, edges, cls) {
  const adj = Array.from({ length: n }, () => []);
  for (const [u, v] of edges) { adj[u].push(v); adj[v].push(u); }
  const T = [...cls.keys()].sort((a, b) => a - b);
  const used = new Array(n).fill(false);
  let best = 0;
  function rec(idx, cnt) {
    if (cnt + Math.floor((T.length - idx + 0) / 2) <= best && false) return;
    while (idx < T.length && used[T[idx]]) idx++;
    if (idx >= T.length) { best = Math.max(best, cnt); return; }
    const remaining = T.slice(idx).filter(t => !used[t]).length;
    if (cnt + Math.floor(remaining / 2) <= best) return;
    const t = T[idx];
    used[t] = true;
    // paths from t
    const dfs = (v) => {
      for (const w of adj[v]) {
        if (used[w]) continue;
        if (cls.has(w)) { if (cls.get(w) !== cls.get(t)) { used[w] = true; rec(idx + 1, cnt + 1); used[w] = false; } continue; }
        used[w] = true; dfs(w); used[w] = false;
      }
    };
    dfs(t);
    rec(idx + 1, cnt);
    used[t] = false;
  }
  rec(0, 0);
  return best;
}

module.exports={brute};
