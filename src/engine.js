// Micali–Vazirani: faithful JS port of 20260404.cpp with step tracing.
// Every branch mirrors the C++ code; rec() records a snapshot for the viewer.
function runMV(n, edges, initMatching) {
  const INF = 1e15;
  const g = Array.from({ length: n }, () => []);
  for (const [a, b] of edges) { if (a === b) continue; g[a].push(b); g[b].push(a); }
  const mate = new Array(n).fill(-1);
  for (const [a, b] of (initMatching || [])) { mate[a] = b; mate[b] = a; }

  const trace = [];
  let phaseNo = 0, augCount = 0;
  let even, odd, ltv, erased, predecessors, successors, remPred, bridges, usedPred;
  let blossomId, base, peakL, peakR, baseStarMem, fLeft, fRight, mark, visited, pathSearchId, blossomNum, i;
  let predLog, bridgeLog, bridgeCur, ddfs, petalLog, levelPhaseMax;

  const isFree = v => mate[v] === -1;
  const level = v => Math.min(even[v], odd[v]);
  const isOuter = v => even[v] < odd[v];
  const isInner = v => !isOuter(v);
  function isProp(u, v) {
    if (mate[u] === v) {
      if (isOuter(u) && even[u] === odd[v] + 1) return true;
      if (isOuter(v) && even[v] === odd[u] + 1) return true;
    } else {
      if (isInner(u) && odd[u] === even[v] + 1) return true;
      if (isInner(v) && odd[v] === even[u] + 1) return true;
    }
    return false;
  }
  const isBridge = (u, v) => !isProp(u, v);
  const tenacity = (u, v) => mate[u] === v ? odd[u] + odd[v] + 1 : even[u] + even[v] + 1;

  let newBridges = null; // collects bridges registered during the current step
  function pushBridge(t, u, v) {
    if (!bridges[t]) bridges[t] = [];
    const e = { t, u, v, idx: bridges[t].length, phase: phaseNo };
    bridges[t].push([u, v]);
    bridgeLog.push(e);
    if (newBridges) newBridges.push(e);
  }
  function setLevel(v, l) {
    if (l % 2 === 0) even[v] = l; else odd[v] = l;
    (ltv[l] || (ltv[l] = [])).push(v);
    for (const u of g[v]) {
      const t = tenacity(u, v);
      if (t < INF && isBridge(u, v)) pushBridge(t, u, v);
    }
  }
  function setMinlevel(v, l) {
    if (level(v) <= l) return false;
    setLevel(v, l);
    return true;
  }
  const setMaxlevel = (v, l) => setLevel(v, l);
  const inBlossom = v => blossomId[v] !== -1;
  function baseStar(B) {
    let root = B;
    while (blossomId[baseStarMem[root]] !== -1) root = blossomId[baseStarMem[root]];
    const bud = baseStarMem[root];
    while (B !== root) { const nx = blossomId[baseStarMem[B]]; baseStarMem[B] = bud; B = nx; }
    return bud;
  }
  const bstar = u => inBlossom(u) ? baseStar(blossomId[u]) : u;

  function rec(type, text, opt) {
    opt = opt || {};
    trace.push({
      type, text, detail: opt.detail || 0, phase: phaseNo, i,
      mate: mate.slice(), even: even.slice(), odd: odd.slice(), erased: erased.slice(),
      bid: blossomId.slice(), base: base.slice(), peakL: peakL.slice(), peakR: peakR.slice(),
      mark: mark.slice(), predLog, predCount: predLog.length, bridgeLog, bridgeCount: bridgeLog.length,
      bridgeCur: bridgeCur ? { ...bridgeCur } : null,
      ddfs: ddfs ? { ...ddfs, supports: ddfs.supports.slice(), tree: ddfs.tree.slice() } : null,
      hlV: opt.hlV || [], hlE: opt.hlE || [], path: opt.path || null, newV: opt.newV || [],
      newBridges: opt.newBridges || [], petals: petalLog.slice(), augCount, matchSize: mate.filter((x, k) => x > k).length,
      tag: opt.tag || null,
    });
  }

  function topologicalErase(P) {
    const q = [], gone = [];
    for (const v of P) if (!erased[v]) { erased[v] = 1; q.push(v); gone.push(v); }
    while (q.length) {
      const v = q.shift();
      for (const u of successors[v]) {
        if (--remPred[u] === 0 && !erased[u]) { erased[u] = 1; q.push(u); gone.push(u); }
      }
    }
    return gone;
  }

  function findGeneralizedPath(high, low, B, sameColor) {
    if (high === low) return [high];
    const stamp = ++pathSearchId;
    let cv = high;
    while (cv !== low && blossomId[cv] !== B) {
      if (blossomId[cv] < 0) throw new Error('FINDPATH: color vertex outside petal');
      cv = base[blossomId[cv]];
    }
    const wanted = mark[cv];
    const stack = [[high, 0]];
    visited[high] = stamp;
    let found = false;
    while (stack.length) {
      const top = stack[stack.length - 1];
      const v = top[0];
      let u;
      if (blossomId[v] === B) {
        if (top[1] === predecessors[v].length) { stack.pop(); continue; }
        u = predecessors[v][top[1]++];
      } else {
        if (top[1]++) { stack.pop(); continue; }
        u = base[blossomId[v]];
      }
      if (erased[u]) continue;
      if (u === low) { found = true; break; }
      if (visited[u] === stamp || level(u) <= level(low) ||
        (sameColor && blossomId[u] === B && mark[u] !== wanted)) continue;
      visited[u] = stamp;
      stack.push([u, 0]);
    }
    if (!found) throw new Error('FINDPATH: no path in petal');
    const gp = stack.map(x => x[0]);
    gp.push(low);
    return gp;
  }

  function findPath(high, low, B, side) {
    const work = [{ kind: 'FIND', high, low, petal: B, reverse: false, same: true }];
    const path = [];
    while (work.length) {
      const t = work.pop();
      if (t.kind === 'EMIT') { if (!path.length || path[path.length - 1] !== t.high) path.push(t.high); continue; }
      if (t.kind === 'OPEN') {
        const petal = blossomId[t.high];
        if (isOuter(t.high)) {
          work.push({ kind: 'FIND', high: t.high, low: t.low, petal, reverse: t.reverse, same: false, why: `${t.high} は petal #${petal} の outer 頂点なので、petal 内を ${t.low} までまっすぐ下ります` });
        } else {
          const same = mark[t.high] === 'left' ? peakL[petal] : peakR[petal];
          const other = mark[t.high] === 'left' ? peakR[petal] : peakL[petal];
          const a = { kind: 'FIND', high: same, low: t.high, petal, reverse: !t.reverse, same: true, why: `${t.high} は petal #${petal} の inner 頂点なので、まず同じ色の peak ${same} から ${t.high} への経路を求め、逆向きにたどって peak まで登ります` };
          const b = { kind: 'FIND', high: other, low: t.low, petal, reverse: t.reverse, same: true, why: `peak を越えて反対側の peak ${other} から ${t.low} へ下ります` };
          if (!t.reverse) { work.push(b); work.push(a); } else { work.push(a); work.push(b); }
        }
        continue;
      }
      const gp = findGeneralizedPath(t.high, t.low, t.petal, t.same);
      if (gp.length > 1) {
        const opened = gp.slice(0, -1).filter(v => blossomId[v] !== t.petal);
        rec('findpath',
          (t.petal === -1 ? `${side}側: 縮約された視点で ${t.high} → ${t.low} の経路を DAG 上で探索` :
            `${side}側: ${t.why || ''}（petal #${t.petal} の内部 ${t.high} → ${t.low}）`) +
          `。一般化経路 [${gp.join(' → ')}]` +
          (opened.length ? `。頂点 ${opened.join(', ')} は別の petal に属するので、その petal 内部をさらに展開します。` : '。'),
          { detail: 1, hlV: gp, hlE: pairs(gp), tag: t.petal });
      }
      if (gp.length === 1) { work.push({ kind: 'EMIT', high: t.high }); continue; }
      const pushSeg = j => {
        const v = gp[j], u = gp[j + 1];
        if (blossomId[v] !== t.petal) work.push({ kind: 'OPEN', high: v, low: u, reverse: t.reverse });
        else {
          work.push({ kind: 'EMIT', high: t.reverse ? v : u });
          work.push({ kind: 'EMIT', high: t.reverse ? u : v });
        }
      };
      if (!t.reverse) for (let j = gp.length - 1; j > 0; --j) pushSeg(j - 1);
      else for (let j = 0; j + 1 < gp.length; ++j) pushSeg(j);
    }
    return path;
  }
  function pairs(a) { const r = []; for (let k = 0; k + 1 < a.length; k++) r.push([a[k], a[k + 1]]); return r; }

  function takeUnusedPred(v) {
    while (usedPred[v] < predecessors[v].length && erased[predecessors[v][usedPred[v]]]) usedPred[v]++;
    if (predecessors[v].length === usedPred[v]) return -1;
    return predecessors[v][usedPred[v]++];
  }

  function blossAug(w1, w2) {
    let vl = bstar(w1), vr = bstar(w2);
    if (vl === vr) {
      rec('bridge-skip', `bridge (${w1}, ${w2}) の両端は同じ bud ${vl} に縮約済み（同じ petal の内部の辺）なので、何もしません。`, { hlE: [[w1, w2]], hlV: [vl] });
      return false;
    }
    if (erased[vl] || erased[vr]) {
      rec('bridge-skip', `bridge (${w1}, ${w2}) の bud ${erased[vl] ? vl : vr} はこのフェーズの増加で削除済みなので、飛ばします。`, { hlE: [[w1, w2]] });
      return false;
    }
    fLeft[vl] = -1; fRight[vr] = -1;
    mark[vl] = 'left'; mark[vr] = 'right';
    const supports = [vl, vr];
    let state = 0, DCV = -1, barrier = vr;
    ddfs = { w1, w2, vl, vr, DCV, barrier, state, supports, tree: [] };
    const sync = () => Object.assign(ddfs, { vl, vr, DCV, barrier, state });
    rec('bridge',
      `tenacity ${2 * i + 1} の bridge (${w1}, ${w2}) を処理します。` +
      (vl !== w1 || vr !== w2 ? `端点を含む petal を bud（base*）までたどると、左の出発点 ${vl}、右の出発点 ${vr}。` : '') +
      `ここから DDFS（二重深さ優先探索）を開始：左（青）は ${vl} から、右（橙）は ${vr} から、predecessor をたどってレベルを下ります。`,
      { hlE: [[w1, w2]], hlV: [vl, vr], tag: 'ddfs' });

    const growLeft = (nxt, u) => {
      if (mark[nxt] === 'undefined') supports.push(nxt);
      mark[nxt] = 'left'; ddfs.tree.push({ side: 'L', from: vl, via: u, to: nxt });
      fLeft[nxt] = vl; vl = nxt;
    };
    const backLeft = () => { if (fLeft[vl] === -1) return false; vl = fLeft[vl]; return true; };
    const growRight = (nxt, u) => {
      mark[nxt] = 'right'; supports.push(nxt); ddfs.tree.push({ side: 'R', from: vr, via: u, to: nxt });
      fRight[nxt] = vr; vr = nxt;
    };
    const backRight = () => { if (vr === barrier) return false; vr = fRight[vr]; return true; };
    const via = (u, nxt) => u === nxt ? `${u}` : `${u}（petal に縮約済み → bud ${nxt}）`;
    const D = (text, extra) => { sync(); rec('ddfs', text, Object.assign({ detail: 1 }, extra || {})); };

    let result;
    let guard = 0;
    for (;;) {
      if (++guard > 1e6) throw new Error('DDFS: too many steps');
      if (state === 0) {
        if (isFree(vl) && isFree(vr)) { result = 'path'; break; }
        else if (level(vl) >= level(vr)) {
          const from = vl;
          const u = takeUnusedPred(vl);
          if (u === -1) {
            if (!backLeft()) throw new Error('DDFS: exhausted left root');
            D(`左: ${from} には未使用の predecessor が残っていないので、${vl} へ後戻りします。`, { hlV: [from, vl] });
          } else {
            const nxt = bstar(u);
            if (mark[nxt] === 'undefined') {
              growLeft(nxt, u);
              D(`左の方がレベルが高い（または等しい）ので左を進めます：${from} → ${via(u, nxt)}（レベル ${level(nxt)}）。`, { hlV: [nxt], hlE: [[from, u]] });
            } else if (nxt === vr) {
              growLeft(nxt, u);
              DCV = nxt;
              if (backRight()) {
                state = 1;
                D(`左が右の現在地 ${DCV} に追いつき、衝突しました。${DCV} を DCV（最深共通頂点の候補）とし、右が ${DCV} を通らずにさらに下へ回り込めるか探します（state 1）。右は ${vr} へ後戻り。`, { hlV: [DCV], hlE: [[from, u]], tag: 'dcv' });
              } else {
                mark[DCV] = 'right';
                if (!backLeft()) {
                  D(`左が右の根 ${DCV} に到達しましたが、どちらも回り込めません。`, { hlV: [DCV] });
                  result = 'blossom'; break;
                }
                state = 2;
                D(`左が右の根（barrier）${DCV} に到達。右はこれ以上戻れないので ${DCV} を右に割り当て、左が回り込めるか探します（state 2）。`, { hlV: [DCV], tag: 'dcv' });
              }
            } else {
              D(`左: predecessor ${via(u, nxt)} はすでにこの DDFS で訪問済みなので、この辺は使いません。`, { hlE: [[from, u]] });
            }
          }
        } else {
          const from = vr;
          const u = takeUnusedPred(vr);
          if (u === -1) {
            if (!backRight()) throw new Error('DDFS: exhausted right barrier');
            D(`右: ${from} には未使用の predecessor が残っていないので、${vr} へ後戻りします。`, { hlV: [from, vr] });
          } else {
            const nxt = bstar(u);
            if (mark[nxt] === 'undefined') {
              growRight(nxt, u);
              D(`右の方がレベルが高いので右を進めます：${from} → ${via(u, nxt)}（レベル ${level(nxt)}）。`, { hlV: [nxt], hlE: [[from, u]] });
            } else if (nxt === vl) {
              DCV = nxt; state = 1;
              D(`右が左の現在地 ${DCV} にぶつかりました。${DCV} を DCV とし、左に割り当てたまま、右が別のルートで下へ回り込めるか探します（state 1）。`, { hlV: [DCV], hlE: [[from, u]], tag: 'dcv' });
            } else {
              D(`右: predecessor ${via(u, nxt)} は訪問済みなので、この辺は使いません。`, { hlE: [[from, u]] });
            }
          }
        }
      } else if (state === 1) {
        const from = vr;
        const u = takeUnusedPred(vr);
        if (u === -1) {
          if (backRight() === false) {
            mark[DCV] = 'right'; vr = DCV;
            if (!backLeft()) { D(`右は DCV ${DCV} より下に回り込めず、左も戻れません。`, { hlV: [DCV] }); result = 'blossom'; break; }
            barrier = DCV; state = 2;
            D(`右は ${DCV} を避けて下へ回り込めませんでした。${DCV} を右に割り当て直し（barrier）、今度は左が回り込めるか探します（state 2）。`, { hlV: [DCV], tag: 'dcv' });
          } else {
            D(`右（回り込み中）: ${from} から先がないので ${vr} へ後戻り。`, { hlV: [from, vr] });
          }
        } else {
          const nxt = bstar(u);
          if (mark[nxt] === 'undefined') {
            growRight(nxt, u);
            if (level(nxt) <= level(DCV)) {
              state = 0;
              D(`右が ${via(u, nxt)} に到達し、DCV ${DCV} のレベル以下まで回り込めました。${DCV} は左のものとし、通常の DDFS に戻ります（state 0）。`, { hlV: [nxt], hlE: [[from, u]] });
            } else {
              D(`右（回り込み中）: ${from} → ${via(u, nxt)}。`, { hlV: [nxt], hlE: [[from, u]] });
            }
          } else {
            D(`右（回り込み中）: ${via(u, nxt)} は訪問済みなので無視します。`, { hlE: [[from, u]] });
          }
        }
      } else {
        const from = vl;
        const u = takeUnusedPred(vl);
        if (u === -1) {
          if (backLeft() === false) {
            mark[DCV] = 'undefined';
            const k = supports.indexOf(DCV);
            for (let x = supports.length - 1; x >= 0; x--) if (supports[x] === DCV) supports.splice(x, 1);
            D(`左も ${DCV} を避けて回り込めませんでした。左右どちらの探索も ${DCV} を通らないと下に行けない → ${DCV} はボトルネック（bud）です。`, { hlV: [DCV], tag: 'bottleneck' });
            result = 'blossom'; break;
          } else {
            D(`左（回り込み中）: ${from} から先がないので ${vl} へ後戻り。`, { hlV: [from, vl] });
          }
        } else {
          const nxt = bstar(u);
          if (mark[nxt] === 'undefined') {
            growLeft(nxt, u);
            if (level(nxt) <= level(DCV)) {
              state = 0;
              D(`左が ${via(u, nxt)} に到達し、DCV ${DCV} のレベル以下まで回り込めました。通常の DDFS に戻ります（state 0）。`, { hlV: [nxt], hlE: [[from, u]] });
            } else {
              D(`左（回り込み中）: ${from} → ${via(u, nxt)}。`, { hlV: [nxt], hlE: [[from, u]] });
            }
          } else {
            D(`左（回り込み中）: ${via(u, nxt)} は訪問済みなので無視します。`, { hlE: [[from, u]] });
          }
        }
      }
    }
    sync();
    if (result === 'path') {
      rec('found', `左右の探索がそれぞれ別の未マッチ頂点 ${vl}（左）と ${vr}（右）に到達しました → 長さ ${2 * i + 1} の増加路が存在します。petal を展開しながら実際の経路を復元します。`, { hlV: [vl, vr], hlE: [[w1, w2]], tag: 'found' });
      const left = findPath(w1, vl, -1, '左'), right = findPath(w2, vr, -1, '右');
      const P = left.slice().reverse().concat(right);
      if (P.length % 2 !== 0) throw new Error('odd path');
      for (let k = 1; k + 1 < P.length; k += 2) if (mate[P[k]] !== P[k + 1]) throw new Error('not alternating');
      const matchedBefore = [];
      for (let k = 1; k + 1 < P.length; k += 2) matchedBefore.push([P[k], P[k + 1]]);
      ddfs = null;
      rec('path', `復元された増加路：${P.join(' – ')}（辺 ${P.length - 1} 本）。両端 ${P[0]}, ${P[P.length - 1]} は未マッチで、マッチ辺と非マッチ辺が交互に並びます。`, { path: P, hlV: P, tag: 'path' });
      for (let k = 0; k < P.length; k++) mate[P[k]] = P[k ^ 1];
      augCount++;
      ddfs = null;
      rec('augment', `経路上のマッチ辺と非マッチ辺を入れ替えました（増加）。マッチングは ${mate.filter((x, k) => x > k).length} 辺になりました。`, { path: P, hlV: P, tag: 'augment' });
      const gone = topologicalErase(P);
      const extra = gone.filter(v => !P.includes(v));
      rec('erase', `topological erase：経路の頂点 ${P.join(', ')} を削除` +
        (extra.length ? `し、さらに predecessor をすべて失った頂点 ${extra.join(', ')} も連鎖的に削除` : '') +
        `しました。削除された頂点は、このフェーズの以降の探索で使われません。これで同じフェーズで見つかる増加路は互いに頂点素になります。`,
        { hlV: gone, path: P, tag: 'erase' });
      return true;
    } else {
      mark[DCV] = 'undefined';
      for (let x = supports.length - 1; x >= 0; x--) if (supports[x] === DCV) supports.splice(x, 1);
      const assigned = [];
      newBridges = [];
      for (const v of supports) {
        blossomId[v] = blossomNum;
        const ml = 2 * i + 1 - level(v);
        if (!(ml > level(v))) throw new Error('bad maxlevel');
        setMaxlevel(v, ml);
        assigned.push([v, ml]);
      }
      const nb = newBridges; newBridges = null;
      base.push(DCV); baseStarMem.push(DCV); peakL.push(w1); peakR.push(w2);
      petalLog.push({ id: blossomNum, bud: DCV, peakL: w1, peakR: w2, members: supports.slice(), tenacity: 2 * i + 1 });
      blossomNum++;
      ddfs = null;
      rec('petal',
        `petal #${blossomNum - 1} を作りました。bud（底）= ${DCV}、peak = bridge (${w1}, ${w2})、メンバー = {${supports.join(', ')}}。` +
        `各メンバー v には、もう一方のパリティのレベル maxlevel(v) = ${2 * i + 1} − minlevel(v) を与えます：` +
        assigned.map(([v, l]) => `${v}→${l}`).join(', ') + '。' +
        (nb.length ? `新しいレベルにより bridge ${uniqPairs(nb).map(e => `(${e.u},${e.v})[t=${e.t}]`).join(', ')} が見つかりました。` : '') +
        `以降の DDFS では、この petal は bud ${DCV} に縮約されたものとして扱われます。`,
        { hlV: supports.concat([DCV]), newBridges: nb, tag: 'petal' });
      return false;
    }
  }
  function uniqPairs(list) {
    const seen = new Set(), r = [];
    for (const e of list) { const k = Math.min(e.u, e.v) + ',' + Math.max(e.u, e.v) + ',' + e.t; if (!seen.has(k)) { seen.add(k); r.push(e); } }
    return r;
  }

  function phase() {
    phaseNo++;
    even = new Array(n).fill(INF); odd = new Array(n).fill(INF); ltv = [];
    erased = new Array(n).fill(0);
    predecessors = Array.from({ length: n }, () => []); successors = Array.from({ length: n }, () => []);
    remPred = new Array(n).fill(0); bridges = []; usedPred = new Array(n).fill(0);
    predLog = []; bridgeLog = []; bridgeCur = null; ddfs = null; petalLog = [];
    blossomNum = 0; blossomId = new Array(n).fill(-1); base = []; peakL = []; peakR = []; baseStarMem = [];
    fLeft = new Array(n).fill(-1); fRight = new Array(n).fill(-1); mark = new Array(n).fill('undefined');
    visited = new Array(n).fill(0); pathSearchId = 0; i = 0;
    const before = mate.filter((x, k) => x > k).length;
    const augBefore = augCount;

    newBridges = [];
    const free = [];
    for (let v = 0; v < n; v++) if (isFree(v)) { setMinlevel(v, 0); free.push(v); }
    let nb = newBridges; newBridges = null;
    rec('phase', `フェーズ ${phaseNo} 開始（現在のマッチング ${before} 辺）。` +
      `1 フェーズでは、交互 BFS でレベルを付けながら長さ 1, 3, 5, … の増加路を短い順に探し、最短の長さが見つかったら、その長さの頂点素な増加路を極大までまとめて増加させます。` +
      (free.length ? `まず未マッチ頂点 {${free.join(', ')}} を evenlevel 0（BFS の根）にします。` : 'ただし未マッチ頂点がありません。') +
      (nb.length ? `未マッチ頂点同士を結ぶ辺 ${uniqPairs(nb).map(e => `(${e.u},${e.v})`).join(', ')} は tenacity 1 の bridge です。` : ''),
      { newV: free, newBridges: nb, tag: 'phase' });

    while (i < n) {
      const lv = ltv[i] || [];
      newBridges = [];
      const newV = [], newE = [];
      for (let k = 0; k < lv.length; k++) {
        const v = lv[k];
        for (const u of g[v]) {
          if ((u === mate[v]) !== (i % 2 === 0)) {
            if (setMinlevel(u, i + 1)) newV.push(u);
            if (level(u) === i + 1) {
              predecessors[u].push(v); successors[v].push(u); remPred[u]++;
              predLog.push([v, u]); newE.push([v, u]);
            }
          }
        }
      }
      nb = newBridges; newBridges = null;
      const bucket = bridges[2 * i + 1] || [];
      if (lv.length || bucket.length) {
        const parity = i % 2 === 0;
        rec('level',
          `レベル ${i}（${parity ? '偶数' : '奇数'}）の探索：` +
          (lv.length ? `頂点 {${lv.join(', ')}} から${parity ? 'マッチしていない辺' : 'マッチ辺'}をたどり、` +
            (newV.length ? `新たに頂点 {${newV.join(', ')}} に ${parity ? 'oddlevel' : 'evenlevel'} ${i + 1} を付けました。` : '新しい頂点には到達しませんでした。') +
            (newE.length ? `矢印（prop 辺）${newE.length} 本は「レベル ${i} の predecessor → レベル ${i + 1}」を表し、最短交互路の DAG を作ります。` : '') : `このレベルには頂点がありません。`) +
          (nb.length ? ` DAG に乗らない辺は bridge です：${uniqPairs(nb).map(e => `(${e.u},${e.v}) tenacity ${e.t}`).join(', ')}。` : ''),
          { newV, hlE: newE, newBridges: nb, tag: 'level' });
      }
      let augmented = false;
      if (bucket.length) {
        rec('bucket', `tenacity ${2 * i + 1} の bridge を ${bucket.length} 件処理します。tenacity t の bridge を頂点とする増加路の長さはちょうど t なので、短い増加路から順に見つかります。各 bridge で DDFS を行い、増加路か新しい petal（花）のどちらかを得ます。`, { tag: 'bucket' });
      }
      for (let bi = 0; bi < bucket.length; ++bi) {
        const [u, v] = bucket[bi];
        bridgeCur = { t: 2 * i + 1, idx: bi };
        if (!erased[u] && !erased[v]) augmented = blossAug(u, v) || augmented;
        else rec('bridge-skip', `bridge (${u}, ${v}) の端点 ${erased[u] ? u : v} は削除済みなので飛ばします。`, { hlE: [[u, v]] });
      }
      bridgeCur = null;
      if (augmented) {
        const k = augCount - augBefore;
        rec('phase-end', `フェーズ ${phaseNo} 終了：長さ ${2 * i + 1} の頂点素な増加路 ${k} 本で増加し、マッチングは ${before} → ${mate.filter((x, k) => x > k).length} 辺になりました。次のフェーズでは最短増加路の長さが必ず長くなります。`, { tag: 'phase-end' });
        return true;
      }
      i++;
    }
    rec('done', `全レベルを調べても増加路が見つかりませんでした。したがって現在のマッチング（${mate.filter((x, k) => x > k).length} 辺）は最大マッチングです（Berge の定理）。フェーズ数 ${phaseNo}。`, { tag: 'done' });
    return false;
  }

  let error = null;
  try { while (phase()); } catch (e) { error = String(e && e.message || e); }
  const matching = [];
  for (let v = 0; v < n; v++) if (mate[v] > v) matching.push([v, mate[v]]);
  return { trace, matching, error, n, g };
}
if (typeof module !== 'undefined') module.exports = { runMV };
