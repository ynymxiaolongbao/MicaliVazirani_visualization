// JS 版（src/engine.js）と C++ 実装の出力を、ランダムグラフで突き合わせます。
// 使い方: node test/compare.js <C++ 実行ファイル> [グラフ数]
//   例: g++ -std=c++17 -O2 20260404.cpp -o mv && node test/compare.js ./mv 3000
const { runMV } = require('../src/engine.js');
const { execFileSync } = require('child_process');
const bin = process.argv[2];
const count = +(process.argv[3] || 3000);
if (!bin) { console.error('usage: node test/compare.js <mv-binary> [count]'); process.exit(2); }
let seed = 12345;
const rnd = () => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed / 2147483648; };
let bad = 0;
function check(n, edges) {
  const input = `${n} ${edges.length}\n` + edges.map(e => e.join(' ')).join('\n') + '\n';
  const expected = execFileSync(bin, { input }).toString().trim();
  const r = runMV(n, edges);
  const got = [r.matching.length, ...r.matching.map(e => e.join(' '))].join('\n');
  if (r.error || got !== expected) {
    bad++;
    if (bad <= 3) console.log('不一致:', r.error || '', '\n' + input, '\nC++:\n' + expected, '\nJS:\n' + got);
  }
}
for (let t = 0; t < count; t++) {
  const n = 2 + Math.floor(rnd() * 16), p = rnd() * 0.5, e = [];
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) if (rnd() < p) e.push(rnd() < .5 ? [a, b] : [b, a]);
  for (let k = e.length - 1; k > 0; k--) { const j = Math.floor(rnd() * (k + 1)); [e[k], e[j]] = [e[j], e[k]]; }
  check(n, e);
}
console.log(`${count} グラフ中 不一致 ${bad} 件`);
process.exit(bad ? 1 : 0);
