// Tests the experiments' own data: node check.mjs <built folder>.
import path from "node:path";
import { pathToFileURL } from "node:url";
const from = (f) => import(pathToFileURL(path.resolve(process.argv[2], f)).href);
const { GROUPS, fits } = await from("word.js");
const { broken } = await from("lab.js");
let bad = 0;
const must = (ok, what) => { if (!ok) bad++, console.log("WRONG:", what); };

/* The missing word: the tables are groups, and the number of paintings that fit is the one on the page. */
for (const [k, { T, all }] of Object.entries(GROUPS)) {
  const n = T.length;
  must(T.every((r, x) => new Set(r).size === n && r.every((v, y) => v >= 0 && T.every((_, z) => T[v][z] === T[x][T[y][z]]))), `${k} is no group`);
  let count = 0;
  (function paint(c, used) {
    if (c.length === n) return void (used > 1 && used < n && fits(T, c) && count++);
    for (let x = 0; x <= used; x++) paint([...c, x], Math.max(used, x + 1));
  })([], 0);
  must(count === all, `${k}: ${count} paintings fit, the page says ${all}`);
}
/* The laboratory: which of the eight sentences are broken. */
const whole = ["any", "odd", "prime", "power"].flatMap((i) => ["n", "p"].filter((b) => !broken(i, b)).map((b) => `${i} ${b}`));
must(whole.join() === "prime n,prime p,power p", `sentences that survive: ${whole}`);
/* The new wish: the triples for 13. */
const triples = [];
for (let x = 1; x < 13; x++) for (let y = 1; y < 13; y++) for (let z = 1; z < 13; z++) if (x * x + 4 * y * z === 13) triples.push(`${x}${y}${z}`);
must(triples.join() === "113,131,311", `triples: ${triples}`);
/* Fifteen: which t have t^3 = 1 modulo 5. */
must([1, 2, 3, 4].filter((t) => t ** 3 % 5 === 1).join() === "1", "the possible t");
console.log(bad ? `${bad} wrong` : "all right");
process.exit(bad ? 1 : 0);
