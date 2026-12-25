// How often the search has a right answer first, among the first three and among the first ten.
//   npm run eval:search             both sets of questions
//   npm run eval:search -- --show   and every question whose right answer is not first
//   npm run eval:search -- --words  without the model for meaning
// tests/search/queries.tsv holds what readers may type: names, other names, typing errors, beginnings, formulas,
// questions. The search was built with it, so it shows what a change breaks and not how good the search is.
// tests/search/asked.tsv holds titles of much read questions on Mathematics Stack Exchange that the library can
// answer. Only the rule for the nines of 0.999… was made after one of them. In both, a line is the kind, the question and the
// ids that answer it; "*" stands for any end.
import "./hooks.mjs";
import { readFileSync } from "node:fs";
import path from "node:path";

const { answer, search } = await import("../lib/search/search.ts");
const has = (o) => process.argv.includes(o);
const idOf = (d) => (d.id.startsWith("inquiry:") ? `inq:${d.id.slice(8)}` : d.id.startsWith("subject:") ? d.href : d.id);
const fits = (id, want) => want.some((w) => (w.endsWith("*") ? id.startsWith(w.slice(0, -1)) : w === id));
const share = (n, of) => `${Math.round((100 * n) / of)} %`.padStart(7);

await answer("the first question reads the index");
for (const set of ["queries", "asked"]) {
  const by = new Map();
  const times = [];
  for (const line of readFileSync(path.join(import.meta.dirname, "..", "tests", "search", `${set}.tsv`), "utf8").trim().split("\n")) {
    const [kind, q, ids] = line.split("\t");
    const from = performance.now();
    const { hits } = has("--words") ? search(q, { most: 10, typing: true }) : await answer(q, { most: 10, typing: true });
    times.push(performance.now() - from);
    const at = hits.findIndex((h) => fits(idOf(h.doc), ids.split(" "))) + 1;
    for (const k of set === "asked" ? ["all"] : [kind, "all"]) by.set(k, [...(by.get(k) ?? []), at]);
    if (has("--show") && at !== 1) console.log(`${at || "-"}\t${q}\t${hits.slice(0, 3).map((h) => idOf(h.doc)).join(" ")}`);
  }
  console.log(`\n${set}.tsv`.padEnd(14), "number", " first", "  first 3", " first 10");
  for (const [k, ats] of [...by].sort((a, b) => (a[0] === "all") - (b[0] === "all")))
    console.log(k.padEnd(12), String(ats.length).padStart(6), share(ats.filter((a) => a === 1).length, ats.length), share(ats.filter((a) => a && a <= 3).length, ats.length), " ", share(ats.filter(Boolean).length, ats.length));
  times.sort((a, b) => a - b);
  console.log(`half of the answers took less than ${times[times.length >> 1].toFixed(0)} ms, and 95 of 100 less than ${times[Math.floor(times.length * 0.95)].toFixed(0)} ms`);
}
