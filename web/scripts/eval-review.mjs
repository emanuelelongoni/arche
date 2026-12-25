// Runs the reviewer on the answers with known faults in docs/proposals/ai-review.
//   node scripts/eval-review.mjs                      says what would be sent and what it may cost; asks no model
//   node scripts/eval-review.mjs --go                 asks Claude, with ANTHROPIC_API_KEY or the sign-in of `ant auth login`
//     --set cases|harder|slips|all  --only <exercises or answers, with commas>  --runs 3
//     --model claude-haiku-5-5  --effort low|medium|high  --repair  --context  --facts
//     --most 5 (dollars: nothing new is asked once that is spent)
//   node scripts/eval-review.mjs --compare --go       the ways of asking in WAYS, one after the other, stops at $10
// The reports go to .evals/, which git ignores.
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import { parse } from "yaml";
import { exercise } from "../lib/review/exercise.ts";
import { askFor, judge, MODEL } from "../lib/review/judge.ts";
import { compared, countOf, dollars, foundBy, PRICES, report, slipsIn } from "../lib/review/measure.ts";

const web = path.join(import.meta.dirname, "..");
process.chdir(web);
const { values: o } = parseArgs({
  options: {
    go: { type: "boolean" }, compare: { type: "boolean" }, repair: { type: "boolean" }, context: { type: "boolean" }, facts: { type: "boolean" },
    model: { type: "string", default: MODEL }, effort: { type: "string", default: "medium" }, set: { type: "string", default: "all" },
    runs: { type: "string" }, only: { type: "string" }, most: { type: "string" },
  },
});
const runs = Number(o.runs ?? (o.compare ? 2 : 3));
const most = Number(o.most ?? (o.compare ? 10 : 5));
if (!(Number.isInteger(runs) && runs > 0 && most > 0 && ["low", "medium", "high"].includes(o.effort) && ["cases", "harder", "slips", "all"].includes(o.set))) throw new Error("--runs, --most, --effort or --set makes no sense");

/** False facts that the learner says are not proved: Sonnet 5.6 asked for the proof and passed over the falsehood in half the runs of the first. */
const HIDDEN = "below-six-wrong-list,hidden-squares-modulo-eight,hidden-gaussian-primes,hidden-union-of-closed";
/** What --compare tries. The first is what the site does now. */
const WAYS = [
  { name: "as on the site now, hidden false facts", only: HIDDEN, runs: 5 },
  { name: "facts first, hidden false facts", only: HIDDEN, runs: 5, facts: true },
  { name: "effort high, hidden false facts", only: HIDDEN, runs: 5, effort: "high" },
  { name: "Opus 5.6, hidden false facts", only: HIDDEN, runs: 5, model: "claude-opus-5-6" },
  { name: "facts first, everything", facts: true },
];
const ways = (o.compare ? WAYS.map((w) => ({ set: "all", ...w })) : [{ name: "", set: o.set, repair: o.repair, facts: o.facts, context: o.context, model: o.model, effort: o.effort }]).map((w) => ({ model: MODEL, effort: "medium", runs, only: o.only, ...w }));

const read = (set) => parse(readFileSync(`../docs/proposals/ai-review/${set}.yaml`, "utf8")).flatMap((c) => c.answers.map((a) => ({ ...a, exercise: c.exercise })));
const sets = { cases: read("cases"), harder: read("harder"), slips: read("slips") };
sets.all = [...sets.cases, ...sets.harder, ...sets.slips];
const library = new Map(sets.all.map((a) => [a.exercise, exercise(a.exercise)]));
for (const [id, x] of library) if (!x) throw new Error(`${id} is not in the library`);

for (const w of ways) {
  if (!PRICES[w.model]) throw new Error(`No price is known for ${w.model}, so the limit on spending could not be kept. Add it to lib/review/measure.ts.`);
  const answers = sets[w.set].filter((a) => !w.only || w.only.split(",").some((x) => [a.id, a.exercise].includes(x)));
  w.jobs = Array.from({ length: w.runs }, (_, run) => answers.map((a) => ({ ...a, run: run + 1, x: library.get(a.exercise) }))).flat();
  // Four characters to a token is rough. The easy answers took about 500 tokens for each reply; harder ones and more effort take more.
  const reply = w.effort === "high" ? 3000 : 1500;
  w.guess = dollars(w.model, { input: w.jobs.reduce((n, j) => n + askFor(j.x, j.text, w.context).length / 4 + 2000, 0), output: w.jobs.length * reply });
}
const all = ways.flatMap((w) => w.jobs);
if (!all.length) throw new Error("There is no such answer.");
for (const w of ways) if (w.jobs.length) console.log(`${w.jobs.length} reviews by ${w.model}, effort ${w.effort}${w.name ? `, ${w.name}` : [w.repair && ", asked to repair", w.facts && ", facts first", w.context && ", with the text before the exercise"].filter(Boolean).join("")}: about $${w.guess.toFixed(2)}`);
console.log(`${all.length} reviews in all: about $${ways.reduce((n, w) => n + w.guess, 0).toFixed(2)}, and never much more than $${most}.`);
if (!o.go) {
  if (!o.compare) console.log(`\nThe first request, without the rules:\n\n${askFor(all[0].x, all[0].text, ways[0].context)}`);
  console.log("\nNothing was sent. Add --go to ask the model.");
  process.exit(0);
}

const { default: Anthropic } = await import("@anthropic-ai/sdk");
const client = new Anthropic({ maxRetries: 8 });
let spent = 0;
let failures = 0;
let stopped = "";

async function run(w) {
  const results = [];
  const before = spent;
  const queue = [...w.jobs];
  const worker = async () => {
    for (let j = queue.shift(); j && !stopped; j = queue.shift()) {
      if (spent >= most) return void (stopped = `the limit of $${most} was reached`);
      const from = Date.now();
      try {
        const said = await judge(client, j.x, j.text, w);
        spent += dollars(w.model, said.used);
        results.push({ id: j.id, exercise: j.exercise, run: j.run, label: j.label, fault: j.fault, either: j.either, said, found: foundBy(j, said), slips: slipsIn(j, said), seconds: (Date.now() - from) / 1000 });
        console.log(`${j.id} ${j.run}: ${results.at(-1).found}`);
      } catch (e) {
        // A wrong key or request will not get better. Anything else may pass, but not for ever.
        console.error(`${j.id} ${j.run}: ${e.message}`);
        if ([400, 401, 403, 404].includes(e.status) || ++failures >= 10) stopped = `${j.id}: ${e.message}`;
      }
    }
  };
  await Promise.all(Array.from({ length: 8 }, worker));
  const about = { name: w.name, model: w.model, effort: w.effort, repair: !!w.repair, facts: !!w.facts, context: !!w.context, asked: w.jobs.length, spent: spent - before, stopped, when: new Date().toISOString() };
  return { about, results };
}

const done = [];
/** Written after each way of asking, so that nothing is lost if the program is stopped. */
function save(name) {
  mkdirSync(".evals", { recursive: true });
  const kept = done.filter((d) => d.results.length);
  if (!kept.length) return;
  writeFileSync(`.evals/${name}.json`, JSON.stringify(o.compare ? kept : kept[0], null, 1));
  const table = compared(kept.map((d) => ({ name: d.about.name || d.about.model, spent: d.about.spent, results: d.results })));
  writeFileSync(`.evals/${name}.md`, `${o.compare ? `# Ways of asking compared, ${name.slice(0, 10)}\n\n${table}\n\n"By hand" means that the reviewer objected, but a program cannot tell whether it named our fault. Runs stand side by side.\n\n` : ""}${kept.map((d) => report(d.about, d.results)).join("\n\n")}`);
  return table;
}
const at = new Date().toISOString().slice(0, 16).replace(":", "");
const name = o.compare ? `${at}-compare` : `${at}-${o.model.replaceAll("/", "-")}-${o.effort}${o.repair ? "-repair" : ""}${o.context ? "-context" : ""}${o.facts ? "-facts" : ""}`;
let table;
for (const w of ways) {
  if (!w.jobs.length || stopped) continue;
  if (w.name) console.log(`\n${w.name}`);
  const d = await run(w);
  done.push(d);
  table = save(name) ?? table;
  if (d.results.length) console.log(countOf(d.results));
}
if (table) console.log(`\n${o.compare ? `${table}\n\n` : ""}Spent: $${spent.toFixed(2)}. Report: web/.evals/${name}.md and .json`);
if (stopped) {
  console.error(`Stopped early: ${stopped}`);
  process.exit(1);
}
