// Runs the reviewer on the answers with known faults in docs/proposals/ai-review/cases.yaml.
//   node scripts/eval-review.mjs                      says what would be sent and what it may cost; asks no model
//   node scripts/eval-review.mjs --go                 asks Claude, with ANTHROPIC_API_KEY or the sign-in of `ant auth login`
//     --model claude-haiku-5-5  --effort low|medium|high  --repair  --runs 3
//     --only <exercise or answer>  --most 5 (dollars: nothing new is asked once that is spent)
// The report goes to .evals/, which git ignores.
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { parseArgs } from "node:util";
import { parse } from "yaml";
import { exercise } from "../lib/review/exercise.ts";
import { askFor, judge, MODEL } from "../lib/review/judge.ts";
import { countOf, foundBy, PRICES, report } from "../lib/review/measure.ts";

const web = path.join(import.meta.dirname, "..");
process.chdir(web);
const { values: o } = parseArgs({
  options: {
    go: { type: "boolean" }, repair: { type: "boolean" }, model: { type: "string", default: MODEL }, effort: { type: "string", default: "medium" },
    runs: { type: "string", default: "3" }, only: { type: "string" }, most: { type: "string", default: "5" },
  },
});
const runs = Number(o.runs);
const most = Number(o.most);
if (!(Number.isInteger(runs) && runs > 0 && most > 0 && ["low", "medium", "high"].includes(o.effort))) throw new Error("--runs, --most or --effort makes no sense");
const price = PRICES[o.model];
if (!price) throw new Error(`No price is known for ${o.model}, so the limit on spending could not be kept. Add it to lib/review/measure.ts.`);
const dollars = (input, output) => (input * price[0] + output * price[1]) / 1e6;

const cases = parse(readFileSync("../docs/proposals/ai-review/cases.yaml", "utf8"))
  .flatMap((c) => c.answers.map((a) => ({ ...a, exercise: c.exercise })))
  .filter((a) => !o.only || [a.id, a.exercise].includes(o.only));
if (!cases.length) throw new Error("There is no such answer.");
const jobs = Array.from({ length: runs }, (_, run) => cases.map((a) => ({ ...a, run: run + 1, x: exercise(a.exercise) }))).flat();
for (const j of jobs) if (!j.x) throw new Error(`${j.exercise} is not in the library`);

// Four characters to a token is rough, and 4,000 tokens for each reply is a guess until it has been measured.
const guess = dollars(jobs.reduce((n, j) => n + askFor(j.x, j.text).length / 4 + 1500, 0), jobs.length * 4000);
console.log(`${jobs.length} reviews of ${cases.length} answers by ${o.model}, effort ${o.effort}${o.repair ? ", asked to repair" : ""}: about $${guess.toFixed(2)}, and never much more than $${most}.`);
if (!o.go) {
  console.log(`\nThe first request, without the rules:\n\n${askFor(jobs[0].x, jobs[0].text)}\n\nNothing was sent. Add --go to ask the model.`);
  process.exit(0);
}

const { default: Anthropic } = await import("@anthropic-ai/sdk");
const client = new Anthropic({ maxRetries: 4 });
const results = [];
let spent = 0;
let stopped = "";
const queue = [...jobs];
const worker = async () => {
  for (let j = queue.shift(); j && !stopped; j = queue.shift()) {
    if (spent >= most) return void (stopped = `the limit of $${most} was reached`);
    const from = Date.now();
    try {
      const said = await judge(client, j.x, j.text, { model: o.model, effort: o.effort, repair: o.repair });
      spent += dollars(said.used.input, said.used.output);
      results.push({ id: j.id, exercise: j.exercise, run: j.run, label: j.label, fault: j.fault, said, found: foundBy(j, said), seconds: (Date.now() - from) / 1000 });
      console.log(`${j.id} ${j.run}: ${results.at(-1).found}`);
    } catch (e) {
      stopped = `${j.id}: ${e.message}`;
    }
  }
};
await Promise.all(Array.from({ length: 4 }, worker));

if (results.length) {
  const about = { model: o.model, effort: o.effort, repair: !!o.repair, asked: jobs.length, spent, stopped, when: new Date().toISOString() };
  mkdirSync(".evals", { recursive: true });
  const name = `.evals/${about.when.slice(0, 16).replace(":", "")}-${o.model.replaceAll("/", "-")}-${o.effort}${o.repair ? "-repair" : ""}`;
  writeFileSync(`${name}.json`, JSON.stringify({ about, results }, null, 1));
  writeFileSync(`${name}.md`, report(about, results));
  console.log(`\n${countOf(results)}\nSpent: $${spent.toFixed(2)}. Report: web/${name}.md`);
}
if (stopped) {
  console.error(`Stopped early: ${stopped}`);
  process.exit(1);
}
