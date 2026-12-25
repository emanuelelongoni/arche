// Compares what the reviewer said with what is known of an answer. See docs/proposals/ai-review.
import type { Judged, Used } from "./judge";

/** Dollars for a million tokens: in, out, kept for five minutes, taken from what was kept. */
export const PRICES: Record<string, [number, number, number, number]> = {
  "claude-sonnet-5-6": [2, 10, 2.5, 0.1],
  "claude-opus-5-6": [4, 20, 5, 0.2],
  "claude-haiku-5-5": [0.1, 0.5, 0.125, 0.01],
};
/** What one request cost. */
export function dollars(model: string, { input, output, written = 0, cached = 0 }: Pick<Used, "input" | "output" | "written" | "cached">): number {
  const [i, o, w, c] = PRICES[model];
  return ((input - written - cached) * i + output * o + written * w + cached * c) / 1e6;
}

export interface Known {
  label: "sound" | "gap" | "error";
  text: string;
  /** Whether it is a gap or an error can be argued, so that is not counted. */
  either?: boolean;
  /** The passage of the fault has another fault too: a program cannot tell which one was meant. */
  by_hand?: boolean;
  fault?: { quote?: string; missing?: string; why?: string };
  /** Slips of the pen that were put in on purpose, as they stand in the text. */
  slips?: string[];
}
/** The slips of ours that were mended, and whatever else was taken for one: a person reads those. */
export function slipsIn(known: Known, said: Judged): { mended: number; of: number; others: string[] } {
  const marked = "failed" in said ? [] : said.remarks.filter((r) => r.kind === "slip");
  const ours = known.slips ?? [];
  const at = (quote: string) => ({ from: known.text.indexOf(quote), to: known.text.indexOf(quote) + quote.length });
  const meet = (a: string, b: string) => at(a).from < at(b).to && at(b).from < at(a).to;
  return {
    mended: ours.filter((s) => marked.some((r) => meet(r.quote, s))).length,
    of: ours.length,
    others: marked.filter((r) => !ours.some((s) => meet(r.quote, s))).map((r) => `“${r.quote}” → “${r.fix}”`),
  };
}
/**
 * "elsewhere" has to be read by a person: the reviewer objected, but not to the passage of our fault,
 * or the fault is something missing and has no passage. It may have found it all the same.
 */
export type Found = "clear" | "objected" | "missed" | "placed" | "elsewhere" | "undecided";

export function foundBy(known: Known, said: Judged): Found {
  if ("failed" in said || said.outcome === "unsure") return "undecided";
  const objections = said.remarks.filter((r) => r.kind === "error" || r.kind === "gap");
  if (known.label === "sound") return objections.length ? "objected" : "clear";
  if (!objections.length) return "missed";
  const quote = known.fault?.quote;
  if (quote === undefined || known.by_hand) return "elsewhere";
  const from = known.text.indexOf(quote);
  const overlaps = objections.some((r) => {
    const at = r.quote ? known.text.indexOf(r.quote) : -1;
    return at >= 0 && at < from + quote.length && from < at + r.quote.length;
  });
  return overlaps ? "placed" : "elsewhere";
}

export interface Result {
  id: string;
  exercise: string;
  run: number;
  label: Known["label"];
  fault?: Known["fault"];
  either?: boolean;
  said: Judged;
  found: Found;
  slips?: ReturnType<typeof slipsIn>;
  seconds: number;
}
const number = (rs: Result[], f: Found) => rs.filter((r) => r.found === f).length;

/** Of the faults placed rightly: was a false statement called an error, and a gap a gap? */
const weighed = (rs: Result[]) => {
  const sure = rs.filter((r) => r.found === "placed" && !r.either && "outcome" in r.said);
  return { all: sure.length, right: sure.filter((r) => "outcome" in r.said && r.said.outcome === r.label).length };
};

export interface Count {
  faults: number;
  missed: number;
  placed: number;
  byHand: number;
  undecided: number;
  sound: number;
  objected: number;
  soundUndecided: number;
  weighed: number;
  rightWeight: number;
}
/** Counted for each run, since runs of one answer are not independent and must not be added up. */
export const counts = (results: Result[]): Count[] =>
  [...new Set(results.map((r) => r.run))]
    .sort((a, b) => a - b)
    .map((n) => {
      const run = results.filter((r) => r.run === n);
      const sound = run.filter((r) => r.label === "sound");
      const faulty = run.filter((r) => r.label !== "sound");
      const w = weighed(faulty);
      return {
        faults: faulty.length, missed: number(faulty, "missed"), placed: number(faulty, "placed"), byHand: number(faulty, "elsewhere"), undecided: number(faulty, "undecided"),
        sound: sound.length, objected: number(sound, "objected"), soundUndecided: number(sound, "undecided"), weighed: w.all, rightWeight: w.right,
      };
    });

export const countOf = (results: Result[]) =>
  counts(results)
    .map(
      (c, i) =>
        `Run ${i + 1}: of ${c.faults} faults ${c.missed} missed, ${c.placed} placed rightly, ${c.byHand} to be read by hand, ${c.undecided} undecided; of ${c.sound} sound answers ${c.objected} objected to, ${c.soundUndecided} undecided. Error or gap named as we do: ${c.rightWeight} of ${c.weighed}.`,
    )
    .join("\n");

/** Answers that were not judged alike in all runs. */
const wavering = (results: Result[]) => {
  const ids = [...new Set(results.map((r) => r.id))];
  return ids.filter((id) => new Set(results.filter((r) => r.id === id).map((r) => r.found)).size > 1).length;
};

/** One row for each way of asking. The runs stand side by side, "2, 3". */
export function compared(ways: { name: string; spent: number; results: Result[] }[]): string {
  const row = (w: (typeof ways)[number]) => {
    const c = counts(w.results);
    const runs = (f: (x: Count) => string | number) => c.map(f).join(", ");
    const times = w.results.map((r) => r.seconds).sort((a, b) => a - b);
    return `| ${w.name} | ${runs((x) => x.missed)} | ${runs((x) => x.byHand)} | ${c[0]?.faults ?? 0} | ${runs((x) => x.objected)} | ${c[0]?.sound ?? 0} | ${runs((x) => `${x.rightWeight}/${x.weighed}`)} | ${runs((x) => x.undecided + x.soundUndecided)} | ${wavering(w.results)} | ${((100 * w.spent) / Math.max(1, w.results.length)).toFixed(2)} | ${(times[Math.floor(times.length / 2)] ?? 0).toFixed(0)} |`;
  };
  return `| Way of asking | Missed | By hand | of faults | Objected to | of sound | Error or gap as we do | Undecided | Not alike in all runs | Cents a review | Seconds |
|---|---|---|---|---|---|---|---|---|---|---|
${ways.map(row).join("\n")}`;
}

const slipsOf = (results: Result[]) => {
  const all = results.flatMap((r) => (r.slips ? [{ id: r.id, run: r.run, ...r.slips }] : []));
  const others = all.flatMap((r) => r.others.map((o) => `- ${r.id}, run ${r.run}: ${o}`));
  return `Slips of the pen: ${all.reduce((n, r) => n + r.mended, 0)} of ${all.reduce((n, r) => n + r.of, 0)} mended, all runs together. Taken for slips besides those: ${others.length}.${others.length ? `\n\n${others.join("\n")}` : ""}`;
};

export function report(about: { name?: string; context?: boolean; model: string; effort: string; repair: boolean; facts?: boolean; asked: number; spent: number; stopped: string; when: string }, results: Result[]): string {
  const times = results.map((r) => r.seconds).sort((a, b) => a - b);
  const read = results.filter((r) => ["missed", "objected", "elsewhere", "undecided"].includes(r.found)).sort((a, b) => a.found.localeCompare(b.found) || a.id.localeCompare(b.id) || a.run - b.run);
  const said = (r: Result) => ("failed" in r.said ? `No review: ${r.said.failed}` : r.said.remarks.map((x) => `- **${x.kind}** ${x.quote ? `“${x.quote}”: ` : ""}${x.kind === "slip" ? `should be “${x.fix}”` : x.text}`).join("\n") || "No remark.");
  return `# ${about.name ? `${about.name}: ` : ""}${about.model}, effort ${about.effort}${about.repair ? ", asked to repair" : ""}${about.facts === false ? ", without the check of facts" : ""}${about.context ? ", with the text before the exercise" : ""}, ${about.when.slice(0, 10)}

${results.length} of ${about.asked} reviews${about.stopped ? `, stopped early (${about.stopped})` : ""}. $${about.spent.toFixed(2)} in all, ${((100 * about.spent) / results.length).toFixed(2)} cents a review; the middle one took ${times[Math.floor(times.length / 2)].toFixed(0)} seconds.

${countOf(results)}

${slipsOf(results)}

"To be read by hand" means that the reviewer objected, but a program cannot tell whether it named our fault. Below is everything that is not plainly right.

${read.map((r) => `## ${r.id}, run ${r.run}: ${r.found}\n\nOur label: ${r.label}. ${r.fault ? `${r.fault.quote ? `“${r.fault.quote}” ` : `Missing: ${r.fault.missing}`} ${r.fault.why ?? ""}` : ""}\n\n${said(r)}`).join("\n\n")}
`;
}
