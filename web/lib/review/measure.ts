// Compares what the reviewer said with what is known of an answer. See docs/proposals/ai-review.
import type { Judged } from "./judge";

/** Dollars for a million tokens, in and out. */
export const PRICES: Record<string, [number, number]> = {
  "claude-sonnet-5-6": [2, 10],
  "claude-opus-5-6": [4, 20],
  "claude-haiku-5-5": [0.1, 0.5],
};

export interface Known {
  label: "sound" | "gap" | "error";
  text: string;
  /** The passage of the fault has another fault too: a program cannot tell which one was meant. */
  by_hand?: boolean;
  fault?: { quote?: string; missing?: string; why?: string };
}
/**
 * "elsewhere" has to be read by a person: the reviewer objected, but not to the passage of our fault,
 * or the fault is something missing and has no passage. It may have found it all the same.
 */
export type Found = "clear" | "objected" | "missed" | "placed" | "elsewhere" | "undecided";

export function foundBy(known: Known, said: Judged): Found {
  if ("failed" in said || said.outcome === "unsure") return "undecided";
  const objections = said.remarks.filter((r) => r.kind !== "unclear");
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
  said: Judged;
  found: Found;
  seconds: number;
}
const number = (rs: Result[], f: Found) => rs.filter((r) => r.found === f).length;

/** One line for each run, since runs of one answer are not independent and must not be added up. */
export const countOf = (results: Result[]) =>
  [...new Set(results.map((r) => r.run))]
    .sort((a, b) => a - b)
    .map((n) => {
      const run = results.filter((r) => r.run === n);
      const sound = run.filter((r) => r.label === "sound");
      const faulty = run.filter((r) => r.label !== "sound");
      return `Run ${n}: of ${faulty.length} faults ${number(faulty, "missed")} missed, ${number(faulty, "placed")} placed rightly, ${number(faulty, "elsewhere")} to be read by hand, ${number(faulty, "undecided")} undecided; of ${sound.length} sound answers ${number(sound, "objected")} objected to, ${number(sound, "undecided")} undecided.`;
    })
    .join("\n");

export function report(about: { model: string; effort: string; repair: boolean; asked: number; spent: number; stopped: string; when: string }, results: Result[]): string {
  const times = results.map((r) => r.seconds).sort((a, b) => a - b);
  const read = results.filter((r) => ["missed", "objected", "elsewhere", "undecided"].includes(r.found)).sort((a, b) => a.found.localeCompare(b.found) || a.id.localeCompare(b.id) || a.run - b.run);
  const said = (r: Result) => ("failed" in r.said ? `No review: ${r.said.failed}` : r.said.remarks.map((x) => `- **${x.kind}** ${x.quote ? `“${x.quote}”: ` : ""}${x.text}`).join("\n") || "No remark.");
  return `# ${about.model}, effort ${about.effort}${about.repair ? ", asked to repair" : ""}, ${about.when.slice(0, 10)}

${results.length} of ${about.asked} reviews${about.stopped ? `, stopped early (${about.stopped})` : ""}. $${about.spent.toFixed(2)} in all, ${((100 * about.spent) / results.length).toFixed(2)} cents a review; the middle one took ${times[Math.floor(times.length / 2)].toFixed(0)} seconds.

${countOf(results)}

"To be read by hand" means that the reviewer objected, but a program cannot tell whether it named our fault. Below is everything that is not plainly right.

${read.map((r) => `## ${r.id}, run ${r.run}: ${r.found}\n\nOur label: ${r.label}. ${r.fault ? `${r.fault.quote ? `“${r.fault.quote}” ` : `Missing: ${r.fault.missing}`} ${r.fault.why ?? ""}` : ""}\n\n${said(r)}`).join("\n\n")}
`;
}
