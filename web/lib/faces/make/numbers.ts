import { plainText } from "../../render";
import { atomHead } from "../../repo";
import type { Counted } from "../data";
import chosen from "./numbers.json";

const SMALL = "zero one two three four five six seven eight nine ten eleven twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen".split(" ");
const TENS = "twenty thirty forty fifty sixty seventy eighty ninety".split(" ");
/** A number in words, as titles have it: one hundred and thirty-three. */
export function words(n: number): string {
  if (n < 20) return SMALL[n];
  if (n < 100) return TENS[Math.floor(n / 10) - 2] + (n % 10 ? `-${SMALL[n % 10]}` : "");
  const [of, name] = n < 1000 ? [100, "hundred"] : [1000, "thousand"];
  return `${words(Math.floor(n / of))} ${name}${n % of ? `${n % of < 100 ? " and" : ""} ${words(n % of)}` : ""}`;
}
/** Whether a title speaks of a number: in digits, in words, or as "a hundred". */
export function says(title: string, n: number) {
  const as = [String(n), words(n), words(n).replace(/^one /, "")];
  return as.some((w) => new RegExp(`(?<![\\w-])${w}(?![\\w-])`, "i").test(title));
}

/** Numbers that titles speak of, upwards, each with some of these titles. A title that no longer has its number is left out. */
export function numbers() {
  const out: Counted[] = [];
  for (const [n, ids] of chosen as [number, string[]][]) {
    const of = ids.flatMap((id) => {
      const title = plainText(atomHead(id)?.title ?? "");
      return title && says(title, n) ? [{ id, title }] : [];
    });
    if (of.length) out.push({ n, of });
  }
  return { numbers: out };
}
