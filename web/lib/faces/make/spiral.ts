import { plainText } from "../../render";
import { atomHead, kindName, titled } from "../../repo";
import { listed } from "../../subjectKeys";
import type { Question } from "../data";

const flat = (s: string) => plainText(s).replace(/\s+/g, " ").trim();
/** Always the same order, in which neighbours have nothing to do with each other. */
const mixed = (s: string) => [...s].reduce((h, c) => Math.imul(h ^ c.charCodeAt(0), 16777619) >>> 0, 2166136261);

/** Every title that is a question, but for exercises. */
export function spiral() {
  const all = titled()
    .filter((a) => !a.id.startsWith("x.") && listed(a.id.split(".")[0]) && a.kind !== "problem" && a.kind !== "solution")
    .map((a): Question => [a.id, flat(a.title), kindName(a.kind), flat(atomHead(a.id)?.gist ?? "")])
    .filter(([, title]) => title.endsWith("?"));
  return { spiral: all.sort((a, b) => mixed(a[0]) - mixed(b[0])) };
}
