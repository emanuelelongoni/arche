import { plainText, tex } from "../../render";
import { loadAtom } from "../../repo";
import type { Formula } from "../data";
import chosen from "./formulas.json";

const flat = (s: string) => s.replace(/\s+/g, " ");

/** Formulas as their entries have them. One whose entry has changed or is not here is left out, so none stands without its text. */
export function formulas() {
  const out: Formula[] = [];
  for (const [id, formula] of chosen as [string, string][]) {
    const atom = loadAtom(id);
    if (atom && flat(atom.body).includes(flat(formula))) out.push({ id, title: plainText(atom.title ?? ""), html: tex(`\\displaystyle ${formula}`) });
  }
  return { formulas: out };
}
