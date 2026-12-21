// What a check needs in the browser, and how an answer is marked. Forms and normalisation are
// those of tools/render_development.py; its docstring says what the normalisation does and why.

export type CheckKey =
  | { form: "number"; answer: number }
  | { form: "table"; answer: number[][] }
  | { form: "expression"; accept: string[] }
  | { form: "choice"; answer: number[] }
  | { form: "blanks" | "match" | "order"; answer: number[] }
  | { form: "locate"; answer: string[] };

export interface CheckView {
  id: string;
  n: number;
  question: string;
  form: string;
  key: CheckKey | null;
  explanation: string;
  about: string;
  lean: { declaration: string; scope: string } | null;
}

export function normalise(s: string): string {
  return s
    .replace(/\$/g, "")
    .replace(/\\[,;:! ]/g, "")
    .replace(/\s+/g, "")
    .replace(/\\cap/g, "∩")
    .replace(/\\cdot|·|\*/g, "")
    .replace(/⁻¹|\^\{-1\}|\^\(-1\)/g, "^-1")
    .replace(/\\prime|[’′]/g, "'")
    .replace(/[{}_]/g, "");
}

/** What the reader typed, as TeX for the preview. */
export const asTex = (s: string) => s.replace(/∩/g, "\\cap ").replace(/⁻¹/g, "^{-1}").replace(/′/g, "'");

const same = <T>(a: T[], b: T[]) => a.length === b.length && [...a].sort().every((x, i) => x === [...b].sort()[i]);

/** `value` reads a field by its key; `picked` lists the chosen options or steps. */
export function isRight(key: CheckKey, value: (k: string) => string, picked: string[]): boolean {
  const number = (k: string, a: number) => value(k) !== "" && Number(value(k)) === Number(a);
  switch (key.form) {
    case "number":
      return number("0", key.answer);
    case "table":
      return key.answer.every((row, i) => row.every((a, j) => number(`${i}.${j}`, a)));
    case "expression": {
      const v = normalise(value("0"));
      return v !== "" && key.accept.some((a) => normalise(a) === v);
    }
    case "choice":
      return same(picked, key.answer.map(String));
    case "locate":
      return same(picked, key.answer);
    default:
      return key.answer.every((a, i) => number(String(i), a));
  }
}
