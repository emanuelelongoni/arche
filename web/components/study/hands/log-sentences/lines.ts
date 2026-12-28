/** Formulas about "= 0": "t = 0" for the letter x or a number, "if … then", and "for every x". */
export type F = { is: "zero"; t: "x" | 0 | 1 } | { is: "if"; a: F; b: F } | { is: "all"; of: F };
export type Line = { under: boolean; f: F; why: string; from?: number };

export const zero = (t: "x" | 0 | 1): F => ({ is: "zero", t });
export const X = zero("x");
export const free = (f: F): boolean => (f.is === "zero" ? f.t === "x" : f.is === "if" ? free(f.a) || free(f.b) : false);
export const put = (f: F, v: 0 | 1): F => (f.is === "zero" ? (f.t === "x" ? zero(v) : f) : f.is === "if" ? { is: "if", a: put(f.a, v), b: put(f.b, v) } : f);
export const show = (f: F, inner = false): string => {
  if (f.is === "zero") return `${f.t} = 0`;
  if (f.is === "all") return `∀x ${f.of.is === "if" ? `(${show(f.of)})` : show(f.of)}`;
  const s = `${show(f.a, true)} → ${show(f.b, true)}`;
  return inner ? `(${s})` : s;
};
/** Truth among the integers. For these formulas it only matters whether x is zero, so 0 and 1 stand for all. */
export const holds = (f: F, x: 0 | 1): boolean => (f.is === "zero" ? (f.t === "x" ? x : f.t) === 0 : f.is === "if" ? !holds(f.a, x) || holds(f.b, x) : holds(f.of, 0) && holds(f.of, 1));
/** Whoever grants what is assumed gets something true, whatever x is. */
export const correct = (l: { under: boolean; f: F }) => ([0, 1] as const).every((x) => (l.under && x !== 0) || holds(l.f, x));

export const STEPS = ["assume that x = 0", "x was arbitrary", "end the assumption", "insert 0", "insert 1", "use that 0 = 0"] as const;
/** What a step makes of the last line, or why it cannot be made. `strict` keeps the condition on "every". */
export function step(last: Line | undefined, k: number, strict: boolean): Line | string {
  if (k === 0) return last ? "This proof has begun already." : { under: true, f: X, why: "it is assumed" };
  if (!last) return "First something has to stand there.";
  const { under, f } = last;
  if (k === 1) {
    if (strict && under) return "Refused. The letter x stands free on the left: something has been assumed about it.";
    return { under, f: { is: "all", of: f }, why: under ? "“x was arbitrary”" : "x was arbitrary" };
  }
  if (k === 2) return under ? { under: false, f: { is: "if", a: X, b: f }, why: "assumed on the left, now “if”" } : "Nothing is assumed any more.";
  if (k === 3 || k === 4) return f.is === "all" ? { under, f: put(f.of, k === 3 ? 0 : 1), why: `use “every”, with ${k - 3} for x` } : "Only what holds for every x may be used for a number.";
  return f.is === "if" && f.a.is === "zero" && f.a.t === 0 ? { under, f: f.b, why: "0 = 0 is true, use “if”" } : "The line does not begin with “if 0 = 0”.";
}
