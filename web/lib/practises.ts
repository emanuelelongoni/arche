// What a problem trains. Its solution lists everything that it uses, and most of that is used in passing: Lagrange's
// theorem stands in hundreds of solutions that say only "its order divides 12". So each entry is weighed, and at most two stay.

export interface Facts {
  atoms: Map<string, { kind: string; cluster: string; named: boolean; /** What it requires, with the capability. */ uses: Map<string, string>; solves?: string }>;
  /** How many entries require this one. */
  needed: Map<string, number>;
}

/** Below this an entry is often used only in passing. With it the first name was right for 34 of 40 problems read by Opus 5.6 (1 January 2027). */
const ENOUGH = 3.4;
/** What a solution only reads, compares or states is not trained by it: it may even say that the theorem does not apply. */
const AT_WORK = new Set(["apply", "adapt", "compute", "select", "reconstruct"]);
const LESSONS = new Set(["statement", "construction", "technique"]);

/** The lesson for which a problem was written: x.grp.cosets.lagrange.01 belongs to grp.cosets.lagrange. */
export function lessonOf(problem: string, has: (id: string) => boolean): string | undefined {
  for (let s = problem.replace(/^x\./, ""); s.includes("."); s = s.slice(0, s.lastIndexOf("."))) if (has(s)) return s;
}

/** For each problem the theorems and techniques that it trains, the first the most. */
export function practised({ atoms, needed }: Facts): Map<string, string[]> {
  const solutions = new Map<string, string[]>();
  for (const [id, a] of atoms) if (a.kind === "solution" && a.solves) solutions.set(a.solves, [...(solutions.get(a.solves) ?? []), id]);
  const out = new Map<string, string[]>();
  for (const [p, a] of atoms) {
    if (a.kind !== "problem") continue;
    const weight = new Map<string, number>();
    const lesson = lessonOf(p, (id) => atoms.has(id));
    for (const s of solutions.get(p) ?? [])
      for (const [t, capability] of atoms.get(s)!.uses) {
        const b = atoms.get(t);
        if (b?.kind !== "statement" || !b.named || !AT_WORK.has(capability)) continue;
        // The rarer it is needed, the more it says that this problem needs it.
        weight.set(t, Math.log(3000 / needed.get(t)!) / 2 + (b.cluster === a.cluster ? 1.2 : 0) + (a.uses.has(t) ? 1 : 0) + (t === lesson ? 4 : 0));
      }
    const l = lesson && atoms.get(lesson);
    if (l && l.named && LESSONS.has(l.kind)) weight.set(lesson, Math.max(5, weight.get(lesson) ?? 0));
    const best = [...weight].filter(([, w]) => w >= ENOUGH).sort((x, y) => y[1] - x[1] || (x[0] < y[0] ? -1 : 1));
    if (best.length) out.set(p, best.slice(0, 2).map(([t]) => t));
  }
  return out;
}
