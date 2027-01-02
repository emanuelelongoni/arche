// Which four things a reader may choose between when they look at a theorem before its proof.

export interface Known {
  id: string;
  /** The techniques that are easily taken for it. */
  near: string[];
}
export interface Choice {
  about: string;
  /** The technique for whose sake the theorem was taken. */
  technique: string;
  options: string[];
}

/** A number for a text, always the same (FNV-1a). */
function hash(s: string): number {
  let h = 0x811c9dc5;
  for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 0x01000193) >>> 0;
  // The last letters would otherwise hardly change the order.
  h = Math.imul(h ^ (h >>> 15), 0x2c1b3c6d) >>> 0;
  return (h ^ (h >>> 12)) >>> 0;
}
/** In an order that looks like chance, and that is the same for the same `seed`. */
export const shuffled = <T extends string>(list: readonly T[], seed: string): T[] => [...list].sort((a, b) => hash(`${seed} ${a}`) - hash(`${seed} ${b}`) || a.localeCompare(b));

/**
 * For each technique up to `most` theorems, taken in turns, so that no two in a row ask for the same one.
 * `model` has the theorems in which a technique is clearly at work, `uses` everything that the proofs of a theorem do.
 * One of the four is the technique, one is easily taken for it if there is such a one, and the others are far from both.
 */
export function choices(all: readonly Known[], model: ReadonlyMap<string, readonly string[]>, uses: ReadonlyMap<string, ReadonlyMap<string, unknown>>, most = 3): Choice[] {
  const out: Choice[] = [];
  const taken = new Set<string>();
  for (let round = 0; round < most; round++)
    for (const { id, near } of shuffled(all.map((k) => k.id), `round ${round}`).map((x) => all.find((k) => k.id === x)!)) {
      const about = (model.get(id) ?? []).find((a) => !taken.has(a));
      if (!about) continue;
      taken.add(about);
      const free = (t: string) => t !== id && !uses.get(about)?.has(t);
      const close = shuffled(near.filter(free), about).slice(0, 1);
      const touching = new Set([id, ...near, ...close, ...all.filter((k) => k.near.includes(id)).map((k) => k.id)]);
      const far = shuffled(all.map((k) => k.id).filter((t) => free(t) && !touching.has(t)), about).slice(0, 3 - close.length);
      out.push({ about, technique: id, options: [id, ...close, ...far] });
    }
  return out;
}
