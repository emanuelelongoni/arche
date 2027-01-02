import { all, inverse, meet, products, same, sorted, type Group } from "./groups.ts";
import { list } from "./said.ts";

// A piece S that contains e is laid in a group: the copy at the place g covers gS.

export const copy = (g: Group, at: number, s: number[]) => products(g, [at], s);
/** What the copies at some places cover together. */
export const covered = (g: Group, laid: number[], s: number[]) => (laid.length ? products(g, laid, s) : []);
/** The places where another copy would meet one of these: laid · S · S⁻¹. */
export const blocked = (g: Group, laid: number[], s: number[]) => (laid.length ? products(g, covered(g, laid, s), s.map((x) => inverse(g, x))) : []);
/** The free places where a copy would clash with the piece laid at e. None of them, exactly if S is a subgroup. */
export const clashes = (g: Group, s: number[]) => blocked(g, [0], s).filter((x) => !s.includes(x));
/** The places that are free and where a whole copy fits. */
export const open = (g: Group, laid: number[], s: number[]) => {
  const no = blocked(g, laid, s);
  return all(g).filter((x) => !no.includes(x));
};
/** One more copy, or the places it would share with those that lie. */
export function lay(g: Group, laid: number[], s: number[], at: number): { laid: number[] } | { shared: number[] } {
  const shared = meet(copy(g, at, s), covered(g, laid, s));
  return shared.length ? { shared } : { laid: [...laid, at] };
}
/** What clashing places lead to, if each one is put into the piece. */
export function grown(g: Group, s: number[]): number[] {
  for (let now = sorted([0, ...s]); ; ) {
    const [next] = clashes(g, now);
    if (next === undefined) return now;
    now = sorted([...now, next]);
  }
}
export const known = (found: number[][], s: number[]) => found.some((f) => same(f, s));
/** Elements in a sentence: "2, 5 and 8", or "2, 5, 8 and 4 more". */
export const named = (g: Group, s: number[], most = 12) => (s.length > most ? `${list(g, s.slice(0, most - 1), most)} and ${s.length - most + 1} more` : s.length < 2 ? list(g, s) : `${list(g, s.slice(0, -1), most)} and ${g.names[s.at(-1)!]}`);
/** How many different copies a piece has, if it is laid at each of these places. */
export const different = (g: Group, s: number[], places = all(g)) => new Set(places.map((x) => copy(g, x, s).join())).size;
