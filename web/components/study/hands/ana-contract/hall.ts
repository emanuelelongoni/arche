// Chairs on a line, a person on each, and the chair to which each of them goes.

export interface Hall {
  chairs: number[];
  /** Person i goes to the chair with the number to[i]. */
  to: number[];
}
/** Two people who are not closer than before, or null. */
export function apart({ chairs, to }: Hall): [number, number] | null {
  for (let i = 0; i < chairs.length; i++)
    for (let j = i + 1; j < chairs.length; j++) if (Math.abs(chairs[to[i]] - chairs[to[j]]) >= chairs[j] - chairs[i]) return [i, j];
  return null;
}
export const move = ({ chairs, to }: Hall, i: number) => Math.abs(chairs[to[i]] - chairs[i]);
export const stay = (h: Hall) => h.chairs.flatMap((_, i) => (h.to[i] === i ? [i] : []));
