// The same run told by the clock and told by the way: a steady run of two kilometres with rests at lamp posts.

/** Seconds for a kilometre, and for each lamp post, at every quarter of a kilometre from the start to the finish, how long she rests there. */
export interface Told {
  pace: number;
  rests: number[];
}
export const posts = Array.from({ length: 9 }, (_, i) => i / 4);
/** When she arrives at x. */
export const arrival = ({ pace, rests }: Told, x: number) => pace * x + rests.reduce((s, r, i) => s + (posts[i] < x - 1e-9 ? r : 0), 0);
export const whole = (o: Told) => o.pace * 2 + o.rests.reduce((s, r) => s + r, 0);
/** Where she is at the time t. */
export function place(o: Told, t: number): number {
  for (let i = 0; i < posts.length; i++) {
    const a = arrival(o, posts[i]);
    if (t <= a) return i ? posts[i] - (a - t) / o.pace : 0;
    if (t <= a + o.rests[i]) return posts[i];
  }
  return 2;
}
/** The corners of the first story, as pairs of time and place. */
export const corners = (o: Told): [number, number][] =>
  posts.flatMap((x, i): [number, number][] => {
    const a = arrival(o, x);
    return o.rests[i] ? [[a, x], [a + o.rests[i], x]] : [[a, x]];
  });
