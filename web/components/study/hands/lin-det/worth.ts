// Areas in which the two kinds of parallelograms have a worth of their own: an upper box of height 1 is worth 1, a lower one `low`.
import { area, plus, type P2 } from "./areas.ts";

/** What a parallelogram is worth whose box ends at this height. */
export const worth = (height: number, low: number) => (height >= 0 ? height : low * -height) || 0;
/** How much the worths for two heights together exceed the worth of their sum. */
export const excess = (h: number, k: number, low: number) => worth(h, low) + worth(k, low) - worth(h + k, low);

/** For each side of a closed path, from one corner to the next: ad − bc for the two corners, seen from `post`. */
export const sweeps = (corners: P2[], post: P2) => corners.map((p, i) => area(plus(p, post, -1), plus(corners[(i + 1) % corners.length], post, -1)));
/** The sum of what the sides are worth, seen from `post`. */
export const round = (corners: P2[], post: P2, low: number) => sweeps(corners, post).reduce((t, x) => t + worth(x, low), 0);
