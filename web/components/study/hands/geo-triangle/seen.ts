import { view, type View } from "../geo-helly/field";
import type { P } from "./plane";

const cut = (x: number) => Math.round(x * 100) / 100;
/** The largest scale, at most `plain`, in which all the points are in a drawing around 0. */
export const fitting = (ps: readonly P[], plain: number) => {
  const [x, y] = [0, 1].map((k) => Math.max(1e-9, ...ps.map((p) => Math.abs(p[k]))));
  return Math.min(plain, Math.floor(Math.min(204 / x, 184 / y) * 10) / 10);
};

/** The view of the other drawings, with rounded places, so that server and browser write the same digits. */
export function seen(s: number, mid: P = [0, 0]): View {
  const v = view(s, [mid[0], mid[1]]);
  const [x, y] = [v.x.bind(v), v.y.bind(v)];
  return { ...v, x: (p) => cut(x(p)), y: (p) => cut(y(p)) };
}
