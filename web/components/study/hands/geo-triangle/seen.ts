import { view, type View } from "../geo-helly/field";
import type { P } from "./plane";

const cut = (x: number) => Math.round(x * 100) / 100;
/** The view of the other drawings, with rounded places, so that server and browser write the same digits. */
export function seen(s: number, mid: P = [0, 0]): View {
  const v = view(s, [mid[0], mid[1]]);
  const [x, y] = [v.x.bind(v), v.y.bind(v)];
  return { ...v, x: (p) => cut(x(p)), y: (p) => cut(y(p)) };
}
