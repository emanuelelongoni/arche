import type { View } from "../geo-affine/plane";
import { X, Y } from "../geo-affine/plane";
import { act, type Move, type Pt } from "./moves";
import "./moves.css";

/** A flag whose foot is at (0, 0); it shows a turn, and also whether the plane was turned over. */
const FLAG: Pt[] = [[0, 0], [0, 2.4], [1.5, 1.8], [0, 1.2]];
export const Flag = ({ view, f, is, at = [0, 0] }: { view: View; f: Move; is?: "pale" | "other"; at?: Pt }) => (
  <path
    className="geo-flag"
    data-is={is}
    d={
      "M" +
      FLAG.map((p) => act(f, [p[0] + at[0], p[1] + at[1]]))
        .map(([x, y]) => `${X(view, x)} ${Y(view, y)}`)
        .join("L") +
      "Z"
    }
  />
);
