"use client";

import { useRef } from "react";
import { Grip, kept } from "../kit";
import { Within, say } from "../lin-det/parts";
import { Whole } from "../lin-nearest/parts";
import { CX, CY, Sheet, to, type P2 } from "../lin-shared/sheet";
import { unit } from "../lin-svd/plane";
import "./two-mirrors.css";

/** Two mirrors by their angles, in whole degrees. */
const own = kept({ m: 20, n: 65 });
const S = 48;
const FLAG: P2[] = [[2.2, -0.9], [2.2, 0.6], [3.2, 0.6], [2.2, 0.1]];
const mirror = (deg: number) => ([x, y]: P2): P2 => {
  const [c, s] = unit(2 * deg);
  return [c * x + s * y, s * x - c * y];
};
const path = (p: P2[]) => `M${p.map((x) => to(x, S)).join("L")}`;

/** A figure reflected in two mirrors of the reader's own, one after the other. */
export default function TwoMirrors() {
  const svg = useRef<SVGSVGElement>(null);
  const { m, n } = own.use();
  const [one, two] = [mirror(m), mirror(n)];
  const by = (((2 * (n - m)) % 360) + 360) % 360;
  const deg = by > 180 ? 360 - by : by;
  const grip = (which: "m" | "n") => {
    const at = which === "m" ? m : n;
    const [x, y] = unit(at);
    const set = (t: number) => own.set({ [which]: ((Math.round(t) % 360) + 360) % 360 });
    return { x: CX + x * 4 * S, y: CY - y * 4 * S, now: at, min: 0, max: 359, says: `${at} degrees`, move: (px: number, py: number) => set((Math.atan2(CY - py, px - CX) * 180) / Math.PI), nudge: (d: number) => set(at + d) };
  };
  return (
    <>
      <p>Turn the two mirrors. The flag is reflected in the first one, and then its image in the second one.</p>
      <div className="duo">
        <Sheet svg={svg} s={S} label={`Mirrors at ${m} and ${n} degrees, and a flag with its two images`}>
          <Within>
            <Whole d={unit(m) as P2} s={S} kind="own-line" />
            <Whole d={unit(n) as P2} s={S} kind="perp-line" />
            <path className="flag" d={path(FLAG)} />
            <path className="flag flag-1" d={path(FLAG.map(one))} />
            <path className="flag flag-2" d={path(FLAG.map(one).map(two))} />
          </Within>
          <Grip svg={svg} kind="a" label="The first mirror" {...grip("m")} />
          <Grip svg={svg} kind="b" label="The second mirror" {...grip("n")} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{deg === 0 ? "Everything is back in its place." : `Together: a turn by ${deg}°${deg === 180 ? "" : by > 180 ? " to the right" : " to the left"}.`}</p>
          <p>
            {deg === 0
              ? "The two mirrors are the same line, and a reflection undoes itself."
              : say(`The first image is a mirror image of the flag, with the determinant −1. The second one is again like the flag itself: (−1) · (−1) = 1. From the first mirror to the second it is ${(((n - m) % 180) + 180) % 180}° to the left, and the turn is twice as large: ${by}° to the left${by > 180 ? `, or ${deg}° to the right` : ""}.`)}
          </p>
          <p>{deg && deg !== 180 ? "Exchange the two mirrors, and the turn goes the other way." : deg ? "The mirrors are perpendicular. Then their order does not matter." : ""}</p>
        </div>
      </div>
    </>
  );
}
