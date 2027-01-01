"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { forces, iso, verdict, way, type V3 } from "./wedge";
import "./wedge.css";

const SAY = {
  one: ["One force does it.", "The two lines meet, perhaps at infinity, or they are the same line."],
  two: ["No single force does it.", "The two lines are skew."],
  couple: ["A couple.", "The forces cancel, and the body only turns."],
  nothing: ["No effect.", "The two forces cancel."],
};

const list = (v: number[]) => `(${v.map(signed).join(", ")})`;

/** Two forces in space. One of them stays, the other can be lifted and turned. */
export default function Forces() {
  const [G, put] = useState<V3>([1, 2, 0]);
  const [h, lift] = useState(0);
  const { F, M, dot } = forces(G, h);
  const none = G.every((x) => x === 0);
  const [big, small] = SAY[verdict(G, h)];
  const P = (x: number, y: number, z: number) => iso(x, y, z, 18);
  const arrow = (a: V3, d: V3, k: string) => {
    const [x, y] = P(a[0] + d[0], a[1] + d[1], a[2] + d[2]);
    return <><path className={k} d={way([P(...a), [x, y]])} /><circle cx={x} cy={y} r={4.5} className={k === "l" ? "a" : "b"} /></>;
  };
  const far = (a: V3, d: V3) => way([P(a[0] - 3 * d[0], a[1] - 3 * d[1], a[2] - 3 * d[2]), P(a[0] + 3 * d[0], a[1] + 3 * d[1], a[2] + 3 * d[2])]);
  return (
    <>
      <p>
        The first force is (1, 0, 0) and pulls at the origin. The second one is ({G.map((g, i) => <span key={i}>{i > 0 && ", "}<Scrub value={g} min={-2} max={2} label={`Coordinate ${i + 1} of the second force`} on={(n) => put(G.map((o, j) => (j === i ? n : o)) as V3)} /></span>)}) and pulls at (0, 0, <Scrub value={h} min={-2} max={2} label="The height at which the second force pulls" on={lift} />).
      </p>
      <div className="duo">
        <svg viewBox="-120 -110 240 220" className="lw" style={{ maxWidth: 380 }} role="img" aria-label={none ? "One force through the origin and the line along which it pulls" : "Two arrows in space and the lines along which they pull"}>
          <path className="g" d={way([P(-3, -3, 0), P(3, -3, 0), P(3, 3, 0), P(-3, 3, 0)], true)} />
          <path className="g" d={way([P(0, 0, 0), P(0, 0, h)])} />
          <path className="f" d={far([0, 0, 0], [1, 0, 0])} />
          {!none && <path className="f" d={far([0, 0, h], G.map((g) => g * 0.7) as V3)} />}
          {arrow([0, 0, 0], [1, 0, 0], "l")}
          {!none && arrow([0, 0, h], G, "o")}
          <circle cx={P(0, 0, h)[0]} cy={P(0, 0, h)[1]} r={3} className="n" />
        </svg>
        <div className="duo__say" aria-live="polite">
          <p>Total force <i>F</i> = {list(F)}</p>
          <p>Total moment <i>M</i> = {list(M)}</p>
          <p><i>F</i> · <i>M</i> = {signed(dot)}</p>
          <p className="big">{none ? "Only one force." : big}</p>
          {!none && <p>{small}</p>}
        </div>
      </div>
    </>
  );
}
