"use client";

import { useMemo, useState } from "react";
import { Choose, Scrub } from "../kit";
import { sum, tiles, total } from "./orders.ts";
import "./mirrors.css";

const SETS = [[2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 4, 4], [3, 3, 3], [2, 3, 6], [2, 3, 7], [3, 3, 4]];

/** Three mirrors whose products have prescribed orders. The rooms are drawn on the sphere, in the plane or in the disc. */
export default function Orders() {
  const [o, set] = useState([2, 3, 4]);
  const [p, q, r] = o;
  const s = sum(p, q, r);
  const [view, list] = useMemo(() => {
    const all = tiles(p, q, r, s > 0 ? 400 : 700);
    return [s > 0 ? 3.2 : s < 0 ? 1.03 : 4.2, all];
  }, [p, q, r, s]);
  const d = (k: number) => list.filter((t) => t.word.length % 2 === k && t.edge.every(([x, y]) => Math.hypot(x, y) < 60)).map((t) => `M${t.edge.map((e) => e.map((v) => v.toFixed(3)).join(" ")).join("L")}Z`).join("");
  const at = SETS.findIndex((x) => x.join() === [...o].sort((a, b) => a - b).join());
  const deg = 180 / p + 180 / q + 180 / r;
  return (
    <>
      <Choose names={SETS.map((x) => x.join(", "))} at={at} on={(i) => set(SETS[i])} label="The three orders" />
      <div className="duo">
        <svg viewBox={`${-view} ${-view} ${2 * view} ${2 * view}`} className="art art--square rooms3" role="img" aria-label={`Rooms between mirrors with the orders ${p}, ${q}, ${r}`}>
          {s < 0 && <circle className="rooms3__rim" r={1} />}
          <path className="rooms3__even" d={d(0)} />
          <path className="rooms3__odd" d={d(1)} />
          <path className="rooms3__home" d={`M${list[0].edge.map((e) => e.map((v) => v.toFixed(3)).join(" ")).join("L")}Z`} />
        </svg>
        <div>
          <p>
            The orders are{" "}
            {o.map((v, i) => (
              <span key={i}>{i === 1 ? ", " : i === 2 ? " and " : ""}<Scrub value={v} min={2} max={9} label={`Order ${i + 1}`} on={(x) => set(o.map((y, j) => (j === i ? x : y)))} /></span>
            ))}.
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            <p>The angles add up to {Number.isInteger(deg) ? `${deg}°` : `about ${deg.toFixed(1)}°`}.</p>
            {s > 0 ? <p>This is more than 180°. The triangle lies on a sphere, which is drawn flat here, and <b>{total(p, q, r)}</b> rooms fill the sphere. The group is finite.</p>
              : s === 0 ? <p>This is 180°. The triangle lies in the plane, and the rooms never end. The group is infinite.</p>
              : <p>This is less than 180°. The triangle lies in the hyperbolic plane, which is drawn as a disc here. All rooms of the same shade have the same size there. They never end, and the group is infinite.</p>}
          </div>
        </div>
      </div>
    </>
  );
}
