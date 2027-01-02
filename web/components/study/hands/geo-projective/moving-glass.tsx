"use client";

import { Scrub, kept } from "../kit";
import { type Pt } from "../geo-affine/exact";
import { Dot, Name, Path, Plane, nums, outside, type View } from "../geo-affine/plane";
import { desargues } from "./glass";
import "./projective.css";

const own = kept({ g: 10 });
const VIEW: View = { x0: -1.5, y0: -5, w: 17, h: 13, u: 42 };
const NAMES: [string, string, number, number][] = [["O", "O", -14, 22], ["A", "A", -4, 24], ["A2", "A′", 8, 24], ["B", "B", -14, -10], ["B2", "B′", 14, 22], ["C", "C", -8, 24], ["C2", "C′", 4, 26]];

/** The figure of Desargues, while the edge of the glass moves over it. */
export default function MovingGlass() {
  const { g } = own.use();
  const d = desargues(g);
  const at = (k: string): Pt => nums(d.points[k]);
  const all = "P" in d.points;
  const thin = ["a", "b", "c"];
  const out = all ? outside(VIEW, ["P", "Q", "R"].map((k) => ({ name: k, p: at(k) }))) : null;
  const total = Object.values(d.points).length;
  return (
    <>
      <p>
        Another pair of triangles seen from O. Now move the glass: it begins at <Scrub value={g} min={-1} max={14} px={20} label="Where the glass begins" on={(g) => own.set({ g })} />. All lines are drawn again for each place, and the corners move with them.
      </p>
      <Plane view={VIEW} grid={false} square={false} label="Two triangles seen from O, the common points of their sides, and the glass">
        <rect className="geo-glass" x={(g + 1.5) * 42} y={0} width={(15.5 - g) * 42} height={13 * 42} />
        {Object.entries(d.lines).map(([k, l]) => l && k !== "axis" && <Path key={k} view={VIEW} p={d.path(l)} is={thin.includes(k) ? "dash" : "pale"} />)}
        {[["A", "B", "C"], ["A2", "B2", "C2"]].map((t) => (
          <Path key={t[0]} view={VIEW} p={t.map(at)} fill />
        ))}
        {d.lines.axis && <Path view={VIEW} p={d.path(d.lines.axis)} is="other" />}
        {Object.keys(d.points).map((k) => (
          <Dot key={k} view={VIEW} p={at(k)} open={"PQR".includes(k)} r={"PQR".includes(k) ? 7 : 5} />
        ))}
        {NAMES.map(([k, n, dx, dy]) => (
          <Name key={k} view={VIEW} p={at(k)} dx={dx} dy={dy}>{n}</Name>
        ))}
        {all && ["P", "Q", "R"].map((k) => <Name key={k} view={VIEW} p={at(k)}>{k}</Name>)}
      </Plane>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">{d.closes === null ? "Two of the sides are parallel." : d.closes ? "P, Q and R lie on one line." : "P, Q and R do not lie on one line."}</p>
        <p>
          {d.closes === null
            ? "One of the three points is at infinity."
            : d.closes
              ? d.glassy === 0
                ? "No point of the figure is in the glass. So all is as in the usual plane."
                : d.glassy >= total - 1
                  ? "Now nearly everything is in the glass. There the lines are straight as well, only the falling ones are steeper than their names say."
                  : "Here it happens to fit."
              : `The orange line goes through P and Q and misses R. ${d.glassy} of the ${total} points ${d.glassy === 1 ? "is" : "are"} in the glass.`}{" "}
          {out}
        </p>
      </div>
    </>
  );
}
