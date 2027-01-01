"use client";

import { Scrub, kept } from "../kit";
import { q } from "../geo-affine/exact";
import { Rat } from "../geo-affine/plane";
import { cos, sin } from "./moves";
import { SOLIDS, room } from "./solids";
import "./moves.css";

const own = kept({ p: 4, k: 3 });
const NAME = ["", "", "", "triangles", "squares", "pentagons", "hexagons", "polygons with 7 corners", "polygons with 8 corners"];

/** Regular polygons round one point: the gap, and the solid that it asks for. */
export default function AtACorner() {
  const { p, k } = own.use();
  const r = room(p, k);
  const gap = q(360 * p - k * 180 * (p - 2), p);
  const S = 200;
  // the side is chosen so that the widest corner lies on the circle
  const side = (S - 8) * (sin(180 / p) / (p % 2 ? cos(90 / p) : 1));
  const shape = (i: number) => {
    let [x, y, d] = [S, S, -i * r.angle];
    const pts = [`${x} ${y}`];
    for (let j = 1; j < p; j++) {
      x += side * cos(d);
      y += side * sin(d);
      pts.push(`${x.toFixed(2)} ${y.toFixed(2)}`);
      d -= 360 / p;
    }
    return `M${pts.join("L")}Z`;
  };
  const solid = SOLIDS.find((s) => s.p === p && s.q === k);
  return (
    <>
      <p>
        Lay regular polygons with <Scrub value={p} min={3} max={8} px={24} label="Corners of a polygon" on={(p) => own.set({ p })} /> corners round one point, <Scrub value={k} min={3} max={7} px={24} label="Polygons at the point" on={(k) => own.set({ k })} /> of them.
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 400" className="art art--square" role="img" aria-label={`${k} regular polygons with ${p} corners round one point`}>
          {Array.from({ length: k }, (_, i) => (
            <path key={i} className="geo-flag" data-is={(i + 1) * r.angle > 360.001 ? "other" : undefined} d={shape(i)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {r.kind === "gap" ? (
              <>
                A gap of <Rat v={gap} />° is left.
              </>
            ) : r.kind === "floor" ? (
              "No gap is left."
            ) : (
              <>
                There are <Rat v={{ n: -gap.n, d: gap.d }} />° too many.
              </>
            )}
          </p>
          {r.kind === "gap" ? (
            <>
              <p>
                All gaps together are 720°. So a solid with such corners has 720 : {r.gap} = {r.corners} of them.
              </p>
              <p>
                At these corners {k} · {r.corners} = {k * r.corners} corners of {NAME[p]} meet. So there are {r.faces} faces and {r.edges} edges. It is the {solid?.name}.
              </p>
            </>
          ) : r.kind === "floor" ? (
            <p>The gaps cannot add up to 720°, however many corners there are. The {NAME[p]} lie flat and go on for ever: this is a floor.</p>
          ) : (
            <p>The orange ones lie on the others. A surface with such corners alone has a negative sum of gaps, so it is not like a ball.</p>
          )}
        </div>
      </div>
    </>
  );
}
