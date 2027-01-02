"use client";

import { useRef } from "react";
import { Grip } from "../kit";
import { gcd } from "../numbers";
import { ALL, LAMPS, LEFT, NAMES, PARTS, SIDE, TOP, WAYS, at, colour, nearestLight, placed, step, type Light } from "./lights";
import { mine } from "./mine";
import "./between.css";

const name = (left: readonly number[]) => ["D", ...left.map((i) => NAMES[i])].join(" ") + " | " + ([0, 1, 2].filter((i) => !left.includes(i)).map((i) => NAMES[i]).join(" ") || "–");
const d = (p: [number, number][]) => "M" + p.map((q) => q.join(" ")).join("L");
const far = (a: Light, b: Light) => {
  const [[x, y], [u, v]] = [at(a), at(b)];
  return d([[x - 9 * (u - x), y - 9 * (v - y)], [x + 9 * (u - x), y + 9 * (v - y)]].map(([p, q]) => [p, Number(q.toFixed(2))]));
};

/** What the equation says about who lies between whom. */
function says({ left, right, off }: ReturnType<typeof placed>) {
  const [l, r] = [left.map((i) => NAMES[i]), right.map((i) => NAMES[i])];
  if (!l.length) return r.length === 3 ? "D is a mixture of A, B and C. It lies in their triangle." : r.length === 2 ? `D is a mixture of ${r[0]} and ${r[1]}. It lies between them, and ${NAMES[off[0]]} is off.` : `D is the light ${r[0]} itself.`;
  if (r.length === 2) return `A mixture of D and ${l[0]} is also a mixture of ${r[0]} and ${r[1]}. So two segments cross.`;
  return l.length === 2 ? `${r[0]} is a mixture of D, ${l[0]} and ${l[1]}. It lies in their triangle.` : `${r[0]} is a mixture of D and ${l[0]}. It lies between them, and ${NAMES[off[0]]} is off.`;
}

/** The light D on the map of all colours, to pull: how the three lamps must then be placed, and the ways that were met. */
export default function ColourMap() {
  const svg = useRef<SVGSVGElement>(null);
  const own = mine.use();
  const now = placed(own.d);
  const way = now.off.length ? null : String(now.left);
  const seen = way !== null && !own.seen.includes(way) ? [...own.seen, way] : own.seen;
  const put = (l: Light) => String(l) !== String(own.d) && mine.set({ d: l, seen });
  const g = now.n.reduce(gcd, PARTS);
  const term = (n: number, s: string) => (n / g === 1 ? s : `${n / g} ${s}`);
  const [x, y] = at(own.d);
  const wide = 2 * LEFT + 10 * SIDE;
  const tall = at([10, 0, 0])[1] + 30;
  const L = [own.d, ...now.left.map((i) => LAMPS[i])].map(at);
  const R = now.right.map((i) => LAMPS[i]).map(at);
  return (
    <>
      <p>Each dot is a colour with whole tenths. Pull D over the map, and see where the lamps have to stand.</p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${wide} ${tall}`} className="art" role="group" aria-label="The map of the colours, with the lamps A, B and C and the light D">
          <svg width={wide} height={tall} aria-hidden="true">
            {[[0, 1], [1, 2], [0, 2]].map(([i, j]) => <path key={`${i}${j}`} className="axis" d={far(LAMPS[i], LAMPS[j])} />)}
          </svg>
          {ALL.map((l) => <circle key={String(l)} cx={at(l)[0]} cy={at(l)[1]} r={7} style={{ fill: colour(l) }} />)}
          {[L, R].map((p, i) => p.length > 1 && <path key={i} className={p.length > 2 ? "geo-tri" : "geo-join"} d={d(p) + (p.length > 2 ? "Z" : "")} />)}
          {LAMPS.map((l, i) => (
            <g key={i}>
              <circle cx={at(l)[0]} cy={at(l)[1]} r={9} className="geo-lamp" style={{ fill: colour(l) }} />
              <text className="geo-tag" x={at(l)[0] + [-19, 0, 19][i]} y={at(l)[1] + [22, -17, 22][i]}>{NAMES[i]}</text>
            </g>
          ))}
          <text className="geo-tag" x={x + (x > wide - 60 ? -22 : 22)} y={y - 9 < TOP ? y + 8 : y - 9}>D</text>
          <Grip svg={svg} x={x} y={y} now={own.d[1]} min={0} max={10} says={`red ${own.d[0]}, green ${own.d[1]}, blue ${own.d[2]}`} kind="b" label="The light D" move={(u, v) => put(nearestLight(u, v))} nudge={(s, upright) => put(step(own.d, s, upright))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "19em" } as React.CSSProperties}>
          <p>
            <i>D</i> = ({own.d.join(", ")})
          </p>
          <p className="big" data-sum="">
            {[term(PARTS, "D"), ...now.left.map((i) => term(-now.n[i], NAMES[i]))].join(" + ")} = {now.right.map((i) => term(now.n[i], NAMES[i])).join(" + ")}
          </p>
          <p>{says(now)}</p>
          <div className="geo-ways">
            {WAYS.map((w) => (
              <span key={name(w)} data-on={seen.includes(String(w)) || undefined} data-now={String(w) === way || undefined}>
                {name(w)}
              </span>
            ))}
          </div>
          <p>{`You have met ${seen.length} of the 8 ways to place three lamps that all shine.`}</p>
        </div>
      </div>
    </>
  );
}
