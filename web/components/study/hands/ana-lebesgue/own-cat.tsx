"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { longest, send, singular, unit, type Map2, type Vec } from "../lin-svd/plane";
import { CAT, area } from "./shapes";
import "./own-cat.css";

const GIVEN: { name: string; m: Map2 }[] = [
  { name: "a stretch and a push", m: { a: 1.4, b: 0.6, c: -0.3, d: 0.9 } },
  { name: "the push of the stack", m: { a: 1, b: 1, c: 0, d: 1 } },
  { name: "a mirror", m: { a: -1, b: 0, c: 0, d: 1 } },
  { name: "all onto one line", m: { a: 1, b: 0.5, c: 1, d: 0.5 } },
];
/** The reader's own map: where it sends (1, 0) and (0, 1). */
const own = kept(GIVEN[0].m);
const S = 78;
const [CX, CY] = [230, 200];
const P = ([x, y]: Vec) => `${(CX + x * S).toFixed(1)} ${(CY - y * S).toFixed(1)}`;
const poly = (p: Vec[]) => `M${p.map(P).join("L")}Z`;
const SQUARE: Vec[] = [[0, 0], [1, 0], [1, 1], [0, 1]];
const DISC = Array.from({ length: 180 }, (_, i) => unit(i * 2));

/** The reader's own linear map: the areas of a square, a cat and a disc under it (`factor`), and the disc with its half axes (`ball`). */
export default function OwnCat({ show = "factor" }: { show?: "factor" | "ball" }) {
  const m = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const det = m.a * m.d - m.b * m.c;
  const flat = Math.abs(det) < 1e-9;
  const [s1, s2] = singular(m);
  const corner = (one: "a" | "b", two: "c" | "d") => {
    const set = (p: number, q: number) => own.set({ [one]: clamp(Math.round(p * 10) / 10, -1.8, 1.8), [two]: clamp(Math.round(q * 10) / 10, -1.8, 1.8) });
    return {
      x: CX + m[one] * S,
      y: CY - m[two] * S,
      now: m[one],
      says: `${dec(m[one], 1)} and ${dec(m[two], 1)}`,
      move: (px: number, py: number) => set((px - CX) / S, (CY - py) / S),
      nudge: (d: number, upright: boolean) => (upright ? set(m[one], m[two] + d / 10) : set(m[one] + d / 10, m[two])),
    };
  };
  const drawing = (f: (v: Vec) => Vec) =>
    show === "factor" ? (
      <>
        <path className="tile" d={poly(SQUARE.map(f))} />
        <path className="cat" d={poly(CAT.map(f))} />
      </>
    ) : (
      <path className="tile" d={poly(DISC.map(f))} />
    );
  const first = longest(m);
  const axes = [unit(first), unit(first + 90)];
  const rows = [
    ["the square", 1, Math.abs(det)],
    ["the cat", area(CAT), area(CAT.map((v) => send(m, v)))],
    ["the unit disc", Math.PI, Math.PI * Math.abs(det)],
  ] as const;
  return (
    <>
      <p>{show === "factor" ? "Make your own linear map. Pull the two points in the second picture: they say where it sends (1, 0) and (0, 1)." : "This is still your map, now with the unit disc. You may change it here as well."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => (Object.keys(g.m) as (keyof Map2)[]).every((k) => g.m[k] === m[k]))} on={(i) => own.set(GIVEN[i].m)} label="A map to begin with" />
      <div className="duo duo--even">
        <svg viewBox="0 0 460 400" className="art art--square" role="img" aria-label="Before">
          <path className="guide" d={`M20 ${CY}H440M${CX} 20V370`} />
          {drawing((v) => v)}
          {show === "ball" && axes.map((v, i) => <path key={i} className="goal" d={`M${CX} ${CY}L${P(v)}`} />)}
          <text x={CX} y={394}>
            before
          </text>
        </svg>
        <svg ref={svg} viewBox="0 0 460 400" className="art art--square" role="group" aria-label="After">
          <path className="guide" d={`M20 ${CY}H440M${CX} 20V370`} />
          {drawing((v) => send(m, v))}
          {show === "ball" && axes.map((v, i) => <path key={i} className="goal" d={`M${CX} ${CY}L${P(send(m, v))}`} />)}
          <Grip svg={svg} {...corner("a", "c")} kind="a" label="The image of (1, 0)" />
          <Grip svg={svg} {...corner("b", "d")} kind="b" label="The image of (0, 1)" />
          <text x={CX} y={394}>
            after
          </text>
        </svg>
      </div>
      {show === "factor" ? (
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em", "--say-narrow": "18.5em" } as React.CSSProperties}>
          <table className="areas">
            <tbody>
              <tr>
                <th>the area of</th>
                <th>before</th>
                <th>after</th>
                <th>times</th>
              </tr>
              {rows.map(([name, before, after]) => (
                <tr key={name}>
                  <td>{name}</td>
                  <td>{dec(before)}</td>
                  <td>{dec(after)}</td>
                  <td>{dec(after / before)}</td>
                </tr>
              ))}
            </tbody>
          </table>
          <p className="big">{flat ? "Your map sends the whole plane into a line, and all areas become 0." : `Your map multiplies every area by ${dec(Math.abs(det))}.`}</p>
          <p>{flat ? "It has no inverse, so one cannot come back from the images to the sets." : det < 0 ? "The cat has been turned over like a glove. The areas do not notice this." : Math.abs(det - 1) < 1e-9 ? "So it keeps the area of the cat, although the cat may be hard to recognise." : "The cat is bent out of shape, and the square is slanted. The factor is the same for both, and for every dust."}</p>
        </div>
      ) : (
        <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em", "--say-narrow": "10.5em" } as React.CSSProperties}>
          <p className="big">
            The half axes are {dec(s1)} and {dec(s2)}, and their product is {dec(Math.abs(det))}.
          </p>
          <p>
            {flat
              ? "One half axis is 0. The image of the disc is a segment, or a single point."
              : Math.abs(s1 - s2) < 1e-6
                ? `The image of the disc is a disc again. ${Math.abs(s1 - 1) < 1e-6 ? "Your map keeps all lengths, so it keeps all areas." : "Your map stretches all lengths by the same factor, and turns or reflects."}`
                : "In the first picture you see the two directions, at a right angle, that become the half axes. The rest of the map only turns or reflects, and this changes no area."}
          </p>
        </div>
      )}
    </>
  );
}
