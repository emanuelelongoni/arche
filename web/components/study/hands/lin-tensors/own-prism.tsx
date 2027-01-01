"use client";

import { useRef } from "react";
import { Choose, kept } from "../kit";
import { Within } from "../lin-det/parts";
import { short } from "../lin-svd/short";
import { Sheet, Tip, to, type P2 } from "../lin-shared/sheet";
import { angles, cut, type P } from "./tables";
import { say } from "./said";
import "./own-prism.css";

const GIVEN: { name: string; c: P2[]; l: P2[] }[] = [
  { name: "across two sides", c: [[-4, -3], [4, -2], [0, 3]], l: [[-3, 1], [4, 2]] },
  { name: "through a corner", c: [[-4, -3], [4, -2], [0, 3]], l: [[-1, -4], [0, 3]] },
  { name: "past it", c: [[-4, -3], [4, -2], [0, 3]], l: [[-4, 2], [-2, 4]] },
];
const own = kept({ c: GIVEN[0].c, l: GIVEN[0].l });
const S = 46;
const deg = (x: number) => `${short(x, 1)}°`;

/** A column with a triangle as its base, seen from above, and an upright cut: the angles of the pieces. */
export default function OwnPrism() {
  const svg = useRef<SVGSVGElement>(null);
  const { c, l } = own.use();
  const area = (c[1][0] - c[0][0]) * (c[2][1] - c[0][1]) - (c[1][1] - c[0][1]) * (c[2][0] - c[0][0]);
  const point = l[0].join() === l[1].join();
  const pieces = !area ? [] : point ? [c.map((at, old) => ({ at: at as P, old }))] : cut(c as P[], l[0] as P, l[1] as P);
  const sums = pieces.map((p) => angles(p.map((x) => x.at)));
  const total = (a: number[]) => a.reduce((x, y) => x + y, 0);
  const corner = pieces.length === 2 ? pieces[0].find((x) => x.old !== null && pieces[1].some((y) => y.old === x.old)) : undefined;
  // On a side the two new angles belong to one place.
  const news = pieces.length === 2 ? pieces[0].flatMap((x, i) => (x.old === null ? [[sums[0][i], sums[1][pieces[1].findIndex((y) => y.old === null && Math.hypot(y.at[0] - x.at[0], y.at[1] - x.at[1]) < 1e-9)]]] : [])) : [];
  const [dx, dy] = [l[1][0] - l[0][0], l[1][1] - l[0][1]];
  const far = (k: number): P2 => [l[0][0] + dx * k, l[0][1] + dy * k];
  return (
    <>
      <p>An upright column, seen from above. Pull the corners of its base, and the plane that cuts it from top to bottom. Or take a cut</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => JSON.stringify([g.c, g.l]) === JSON.stringify([c, l]))} on={(i) => own.set({ c: GIVEN[i].c, l: GIVEN[i].l })} label="A cut to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`A triangle, cut into ${Math.max(1, pieces.length)} piece${pieces.length > 1 ? "s" : ""}`}>
          <Within>
            {pieces.map((p, i) => (
              <path key={i} className={`slice slice-${i}`} d={`M${p.map((x) => to(x.at as P2, S)).join("L")}Z`} />
            ))}
            {!point && <path className="slice__line" d={`M${to(far(-20), S)}L${to(far(20), S)}`} />}
          </Within>
          {pieces.map((p, i) => {
            const m = p.reduce((s, x) => [s[0] + x.at[0] / p.length, s[1] + x.at[1] / p.length], [0, 0]);
            return p.map((x, j) => {
              const [a, b] = [m[0] - x.at[0], m[1] - x.at[1]];
              const k = Math.min(0.8, 0.5 * Math.hypot(a, b)) / (Math.hypot(a, b) || 1);
              const [tx, ty] = to([x.at[0] + a * k, x.at[1] + b * k], S).split(" ");
              return (
                <text key={`${i}${j}`} className="slice__deg" x={tx} y={+ty + 5}>
                  {Math.round(sums[i][j])}
                </text>
              );
            });
          })}
          {l.map((p, i) => (
            <Tip key={i} svg={svg} v={p} s={S} kind="b" name={`${i ? "The second" : "The first"} point of the cut`} on={(v) => own.set({ l: l.map((x, j) => (j === i ? v : x)) })} />
          ))}
          {c.map((p, i) => (
            <Tip key={i} svg={svg} v={p} s={S} kind="a" name={`Corner ${i + 1} of the base`} on={(v) => own.set({ c: c.map((x, j) => (j === i ? v : x)) })} />
          ))}
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "20em" } as React.CSSProperties}>
          {!area ? (
            <p className="big">The three corners lie on one line. This is no solid.</p>
          ) : pieces.length < 2 ? (
            <>
              <p className="big">{point ? "Two points in one place give no plane." : "The plane does not cut the column in two."}</p>
              <p>{say("The three angles at the upright edges add up to 180°. All these edges have the same length *h*, so together they give *h* ⊗ 180° = 0.")}</p>
            </>
          ) : (
            <>
              <p>
                {corner
                  ? say(`At one corner the plane goes along an edge. There the angle is divided, and the two parts add up to the old one.`)
                  : ""}{" "}
                {news.length > 0 && `Where the plane meets ${news.length > 1 ? "the two sides" : "the side"}, new edges arise: ${news.map(([a, b]) => `${deg(a)} + ${deg(b)}`).join(", and ")}, each time 180°.`}
              </p>
              <p>{sums.map((a, i) => `${i ? "In the other piece" : "In one piece"} the angles at the upright edges are together ${deg(total(a))}.`).join(" ")}</p>
              <p className="big">{say("So *D* = 0 for each piece.")}</p>
            </>
          )}
          {area !== 0 && <p>{say("The level edges stand at right angles, and each length *l* occurs above and below: 2*l* ⊗ 90° = *l* ⊗ 180° = 0. So every column of this kind has *D* = 0, like the cube.")}</p>}
        </div>
      </div>
    </>
  );
}
