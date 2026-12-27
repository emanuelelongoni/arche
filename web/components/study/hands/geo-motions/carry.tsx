"use client";

import { Fragment, useRef, useState, type CSSProperties, type ReactNode } from "react";
import { Choose, Grip, Mixed, signed } from "../kit";
import { clamp, dec } from "../numbers";
import { far, onLines, pairs, triangles, twice, type Kinds, type Point } from "./figures";
import "./carry.css";

const [W, H, S] = [11, 9, 40]; // points 0 … 10 and 0 … 8
const px = ([x, y]: Point) => [(x + 0.5) * S, (H - 0.5 - y) * S];
const on = (p: Point, q: Point, t: number): Point => [p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])];
const inside = ([x, y]: Point) => x >= 0 && x <= W - 1 && y >= 0 && y <= H - 1;
/** A length or a factor in words, with "about" if two decimals do not give it exactly. */
const about = (v: number) => (Math.abs(v * 100 - Math.round(v * 100)) < 1e-9 ? dec(v) : `about ${dec(v)}`);
const NAMES = ["two points", "three on a line", "a triangle"];
/** The figure on the left, for each of the three sorts, and where the reader's begins. */
const LEFT: Point[][] = [[[2, 2], [6, 5]], [[2, 1], [6, 4]], [[2, 2], [6, 2], [2, 5]]];
const T = 0.5;
const FIRST: Point[][] = [[[2, 6], [8, 3]], [[1, 6], [7, 4]], [[2, 1], [8, 2], [4, 7]]];

/** Where the name of a point stands: above it, or at a triangle on the outer side. */
function away(pts: Point[], i: number): Point {
  if (pts.length < 3 || !twice(pts)) return [0, -18];
  const [x, y] = [0, 1].map((k) => 3 * pts[i][k] - pts[0][k] - pts[1][k] - pts[2][k]);
  const n = Math.hypot(x, y);
  return [Math.round((26 * x) / n), Math.round((-26 * y) / n) + 7];
}

const PAD = 24; // room around the paper, for the handle of R′
const VIEW = `${-PAD} ${-PAD} ${W * S + 2 * PAD} ${H * S + 2 * PAD}`;
/** The handle of a point of the line PQ stands beside the line, so that it never covers P or Q: below it if there is room. */
function beside(p: Point, q: Point, r: Point) {
  const [x, y] = px(r);
  const k = 44 / Math.sqrt(far(p, q));
  const [u, v] = [(q[1] - p[1]) * k, (q[0] - p[0]) * k];
  const room = ([a, b]: number[]) => Math.min(a, W * S - a, b, H * S - b) >= 10 - PAD;
  const [a, b] = [1, -1].map((m) => [x + m * u, y + m * v]).sort((m, n) => n[1] - m[1]);
  const [hx, hy] = room(a) ? a : b;
  const side = hx < x - 1 ? -1 : 1;
  const free = hx + 34 * side > -10 && hx + 34 * side < W * S + 10;
  return { x: hx, y: hy, under: hy < y - 1, name: hx + 34 * (free ? side : -side) };
}

const Paper = ({ pts, labels, mine, under }: { pts: Point[]; labels: string[]; mine?: boolean; under?: boolean }) => (
  <>
    <g className="gridpts">
      {Array.from({ length: W * H }, (_, i) => (
        <circle key={i} cx={px([i % W, 0])[0]} cy={px([0, Math.floor(i / W)])[1]} r={1.8} />
      ))}
    </g>
    <path className={`sheet-shape${mine ? " sheet-shape--on" : ""}`} d={`M${pts.map((p) => px(p).join(" ")).join("L")}${labels.length === 3 ? "Z" : ""}`} />
    {pts.map((p, i) => (
      <g key={i}>
        {!mine && <circle cx={px(p)[0]} cy={px(p)[1]} r={7} className="dot-a" />}
        <text className="cap" x={px(p)[0] + away(pts, i)[0]} y={px(p)[1] + (under ? 32 : away(pts, i)[1])}>
          {labels[i]}
        </text>
      </g>
    ))}
  </>
);

/** Two figures, and which of three groups can carry the first to the second. */
export default function Carry() {
  const [sort, choose] = useState(0);
  const [mine, set] = useState(FIRST);
  const [t, slide] = useState(T);
  const svg = useRef<SVGSVGElement>(null);
  const line = sort === 1;
  const [f, g] = [LEFT[sort], mine[sort]];
  const full = (h: Point[], u: number) => (line ? [...h, on(h[0], h[1], u)] : h);
  const put = (i: number, p: number, q: number) => {
    const to: Point = [clamp(Math.round(p), 0, W - 1), clamp(Math.round(q), 0, H - 1)];
    const next = g.map((v, k) => (k === i ? to : v));
    if (next.some((v, k) => k !== i && far(v, to) === 0) || (line && !inside(on(next[0], next[1], t)))) return;
    set(mine.map((h, k) => (k === sort ? next : h)));
  };
  const along = (u: number) => {
    const v = Math.round(u * 4) / 4;
    if (inside(on(g[0], g[1], v))) slide(v);
  };
  const free = (x: number, y: number): Point => [x / S - 0.5, H - 0.5 - y / S];
  const kinds: Kinds = sort === 0 ? pairs(f, g) : line ? onLines(f, T, g, t) : triangles(f, g);
  const [d, e] = [Math.sqrt(far(f[0], f[1])), Math.sqrt(far(g[0], g[1]))];
  const lengths = far(f[0], f[1]) === far(g[0], g[1]) ? `Both distances are ${about(d)}.` : `The distance of P and Q is ${about(d)}, and that of P′ and Q′ is ${about(e)}.`;
  const r = on(g[0], g[1], t);
  const hold = beside(g[0], g[1], r);
  const stops = line ? Array.from({ length: 8 * W + 1 }, (_, i) => i / 4 - W).filter((u) => inside(on(g[0], g[1], u))) : [0];
  const flat = sort === 2 && !twice(g);
  const ts = (
    <>
      Here <i>t</i> = <Mixed v={T} />, there <i>t</i> = <Mixed v={t} />.
    </>
  );
  const no = "No map of the three kinds can lay a triangle flat on a line.";
  const why: [string, boolean, ReactNode][] = [
    [
      "keep distances",
      kinds.distances,
      flat ? no : sort === 2 ? (kinds.distances ? "All three sides have their old lengths." : "Some side has another length.") : line && t !== T ? ts : lengths,
    ],
    [
      "keep shapes",
      kinds.shapes,
      flat ? "" : sort === 2 ? (kinds.shapes ? `Every side is ${about(e / d)} times as long.` : "The sides have not all changed by the same factor.") : line && t !== T ? ts : `Shift, turn, and multiply by ${about(e / d)}.`,
    ],
    ["affine", kinds.affine, flat ? "" : sort === 2 ? "Three points decide: there is exactly one such map." : line && t !== T ? ts : line ? "P goes to P′ and Q to Q′, and then R has no choice." : "Every pair goes to every pair."],
  ];
  const yes = why.filter((w) => w[1]).length;
  return (
    <>
      <p>The figure on the left is given. Drag the points on the right. Which maps carry the left figure to yours?</p>
      <Choose names={NAMES} at={sort} on={choose} label="The sort of figure" />
      <div className="duo duo--even">
        <svg viewBox={VIEW} className="art art--square" role="img" aria-label="The given figure">
          <Paper pts={full(f, T)} labels={["P", "Q", "R"].slice(0, sort ? 3 : 2)} />
        </svg>
        <svg ref={svg} viewBox={VIEW} className="art art--square" role="group" aria-label="Your figure">
          <Paper pts={full(g, t)} labels={line ? ["P′", "Q′", ""] : ["P′", "Q′", "R′"].slice(0, sort ? 3 : 2)} mine under={line && hold.under} />
          {line && (
            <>
              <path className="guide" d={`M${px(r).join(" ")}L${hold.x} ${hold.y}`} />
              <text className="cap" x={hold.name} y={hold.y + 6}>
                R′
              </text>
            </>
          )}
          {g.map((p, i) => (
            <Grip key={i} svg={svg} x={px(p)[0]} y={px(p)[1]} now={p[0]} min={0} max={W - 1} says={`${p[0]}, ${p[1]}`} kind="b" label={["P′", "Q′", "R′"][i]} move={(x, y) => put(i, ...free(x, y))} nudge={(k, up) => (up ? put(i, p[0], p[1] + k) : put(i, p[0] + k, p[1]))} />
          ))}
          {line && <circle cx={px(r)[0]} cy={px(r)[1]} r={5} className="dot-a" pointerEvents="none" />}
          {line && (
            <Grip
              svg={svg}
              x={hold.x}
              y={hold.y}
              now={t}
              says={`t = ${signed(t)}`}
              min={Math.min(...stops)}
              max={Math.max(...stops)}
              kind="a"
              label="R′ on the line"
              move={(x, y) => {
                const p = free(x, y);
                along(((p[0] - g[0][0]) * (g[1][0] - g[0][0]) + (p[1] - g[0][1]) * (g[1][1] - g[0][1])) / far(g[0], g[1]));
              }}
              nudge={(k) => along(t + k / 4)}
            />
          )}
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11.5em" } as CSSProperties}>
        <p className="big">
          {yes === 3 ? "Even a map that keeps distances does it." : yes === 2 ? (sort === 2 ? "The shape is the same, but not the size." : "A map that keeps shapes does it, with a factor.") : yes === 1 ? "Only an affine map does it." : flat ? "Your three points lie on one line. Nothing does it." : "None of them does it, for t is kept by all of them."}
        </p>
        <dl className="kinds">
          {why.map(([name, ok, because]) => (
            <Fragment key={name}>
              <dt>{name}</dt>
              <dd>{ok ? "yes" : "no"}</dd>
              <dd>{because}</dd>
            </Fragment>
          ))}
        </dl>
      </div>
    </>
  );
}
