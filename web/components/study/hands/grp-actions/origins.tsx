"use client";

import { useRef, useState, type ReactNode } from "react";
import { Choose, Grip, Scrub, kept, signed } from "../kit";
import { clamp, dec } from "../numbers";
import { type Point, shown, total, triple } from "./weights";
import "./origins.css";

const [W, H] = [520, 400];
const own = kept<{ ps: Point[] }>({ ps: [[170, 150], [340, 130], [290, 250]] });
const GIVEN = [
  { name: "the midpoint of A and B", w: [0.5, 0.5, 0] },
  { name: "A + B", w: [1, 1, 0] },
  { name: "A + B − C", w: [1, 1, -1] },
  { name: "B − A", w: [-1, 1, 0] },
];
const inPicture = (x: number, y: number): Point => [Math.round(clamp(x, 14, W - 14)), Math.round(clamp(y, 24, H - 12))];
const away = ([x, y]: Point) => x < 0 || y < 0 || x > W || y > H;
const LETTERS = "ABC";

function Drawing({ children, corner, hold, svg }: { children: ReactNode; corner?: ReactNode; hold: (i: number, p: Point) => void; svg: React.RefObject<SVGSVGElement | null> }) {
  const { ps } = own.use();
  return (
    <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square origins" style={{ overflow: "hidden" }}>
      {corner}
      {ps.map(([x, y], i) => (
        <Grip key={i} svg={svg} x={x} y={y} now={x} says={`${x} across, ${y} down`} kind="a" label={`The point ${LETTERS[i]}`} move={(a, b) => hold(i, inPicture(a, b))} nudge={(d, up) => hold(i, up ? inPicture(x, y - 10 * d) : inPicture(x + 10 * d, y))} />
      ))}
      {children}
      {ps.map(([x, y], i) => (
        <text key={i} x={x} y={y - 16} className="cap">
          {LETTERS[i]}
        </text>
      ))}
    </svg>
  );
}
const hold = (i: number, p: Point) => own.set({ ps: own.now().ps.map((q, j) => (j === i ? p : q)) });

/** Two people with two origins compute the same expression. */
function Two() {
  const { ps } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const [w, weigh] = useState(GIVEN[1].w);
  const [os, move] = useState<Point[]>([[150, 60], [60, 210]]);
  const s = w[0] + w[1] + w[2];
  const ends = os.map((o) => total(o, ps, w));
  const c: Point = [os[1][0] - os[0][0], os[1][1] - os[0][1]];
  const agree = Math.abs(s - 1) < 1e-9;
  const shift = Math.abs(s) < 1e-9;
  const same = !c[0] && !c[1];
  return (
    <>
      <p>Pull the points, and the two origins O and O′. The arrows show where each of the two people arrives.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.w.join() === w.join())} on={(i) => weigh(GIVEN[i].w)} label="An expression to begin with" />
      <div className="duo">
        <Drawing svg={svg} hold={hold}>
          {os.map((o, i) => (
            <g key={i}>
              <path className={i ? "from-b" : "from-a"} d={`M${o.join(" ")}L${ends[i].map(Math.round).join(" ")}`} />
              <circle cx={Math.round(ends[i][0])} cy={Math.round(ends[i][1])} r={i ? 13 : 7} fill={i ? "none" : "var(--fruit)"} stroke={i ? "var(--other)" : "var(--ink)"} strokeWidth={i ? 3 : 1} />
              <Grip svg={svg} x={o[0]} y={o[1]} now={o[0]} says={`${o[0]} across, ${o[1]} down`} kind="b" label={i ? "The second origin" : "The first origin"} move={(x, y) => move(os.map((q, j) => (j === i ? inPicture(x, y) : q)))} nudge={(d, up) => move(os.map((q, j) => (j === i ? (up ? inPicture(q[0], q[1] - 10 * d) : inPicture(q[0] + 10 * d, q[1])) : q)))} />
              <text x={o[0]} y={o[1] + 32} className="cap">
                {i ? "O′" : "O"}
              </text>
            </g>
          ))}
        </Drawing>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            {w.map((x, i) => (
              <span key={i} style={{ whiteSpace: "nowrap" }}>
                {i > 0 && " + "}
                <Scrub value={x} min={-2} max={2} step={0.5} px={20} label={`The weight of ${LETTERS[i]}`} show={(v) => (v < 0 ? `(${signed(v)})` : v)} on={(v) => weigh(w.map((y, j) => (j === i ? v : y)))} /> {LETTERS[i]}
              </span>
            ))}
          </p>
          <p>The weights add up to {signed(s)}.</p>
          <p className="big">{agree ? "Both arrive at the same point." : shift ? "Both find the same shift." : same ? "Now the two origins are the same." : "They arrive at two different points."}</p>
          <p>
            {agree
              ? "Move the origins as you like: the result does not follow."
              : shift
                ? "The two arrows have the same length and direction. Where they end depends on where one begins, but the arrows themselves do not."
                : same
                  ? "So of course they agree. Pull them apart."
                  : `O′ is a shift c away from O, and the second result is ${signed(1 - s)} times c away from the first.`}
            {ends.some(away) && " The result lies outside the picture."}
          </p>
        </div>
      </div>
    </>
  );
}

const COMBINATIONS = ["+++", "−++", "+−+", "++−", "+−−", "−+−", "−−+", "−−−"];
/** One point, told by three numbers with the sum 1. */
function Three() {
  const { ps } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const [p, put] = useState<Point>([280, 170]);
  const [been, go] = useState(["+++"]);
  const t = triple(p, ps);
  const say = t ? shown(t) : [0, 0, 0];
  const signs = t && t.map((x) => (Math.abs(x) < 0.005 ? "0" : x > 0 ? "+" : "−")).join("");
  const move = (q: Point) => {
    put(q);
    const u = triple(q, own.now().ps)?.map((x) => (Math.abs(x) < 0.005 ? "0" : x > 0 ? "+" : "−")).join("");
    if (u && !u.includes("0") && !been.includes(u)) go([...been, u]);
  };
  const zeros = signs ? [...signs].filter((x) => x === "0").length : 0;
  return (
    <>
      <p>Your three points again. Now pull P, and look for a place for each combination of signs.</p>
      <div className="duo">
        <Drawing svg={svg} hold={hold} corner={<path className="side" d={[[0, 1], [1, 2], [2, 0]].map(([i, j]) => { const [a, b] = [ps[i], ps[j]]; const q = (k: number) => `${Math.round(a[0] + k * (b[0] - a[0]))} ${Math.round(a[1] + k * (b[1] - a[1]))}`; return `M${q(-9)}L${q(10)}`; }).join("")} />}>
          <Grip svg={svg} x={p[0]} y={p[1]} now={p[0]} says={t ? t.map((x) => dec(x)).join(", ") : undefined} kind="b" label="The point P" move={(x, y) => move(inPicture(x, y))} nudge={(d, up) => move(up ? inPicture(p[0], p[1] - 10 * d) : inPicture(p[0] + 10 * d, p[1]))} />
          <text x={p[0]} y={p[1] + 32} className="cap">
            P
          </text>
        </Drawing>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          {t && signs ? (
            <>
              <p className="big">
                P = {dec(say[0])} A {say[1] < 0 ? "−" : "+"} {dec(Math.abs(say[1]))} B {say[2] < 0 ? "−" : "+"} {dec(Math.abs(say[2]))} C
              </p>
              <p>
                {zeros === 2
                  ? "P is one of the three corners."
                  : zeros
                    ? `P lies on the line through ${[...LETTERS].filter((_, i) => signs[i] !== "0").join(" and ")}.`
                    : signs === "+++"
                      ? "P lies inside the triangle. With these three masses in the corners, P is the balance point."
                      : `Negative: ${[...LETTERS].filter((_, i) => signs[i] === "−").map((x) => `that of ${x}, so P lies beyond the line through ${[...LETTERS].filter((y) => y !== x).join(" and ")}`).join("; ")}.`}
              </p>
            </>
          ) : (
            <>
              <p className="big">A, B and C lie on one line.</p>
              <p>Then B − A and C − A are no basis. A point outside the line has no triple at all, and a point that has one has more than one.</p>
            </>
          )}
          <div className="regions" role="group" aria-label="Combinations of signs for a, b, c">
            {COMBINATIONS.map((x) => (
              <span key={x} data-on={been.includes(x) || undefined}>
                {[...x].join(" ")}
              </span>
            ))}
          </div>
          <p style={{ marginTop: 10 }}>{been.length < 7 ? `${been.length} of 8 found.` : "Seven found. The eighth occurs nowhere: three negative numbers do not add up to 1."}</p>
        </div>
      </div>
    </>
  );
}

export default function Origins({ show = "two" }: { show?: "two" | "three" }) {
  return show === "two" ? <Two /> : <Three />;
}
