"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { Act, round, Said } from "../ana-shared/plot";
import { Arrow } from "../set-complex/arrow";
import "../set-complex/complex.css";
import { apply, F, factor, flatBetween, ONE, same, type Point, type Table } from "./plane";
import { Entries, plain } from "./table";

const [W, H, UNIT, LOW] = [620, 540, 50, 80];
const at = ([x, y]: Point): [number, number] => [round(W / 2 + x * UNIT), round(H / 2 + LOW - y * UNIT)];
const way = (ps: Point[]) => "M" + ps.map((p) => at(p).join(" ")).join("L");
const RANGE = Array.from({ length: 25 }, (_, i) => i - 12);
const MIRROR: Table = [-1, 0, 0, 1];
const AIMS: [string, Table][] = [
  ["turned", [0, -1, 1, 0]],
  ["slanted", [1, 1, 0, 1]],
  ["mirrored", MIRROR],
  ["pulled as above", [2, -1, 1, 1]],
  ["a hard one", [1.5, -1, -0.5, 1.5]],
];
const pair = (x: number, y: number) => `(${plain(x)}, ${plain(y)})`;

/** The signed area on a line from −8 to 8, with the part that it has passed. */
function Gauge({ k, low, high }: { k: number; low: number; high: number }) {
  const X = (v: number) => round(W / 2 + v * 36);
  return (
    <svg viewBox={`0 0 ${W} 84`} className="art art--square" role="img" aria-label={`The number a d − b c is ${plain(k)}`}>
      <path className="ln-hop" d={`M${X(-8)} 30H${X(8)}M${X(0)} 12v36M${X(1)} 22v16M${X(-1)} 22v16`} />
      <path className="ln-shadow" d={`M${X(low)} 30H${X(high)}`} />
      <circle className="dot-a" cx={X(k)} cy={30} r={9} />
      <text className="ln-tag" x={X(0)} y={78}>0</text>
      <text className="ln-tag" x={X(1) + 6} y={78}>1</text>
      <text className="ln-tag" x={X(-1) - 6} y={78}>−1</text>
    </svg>
  );
}

/** The reader pulls the images of (1, 0) and (0, 1); the grid and the letter follow. Either the letter is to fit into an outline (`find`), or it is to become its own mirror image (`over`). */
export default function Rubber({ show = "find" }: { show?: "find" | "over" }) {
  const over = show === "over";
  const step = over ? 0.25 : 0.5;
  const [aim, choose] = useState(0);
  const [{ t, low, high, flat }, set] = useState<{ t: Table; low: number; high: number; flat: Table | null }>({ t: ONE, low: 1, high: 1, flat: null });
  const svg = useRef<SVGSVGElement>(null);
  const [a, b, c, d] = t;
  const k = factor(t);
  const goal = over ? MIRROR : AIMS[aim][1];
  const there = same(t, goal);
  const pull = (n: Table) => {
    if (same(n, t)) return;
    const m = factor(n);
    set({ t: n, low: Math.min(low, m), high: Math.max(high, m), flat: flatBetween(t, n) ?? flat });
  };
  const snap = (v: number) => clamp(Math.round(v / step) * step, -2, 2);
  const first = (x: number, y: number) => pull([snap(x), b, snap(y), d]);
  const second = (x: number, y: number) => pull([a, snap(x), c, snap(y)]);
  const real = (f: (x: number, y: number) => void) => (x: number, y: number) => f((x - W / 2) / UNIT, (H / 2 + LOW - y) / UNIT);
  const lines = RANGE.map((n) => way([apply(t, [n, -12]), apply(t, [n, 12])]) + way([apply(t, [-12, n]), apply(t, [12, n])])).join("");
  const tip = apply(t, [2, 3]);
  /** The direction of the line on which the whole sheet lay. */
  const thin = flat && (Math.hypot(flat[0], flat[2]) > 1e-9 ? [flat[0], flat[2]] : [flat[1], flat[3]]);
  const long = thin ? Math.hypot(...thin) : 0;
  return (
    <>
      <p>
        {over
          ? "Here is the F as it was printed. Pull the two arrows at their ends until it lies in the outline, which is its mirror image. The line below shows the number ad − bc on the way. The arrows jump from place to place. Think of each end as running along the straight line between two places: then the number changes evenly, and it can pass through 0 even if you never see a 0."
          : "Pull the two arrows at their ends until the letter lies in the outline. The ends are the places where (1, 0) and (0, 1) go."}
      </p>
      {!over && <Choose names={AIMS.map((s) => s[0])} at={aim} on={choose} label="The outline" />}
      <div className="duo">
        <div>
          <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square ln-clip" role="group" aria-label="The sheet of rubber with the letter F, and the outline that it should fill">
            <path className="ln-grid" d={RANGE.map((n) => `M${at([n, 0])[0]} 0V${H}M0 ${at([0, n])[1]}H${W}`).join("")} />
            <path className="ln-new" d={lines} />
            <path className="ln-cell" d={way([[0, 0], [a, c], [a + b, c + d], [b, d]]) + "Z"} />
            <path className={there ? "ln-aim ln-aim--there" : "ln-aim"} d={F.map((s) => way(s.map((p) => apply(goal, p)))).join("")} />
            {over && thin && long > 1e-9 && <path className="ln-fall" d={way([[(-14 * thin[0]) / long, (-14 * thin[1]) / long], [(14 * thin[0]) / long, (14 * thin[1]) / long]])} />}
            <path className="ln-letter" d={F.map((s) => way(s.map((p) => apply(t, p)))).join("")} />
            <Arrow from={at([0, 0])} to={at([a, c])} short={9} />
            <Arrow from={at([0, 0])} to={at([b, d])} kind="b" short={9} />
            <Grip svg={svg} x={at([b, d])[0]} y={at([b, d])[1]} now={b} min={-2} max={2} says={`${plain(b)}, ${plain(d)}`} kind="b" label="Where (0, 1) goes" move={real(second)} nudge={(s, up) => (up ? second(b, d + s * step) : second(b + s * step, d))} />
            <Grip svg={svg} x={at([a, c])[0]} y={at([a, c])[1]} now={a} min={-2} max={2} says={`${plain(a)}, ${plain(c)}`} kind="a" label="Where (1, 0) goes" move={real(first)} nudge={(s, up) => (up ? first(a, c + s * step) : first(a + s * step, c))} />
          </svg>
          {over && <Gauge k={k} low={low} high={high} />}
        </div>
        <Said tall="15em">
          <p>
            <Entries t={t} name="The table" />
          </p>
          {over ? (
            <>
              <p className="big">
                <i>ad</i> − <i>bc</i> = {plain(k)}
              </p>
              <p>
                {there
                  ? "There is the mirror image. Both letters are equally large, but the number has gone from 1 to −1. So it has passed 0."
                  : !k
                    ? "Now the sheet is flat. All its points lie on one line, or on one point."
                    : k < 0
                      ? "The sheet has been turned over. One sees the F from behind."
                      : "One still sees the F from the front, however slanted it is."}
              </p>
              {flat && k !== 0 && <p>{long > 1e-9 ? "When the number was last 0, the whole sheet lay on the dashed line." : "When the number was last 0, the whole sheet lay on one point."}</p>}
              <p>
                <Act on={() => set({ t: ONE, low: 1, high: 1, flat: null })}>Begin again</Act>
              </p>
            </>
          ) : (
            <>
              <p className="big">{there ? "It fits." : "It does not fit yet."}</p>
              <p>
                The tip was at (2, 3). Now it is at 2 · {pair(a, c)} + 3 · {pair(b, d)} = {pair(...tip)}.
              </p>
            </>
          )}
        </Said>
      </div>
    </>
  );
}
