"use client";

import { useRef } from "react";
import { Choose, Grip, Mixed, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { matrix, tooMuch, transfers } from "./horn";
import "./hexagon.css";

type V3 = [number, number, number];
const own = kept<{ l: V3; d: V3 }>({ l: [6, 2, 1], d: [5, 3, 1] });
const n1 = (x: number) => +x.toFixed(1);
/** The plane keeps its true angles: b − c against a, as in a triangle with equal sides. */
const H = Math.sqrt(3) / 2;
const WIDE = 2 / 3;

/** All diagonals with the right sum, and those that belong to a symmetric matrix with the reader's eigenvalues. */
export default function Hexagon() {
  const { l, d } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const sum = l[0] + l[1] + l[2];
  const spread = Math.max(1, l[0] - l[2]);
  const S = 380 / spread;
  /** Three axes at angles of 120 degrees; the middle is the list with three equal entries. */
  const at = ([a, b, c]: number[]): [number, number] => [n1(230 + (S * WIDE * (b - c)) / 2), n1(168 - S * H * WIDE * (a - sum / 3))];
  const from = (x: number, y: number): V3 => {
    const a = (168 - y) / (S * H * WIDE) + sum / 3;
    const diff = (2 * (x - 230)) / (S * WIDE);
    const b = (sum - a + diff) / 2;
    const [p, q] = [Math.round(a * 2) / 2, Math.round(b * 2) / 2];
    return [p, q, sum - p - q];
  };
  const k = tooMuch(d, l);
  const M = matrix(l, d);
  const sorted = [...d].sort((x, y) => y - x);
  const steps = k ? [] : transfers(l, sorted);
  const order = [0, 1, 2].sort((i, j) => d[j] - d[i]);
  const back = (x: number[]) => [0, 1, 2].map((i) => x[order.indexOf(i)]);
  const perms = [[0, 1, 2], [1, 0, 2], [2, 0, 1], [2, 1, 0], [1, 2, 0], [0, 2, 1]].map((p) => p.map((i) => l[i]));
  const list = (x: number[]) => x.map((v, i) => <span key={i}>{i > 0 && ", "}<Mixed v={v} /></span>);
  const words = (x: number[]) => x.join(", ");
  const setL = (i: number) => (v: number) => {
    const n = [...l] as V3;
    n[i] = v;
    for (let j = i - 1; j >= 0; j--) n[j] = Math.max(n[j], n[j + 1]);
    for (let j = i + 1; j < 3; j++) n[j] = Math.min(n[j], n[j - 1]);
    own.set({ l: n, d: n });
  };
  const even = sum % 3 === 0 ? ([sum / 3, sum / 3, sum / 3] as V3) : null;
  const picks: { name: string; d: V3 }[] = [
    { name: "the eigenvalues", d: l },
    ...(even ? [{ name: "all equal", d: even }] : []),
    { name: "one entry too large", d: [l[0] + 1, l[1], l[2] - 1] },
  ];
  const nudge = (s: number, up: boolean) => {
    const n: V3 = up ? [d[0] + s, d[1], d[2] - s] : [d[0], d[1] + s / 2, d[2] - s / 2];
    if (Math.max(...n) - sum / 3 < spread * 1.3 && sum / 3 - Math.min(...n) < spread * 1.3) own.set({ d: n });
  };
  const few = ["", "One transfer leads", "Two transfers lead"];
  return (
    <div className="horn">
      <p>
        The eigenvalues are {[0, 1, 2].map((i) => <span key={i}>{i === 1 ? ", " : i === 2 ? " and " : ""}<Scrub value={l[i]} min={-3} max={9} px={18} label={`Eigenvalue ${i + 1}`} on={setL(i)} /></span>)}. Pull the diagonal through the plane of all lists with this sum.
      </p>
      <Choose names={picks.map((p) => p.name)} at={picks.findIndex((p) => words(p.d) === words(d))} on={(i) => own.set({ d: picks[i].d })} label="A diagonal to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 340" className="art art--square" role="group" aria-label="The plane of the diagonals with the right sum. The possible ones fill a polygon whose corners are the orders of the eigenvalues">
          <path className="horn__in" d={"M" + perms.map((p) => at(p).join(" ")).join("L") + "Z"} />
          {perms.map((p, i) => {
            const [x, y] = at(p);
            const len = Math.hypot(x - 230, y - 168) || 1;
            return perms.findIndex((q) => words(q) === words(p)) === i ? (
              <g key={i}>
                <circle className="horn__corner" cx={x} cy={y} r={3.6} />
                <text x={n1(x + ((x - 230) / len) * 34)} y={n1(y + 4 + ((y - 168) / len) * 20)}>
                  {words(p).replace(/-/g, "−")}
                </text>
              </g>
            ) : null;
          })}
          {steps.length > 0 && <path className="horn__path" d={"M" + [l as number[], ...steps.map((s) => s.list)].map((x) => at(back(x)).join(" ")).join("L")} />}
          <Grip
            svg={svg}
            x={at(d)[0]}
            y={at(d)[1]}
            now={d[0]}
            min={-20}
            max={30}
            says={`The diagonal ${words(d)}, ${k ? "not possible" : "possible"}`}
            kind="b"
            label="The diagonal"
            move={(x, y) => own.set({ d: from(Math.max(15, Math.min(445, x)), Math.max(12, Math.min(328, y))) })}
            nudge={nudge}
          />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{list(d)}</p>
          {k ? (
            <p>
              Not possible. The largest {k === 1 ? "entry is" : "two entries are together"} <Mixed v={k === 1 ? sorted[0] : sorted[0] + sorted[1]} />, but the largest {k === 1 ? "eigenvalue is" : "two eigenvalues are together"} only <Mixed v={k === 1 ? l[0] : l[0] + l[1]} />.
            </p>
          ) : (
            <>
              <p>
                {steps.length ? (
                  <>
                    Possible. {few[steps.length]} there: {list(back(l))}
                    {steps.map((s, i) => (
                      <span key={i}> → {list(back(s.list))}</span>
                    ))}
                    . A matrix, in decimals:
                  </>
                ) : (
                  "Possible. The diagonal matrix has these entries:"
                )}
              </p>
              <div className="horn__m" role="img" aria-label="A symmetric matrix with this diagonal and these eigenvalues">
                {M!.flatMap((r, i) => r.map((x, j) => (i === j ? <b key={`${i}${j}`}>{dec(x)}</b> : <span key={`${i}${j}`}>{dec(x)}</span>)))}
              </div>
            </>
          )}
        </div>
      </div>
    </div>
  );
}
