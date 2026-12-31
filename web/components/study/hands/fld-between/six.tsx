"use client";

import { useState } from "react";
import { Frac, Scrub } from "../kit";
import { j, plus, q, six, times, value, type Q } from "./between";
import "./between.css";

const [W, H, X0, U, V] = [360, 210, 154, 38, 12];
const at = (x: number, y: number): [number, number] => [X0 + U * x, H - 14 - V * y];
/** The three branches of the graph, cut at the poles 0 and 1. */
const CURVE = [[-4, -0.01], [0.01, 0.99], [1.01, 5.4]].map(([a, b]) => {
  const list: string[] = [];
  for (let k = 0; k <= 240; k++) {
    const x = a + ((b - a) * k) / 240;
    if (j(x) < 19) list.push(at(x, j(x)).map((v) => v.toFixed(1)).join(" "));
  }
  return "M" + list.join("L");
});
const Number = ({ v }: { v: Q }) => (v[1] === 1 ? <>{v[0] < 0 ? "−" : ""}{Math.abs(v[0])}</> : <>{v[0] < 0 ? "−" : ""}<Frac n={Math.abs(v[0])} d={v[1]} /></>);

/** The six numbers that come from one start, on the graph of the function that all six share. */
export default function Six() {
  const [n, setN] = useState(3);
  const [d, setD] = useState(1);
  const good = n !== 0 && n !== d;
  const all = good ? six(q(n, d)) : [];
  const total = all.reduce(plus, [0, 1] as Q);
  const squares = all.reduce((s, x) => plus(s, times(x, x)), [0, 1] as Q);
  const height = good ? j(n / d) : 0;
  const different = new Set(all.map(value)).size;
  const shown = good && height < 16.3;
  const label = shown ? "The graph of j, and the six numbers of the start on one horizontal line" : good ? "The graph of j. The height that the six numbers share is above the picture" : "The graph of j. For this start it has no value";
  return (
    <>
      <p>
        Begin with <Scrub value={n} min={-9} max={9} label="The numerator" on={setN} /> divided by <Scrub value={d} min={1} max={9} label="The denominator" on={setD} />.
      </p>
      <svg viewBox={`0 0 ${W} ${H}`} className="art btw__clip" role="img" aria-label={label}>
        <path d={`M0 ${H - 14}H${W}M${X0} 0V${H}`} className="btw__axis" />
        {[-3, -2, -1, 1, 2, 3, 4, 5].map((k) => <text key={k} x={at(k, 0)[0]} y={H - 1} className="btw__no">{k < 0 ? `−${-k}` : k}</text>)}
        {CURVE.map((c, k) => <path key={k} d={c} className="btw__curve" />)}
        {shown && (
          <>
            <path d={`M0 ${at(0, height)[1].toFixed(1)}H${W}`} className="btw__level" />
            {all.map((x, k) => <circle key={k} cx={at(value(x), 0)[0].toFixed(1)} cy={at(0, height)[1].toFixed(1)} r={5} className="btw__root" />)}
          </>
        )}
      </svg>
      <div aria-live="polite">
        {good ? (
          <>
            <p className="btw__list">{all.map((x, k) => <span key={k}><Number v={x} /></span>)}</p>
            <p className="big">
              Sum <Number v={total} />, sum of the squares <Number v={squares} />.
            </p>
            <p>
              {different < 6 ? `Only ${different} different numbers come, each ${different === 3 ? "twice" : "three times"}. ` : ""}
              {shown ? "All of them stand at the same height of the graph of j." : "All of them stand at the same height, above the edge of the picture."}
            </p>
          </>
        ) : (
          <p>With 0 and 1 one would have to divide by 0. Take another start.</p>
        )}
      </div>
    </>
  );
}
