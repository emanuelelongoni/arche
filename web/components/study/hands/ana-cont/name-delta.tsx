"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { FIELDS } from "./tolerance";
import "./cont.css";

const EPS = [1, 0.5, 0.1];
/** With as many decimals as are needed to tell the two apart. */
const both = (x: number, y: number) => {
  const n = Math.min(9, Math.max(2, 2 - Math.floor(Math.log10(Math.abs(x - y)))));
  const say = (v: number) => (Number.isInteger(v) ? String(v) : v.toFixed(n));
  return [say(x), say(y)];
};
/** The number under the root, for the two points of x²; null where the point is a whole number itself. */
const under = (i: number, eps: number, y: number, n: number) => (Number.isInteger(y) ? null : Number((i === 3 ? n * n + eps : 1 - eps).toFixed(1)));
const Part = ({ k }: { k: number }) => (k ? <span className="fr"><sup>1</sup>⁄<sub>{2 ** k}</sub></span> : <>1</>);

/** The reader names one δ for all points, and the page answers with two points that refute it, or gives in. */
export default function NameDelta() {
  const [i, setI] = useState(0);
  const [e, setE] = useState(1);
  const [k, setK] = useState(2);
  const field = FIELDS[i];
  const [eps, delta] = [EPS[e], 2 ** -k];
  const hit = field.beat(eps, delta);
  const points = hit && both(hit.x, hit.y);
  const square = hit && i > 1 ? under(i, eps, hit.y, hit.n ?? 0) : null;
  const root = i === 1 || i === 2;
  const [W, L, S, B, H] = [600, 44, 512, 300, 270];
  const top = i === 0 ? 8 : 1;
  const reach = i === 3 ? 4 : 1;
  const high = i === 3 ? 16 : top;
  const X = (x: number) => L + (x / reach) * S;
  const Y = (y: number) => B - (y / high) * H;
  const curve = Array.from({ length: 401 }, (_, j) => (j / 400) * reach).filter((x) => x > 0 || i > 0).map((x) => [x, field.f(x)]).filter(([, y]) => y <= high * 1.02);
  const seen = hit && field.f(hit.x) <= high && field.f(hit.y) <= high;
  return (
    <>
      <p>
        The values shall differ by less than <i>ε</i>. Name one <i>δ</i> for all points: <i>δ</i> = <Scrub value={-k} min={-20} max={0} px={18} label="Your δ" show={(v) => <Part k={-v} />} on={(v) => setK(-v)} />.
      </p>
      <Choose names={FIELDS.map((x) => x.name)} at={i} on={setI} label="The function" /> <Choose names={EPS.map((v) => `ε = ${v}`)} at={e} on={setE} label="The demand" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} 330`} className="art art--square" role="img" aria-label={`The graph of ${field.name}`}>
          <path className="axis" d={`M${L} ${B}H${L + S}M${L} ${B}V${B - H}`} />
          <path className="hop hop-a tale" d={`M${curve.map(([x, y]) => `${X(x).toFixed(1)} ${Y(y).toFixed(1)}`).join("L")}`} />
          {seen &&
            [hit.x, hit.y].map((x) => (
              <g key={x}>
                <path className="guide" d={`M${X(x)} ${B}V${Y(field.f(x))}H${L}`} />
                <circle className="found" cx={X(x)} cy={Y(field.f(x))} r={7} />
              </g>
            ))}
          {hit && !seen && (
            <text x={i === 0 ? L + 90 : L + S - 40} y={i === 0 ? B - H + 6 : B - 24}>
              {i === 0 ? "↑ far up here" : "far out →"}
            </text>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{hit ? "Not good enough." : "Your δ is good for all points."}</p>
          {hit ? (
            <p>
              {i === 0 ? (
                <>
                  Take 1/{hit.n} and 1/{String(Math.round((hit.n! + eps) * 10) / 10)}. They
                </>
              ) : (
                <>
                  Take {points![0]} and{" "}
                  {square === null ? (
                    points![1]
                  ) : (
                    <>
                      √<span style={{ borderTop: "1px solid" }}>{square}</span>, which is about {points![1]}
                    </>
                  )}
                  . They
                </>
              )}{" "}
              are closer to each other than <Part k={k} />, and their values differ by {eps}.
            </p>
          ) : (
            <p>{delta < 0.03 ? "It is more careful than it need be. " : ""}Is there a larger one that is good as well?</p>
          )}
          <p>{hit && (root ? "A smaller δ will do." : k < 20 ? "Try a smaller one." : "It will not help. For every δ there are such points.")}</p>
        </div>
      </div>
    </>
  );
}
