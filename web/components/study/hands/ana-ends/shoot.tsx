"use client";

import { useMemo, useState } from "react";
import { Choose, Scrub } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { ROPES, shot, tone } from "./ends";

const X = (x: number) => 46 + 404 * x;
const H = (t: number) => 350 - 36 * (t / Math.PI);

/** Shoot from the left end with any lambda, and follow the angle. */
export default function Shoot() {
  const [rope, setRope] = useState(0);
  const [k, setK] = useState(24);
  const lambda = k / 2;
  const tones = useMemo(() => [1, 2, 3, 4].map((n) => tone(rope, n)), [rope]);
  const hit = tones.findIndex((t) => Math.abs(t - lambda) < 0.25);
  const run = shot(rope, hit < 0 ? lambda : tones[hit]);
  const big = Math.max(...run.map((s) => Math.abs(s.u)));
  const line = (y: (s: (typeof run)[0]) => number) => "M" + run.filter((_, i) => i % 4 === 0).map((s) => `${round(X(s.x))} ${round(y(s))}`).join("L");
  const end = run[run.length - 1];
  const turns = end.angle / Math.PI;
  const zeros = hit < 0 ? Math.ceil(turns) - 1 : hit;
  const next = tones.findIndex((t) => t > lambda + 0.25);
  return (
    <>
      <Choose names={ROPES.map((r) => r.name)} at={rope} on={setRope} label="The rope" />
      <div className="duo">
        <svg viewBox="0 0 470 370" className="art" role="img" aria-label={`The shot has ${zeros} zeros between the ends, and the angle arrives at ${turns.toFixed(2)} half turns`}>
          <path className="axis" d={`M${X(0)} 80H${X(1)}`} />
          <path className="rl-a" fill="none" d={line((s) => 80 - (62 * s.u) / big)} />
          <circle className="rl-dot" cx={X(0)} cy={80} r={4} />
          <circle className="rl-open" cx={X(1)} cy={80} r={6} />
          {[0, 1, 2, 3, 4].map((n) => (
            <g key={n}>
              <path className="rl-thin" d={`M${X(0)} ${H(n * Math.PI)}H${X(1)}`} />
              <text x={X(0) - 8} y={H(n * Math.PI) + 5} style={{ textAnchor: "end" }}>
                {n === 0 ? "0" : n === 1 ? "π" : `${n}π`}
              </text>
            </g>
          ))}
          <path className="rl-b" fill="none" d={line((s) => H(s.angle))} />
        </svg>
        <Said tall="14em">
          <p>
            λ is <Scrub value={k} min={0} max={180} label="Lambda" show={(v) => (v / 2).toFixed(1)} on={setK} />.
          </p>
          <p className="big">{hit < 0 ? "The shot misses the right end." : `The shot hits the right end. This is tone ${hit + 1}, λ = ${tones[hit].toFixed(2)}.`}</p>
          <p>
            It arrives after {hit < 0 ? turns.toFixed(2) : hit + 1} half {hit === 0 ? "turn" : "turns"}. Between the ends it has {zeros === 0 ? "no zero" : zeros === 1 ? "one zero" : `${zeros} zeros`}.
          </p>
          <p>
            <Act on={() => setK(Math.round(2 * tones[next]))} off={next < 0 || tones[next] > 90}>
              Go to the next tone
            </Act>
          </p>
        </Said>
      </div>
      <p className="lab">Above is the shot, drawn with the same largest height each time. The open circle is the end that it has to hit. Below is its angle.</p>
    </>
  );
}
