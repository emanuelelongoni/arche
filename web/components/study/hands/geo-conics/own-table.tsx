"use client";

import { useState } from "react";
import { view } from "../geo-helly/field";
import { dec } from "../numbers";
import { Dial, Sheet } from "./parts";
import { A, B, C, oval, path, type P } from "./table";

const v = view(50);

/** A ball at the end of the short axis is kicked towards a point of the long axis. */
export default function OwnTable() {
  const [t, aim] = useState(3);
  const [n, run] = useState(6);
  const p = path([0, B], [t, 0], n);
  const k = (9 * (t * t - 7)) / (9 + t * t);
  const curve: P[][] =
    k > 0
      ? [oval(Math.sqrt(k + 7), Math.sqrt(k))]
      : t === 0
        ? []
        : [1, -1].map((s) => Array.from({ length: 81 }, (_, i): P => [0, (i - 40) / 13]).map(([, y]): P => [s * Math.sqrt((7 + k) * (1 + (y * y) / -k)), y]).filter(([x, y]) => x ** 2 / A ** 2 + y ** 2 / B ** 2 <= 1.02));
  return (
    <>
      <Dial id="aim" label={`Kick towards (${dec(t, 2)}, 0)`} value={t} min={-4} max={4} step={0.05} on={aim} says={dec(t, 2)} />
      <Dial id="bounces" label={`${n - 1} ${n === 2 ? "bounce" : "bounces"}`} value={n} min={2} max={90} on={run} says={`${n - 1} bounces`} />
      <div className="duo duo--even">
        <Sheet says={`The path of the ball with ${n - 1} bounces`}>
          <path className="body" d={v.d(oval(A, B))} />
          <path className="track" style={n > 30 ? { strokeWidth: 0.8 } : undefined} d={v.d(p, false)} />
          {curve.map((c, i) => (
            <path key={i} className="shy" d={v.d(c, k > 0)} />
          ))}
          <path className="track track--soft" d={v.d(oval(A, B))} />
          {[C, -C].map((c) => (
            <circle key={c} className="crumb" cx={v.x([c, 0])} cy={v.y([c, 0])} r={5} />
          ))}
          <circle className="tick" cx={v.x([t, 0])} cy={v.y([t, 0])} r={5} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p className="big">{t === 0 ? "To and fro on the short axis." : k > 0 ? "A region stays free." : "Always between the foci."}</p>
          <p>
            {t === 0
              ? "The ball always comes back on its own line."
              : k > 0
                ? `It is ${dec(2 * Math.sqrt(k + 7), 2)} long and ${dec(2 * Math.sqrt(k), 2)} wide, and each line of the path touches it.`
                : "Each line of the path passes between the two foci. Each is a tangent of the drawn hyperbola, perhaps at a point outside the table, or one of its asymptotes."}
          </p>
          <p>The dark dots are the foci.</p>
        </div>
      </div>
    </>
  );
}
