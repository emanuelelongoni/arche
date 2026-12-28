"use client";

import { kept, Scrub } from "../kit";
import { polar, power, size, weight, type Point } from "./loops";
import { at, complex, CX, CY, Hold, Plane, Said } from "./plane";

const ONE = 104;
const own = kept({ n: 5, k: 3, z: [0.6, 0.5] as Point });

/** What the corners of a regular polygon say about a power of z, and where they are wrong. */
export default function Corners() {
  const { n, k, z } = own.use();
  // The corners give z^(k mod n). Their average, computed as such (`said`), has other rounding errors, and the two could be shown as different where they are equal.
  const [v, s] = [power(z, k), power(z, k % n)];
  const right = k < n;
  const zero = size(z) === 0 && k % n > 0; // for k ≥ n the only place in the disc where the two agree
  const alike = complex(v, 3) === complex(s, 3);
  const P = (w: Point) => ({ cx: +(CX + w[0] * ONE).toFixed(1), cy: +(CY - w[1] * ONE).toFixed(1) });
  return (
    <>
      <p>Choose the number of corners and a power, and pull the ring z about in the disc.</p>
      <div className="duo">
        <Plane label={`The unit circle with ${n} corners and the point z`}>
          {(svg) => (
            <>
              <circle className="pl-fill" cx={CX} cy={CY} r={ONE} />
              <circle className="pl-thin" cx={CX} cy={CY} r={ONE} />
              <path className="pl-way" d={Array.from({ length: n }, (_, j) => polar(1, j / n)).map((w) => `M${at(w, ONE)}L${at([w[0] * (1 + 0.12 * size(weight(n, w, z))), w[1] * (1 + 0.12 * size(weight(n, w, z)))], ONE)}`).join("")} />
              {Array.from({ length: n }, (_, j) => (
                <circle key={j} className="pl-tip" {...P(polar(1, j / n))} r={5} />
              ))}
              <circle className="pl-post" {...P(v)} r={8} />
              <circle className="dot-b" {...P(s)} r={4} />
              <g className="pl-open">
                <Hold svg={svg} p={z} one={ONE} reach={0.9} step={0.05} kind="b" keep={(p) => (size(p) > 0.9 ? polar(0.9, Math.atan2(p[1], p[0]) / (2 * Math.PI)) : p)} set={(p) => own.set({ z: p })} label="The point z" />
              </g>
              <text className="pl-num" x={CX + z[0] * ONE + 20} y={CY - z[1] * ONE - 8}>
                z
              </text>
            </>
          )}
        </Plane>
        <Said tall="14em">
          <p>
            <Scrub value={n} min={1} max={9} px={20} label="Number of corners" on={(v) => own.set({ n: v })} /> {n === 1 ? "corner" : "corners"}, and the polynomial z<sup><Scrub value={k} min={0} max={12} px={16} label="Exponent" on={(v) => own.set({ k: v })} /></sup>.
          </p>
          <dl className="pl-list">
            <dt>the value at z</dt>
            <dd>{complex(v, 3)}</dd>
            <dt>the corners say</dt>
            <dd>{complex(s, 3)}</dd>
          </dl>
          <p className="big">{right ? "The corners are right." : zero ? "Right here, because both powers are 0 at 0." : alike ? "Wrong, but by too little to show in three decimals." : "The corners are wrong."}</p>
          <p>
            {right ? "The exponent is smaller than the number of corners." : (
              <>
                On the corners z<sup>{k}</sup> has the same values as z<sup>{k % n}</sup>. So they give the value of z<sup>{k % n}</sup>.
              </>
            )}
          </p>
        </Said>
      </div>
      <p className="lab">The strokes show how much weight each corner has. Dark: the value at z. The small point: what the corners say. The ring: z itself.</p>
    </>
  );
}
