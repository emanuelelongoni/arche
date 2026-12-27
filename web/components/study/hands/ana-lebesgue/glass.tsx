"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { DUSTS, edge, gaps, grain, part } from "./dust";
import "./glass.css";

const [W, L] = [720, 680];
const X = (x: number) => 20 + x * L;

/** The reader puts a magnifying glass over a grain of a dust. How much of the picture is dust? */
export default function Glass() {
  const [at, setAt] = useState(0);
  const [spot, setSpot] = useState<"end" | "edge" | number>(0.4);
  const [k, setK] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const d = DUSTS[at];
  const x = spot === "end" ? 0 : spot === "edge" ? edge(d) : grain(d, spot);
  const r = 2 ** -k;
  const share = part(d, x, r);
  const below = (v: number) => 20 + ((v - x + r) / (2 * r)) * L;
  const inside = gaps(d, x - r, x + r, r / 400);
  const from = Math.max(0, x - r);
  const to = Math.min(1, x + r);
  const pick = (v: number) => setSpot(clamp(v, 0, 1));
  return (
    <>
      <p>
        Pull the point along the stick. It stops at a grain. Below you see the neighbourhood of this grain through the glass, up to the distance <Scrub value={k} min={1} max={14} px={18} label="The strength of the glass" show={(v) => (v === 1 ? "½" : v === 2 ? "¼" : `1/${2 ** v}`)} on={setK} />.
      </p>
      <Choose names={DUSTS.map((u) => u.name)} at={at} on={setAt} label="The dust" />
      <Choose names={["the left end", "the edge of the largest gap", "a grain inside"]} at={spot === "end" ? 0 : spot === "edge" ? 1 : 2} on={(i) => setSpot(i === 0 ? "end" : i === 1 ? "edge" : 0.4)} label="A grain to begin with" />
      <svg ref={svg} viewBox={`0 0 ${W} 214`} className="art" role="group" aria-label={`The dust, and the neighbourhood of the grain ${dec(x, 3)}`}>
        <rect className="grains" x={X(0)} y={34} width={L} height={22} />
        {gaps(d, 0, 1, 1 / L).map(([a, b]) => (
          <rect key={a} className="cut-out" x={X(a).toFixed(2)} y={33} width={((b - a) * L).toFixed(2)} height={24} />
        ))}
        <path className="axis rays" d={`M${X(clamp(x - r, -0.02, 1.02)).toFixed(1)} 58L20 112M${X(clamp(x + r, -0.02, 1.02)).toFixed(1)} 58L700 112`} />
        <rect className="cut-out" x={20} y={114} width={L} height={64} />
        <rect className="grains" x={below(from).toFixed(2)} y={114} width={(below(to) - below(from)).toFixed(2)} height={64} />
        {inside.map(([a, b]) => (
          <rect key={a} className="cut-out" x={below(a).toFixed(2)} y={113} width={(below(b) - below(a)).toFixed(2)} height={66} />
        ))}
        <rect className="lens" x={20} y={114} width={L} height={64} rx={4} />
        <Grip svg={svg} x={Number(X(x).toFixed(1))} y={22} now={Number(x.toFixed(3))} kind="b" label="The grain" move={(px) => pick((px - 20) / L)} nudge={(s) => pick((typeof spot === "number" ? spot : x) + s / 40)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em", "--say-narrow": "10.5em" } as React.CSSProperties}>
        <p className="big">{d.length ? `Dust fills ${dec(share, 3)} of the picture.` : "Dust fills 0 of the picture."}</p>
        <p>
          {!d.length
            ? "This set has the length 0, so the part is 0 in every glass, at every point. The picture looks much like that of the other dusts, but here the gaps stay as large in the glass as they were."
            : spot === "end"
              ? "The left half of every picture lies outside the stick. So the part never gets above ½, and it tends to ½. Here the theorem has an exception."
              : spot === "edge"
                ? "On one side of this grain lies the largest gap. When the glass is strong enough, this gap fills half of the picture, and the part tends to ½. Here is another exception."
                : k < 9
                  ? "Make the glass stronger. The gaps do not go away, but they take up less and less room."
                  : "There are still gaps, and hardly any room is left for them. At almost every grain it goes like this."}
        </p>
      </div>
    </>
  );
}
