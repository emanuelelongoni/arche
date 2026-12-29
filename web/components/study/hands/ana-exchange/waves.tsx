"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { about, dec, some } from "../numbers";
import { height, steep } from "./ways";
import "./exchange.css";

const [L, S, M] = [30, 900, 130];
const Half = ({ v }: { v: number }) => <>{v % 1 ? `${v * 2}/2` : v}</>;
const Pow = ({ v }: { v: number }) => (v === 0 ? <>1</> : v === 1 ? <i>n</i> : <><i>n</i><sup><Half v={v} /></sup></>);
const say = (v: number) => (v < 0.01 ? some(v, 4) : about(v, v < 10 ? 2 : v < 1000 ? 1 : 0));

/** The reader says how fast the waves sink, and with which power of n they become narrow (not at all for the power 0). Heights and slopes go their own ways. */
export default function Waves() {
  const [p, setP] = useState(1);
  const [q, setQ] = useState(1);
  const [n, setN] = useState(4);
  const [h, s] = [height(p, n), steep(p, q, n)];
  // At most twelve periods are drawn. If the wave is narrow, the picture is stretched in width.
  const f = n ** q;
  const wide = Math.min(2 * Math.PI, (24 * Math.PI) / f);
  const end = wide < 0.1 ? wide.toPrecision(2) : dec(wide, 2);
  const path = Array.from({ length: 901 }, (_, i) => `${L + (i / 900) * S} ${(M - h * Math.sin((f * wide * i) / 900) * 100).toFixed(1)}`).join("L");
  return (
    <>
      <p>
        Make the waves sin(<Pow v={q} /><i>x</i>) / <Pow v={p} />. Here the wave number <Scrub value={n} min={1} max={64} px={8} label="The number n of the wave" on={setN} />.
      </p>
      <p>
        They sink like 1 over <i>n</i> to the power <Scrub value={p} min={0.5} max={3} step={0.5} px={24} label="The power with which the waves sink" show={(v) => <Half v={v} />} on={setP} />, and one wave is 2π long, divided by <i>n</i> to the power <Scrub value={q} min={0} max={3} step={0.5} px={24} label="The power with which the waves become narrow" show={(v) => <Half v={v} />} on={setQ} />.
      </p>
      <svg viewBox="0 0 960 260" className="art" role="img" aria-label={`The wave number ${n}, from 0 to about ${end}`}>
        <path className="axis" d={`M${L} ${M}H${L + S}`} />
        <path className="guide" d={`M${L} ${M - h * 100}H${L + S}M${L} ${M + h * 100}H${L + S}`} />
        <path className="hop hop-a" d={`M${path}`} />
        <text x={L} y={254}>0</text>
        <text x={L + S} y={254} textAnchor="end">{end}</text>
      </svg>
      <p className="cap">
        {f > 12 ? "The picture shows 12 waves only, and it is stretched in width. " : ""}
        {h < 0.005 ? "Now the wave is too low to be seen here. That its line looks flat says nothing about its slope." : "How steep it really is, the numbers say."}
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          Its height is {say(h)}, and its slope at 0 is {say(s)}.
        </p>
        <p className="big">{q < p ? "If n grows, the heights go to 0, and all the slopes as well, at one pace." : q === p ? "If n grows, the heights go to 0. The slope at 0 is always 1." : "If n grows, the heights go to 0, and the slope at 0 grows beyond every bound."}</p>
        <p>At 0 the slope of the wave number <i>n</i> is {q < p && "1/"}<Pow v={Math.abs(q - p)} />. Nowhere is the wave steeper than there.</p>
      </div>
    </>
  );
}
