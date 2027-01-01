"use client";

import { useMemo, useState } from "react";
import { Choose, Scrub } from "../kit";
import { PLACES, lowest, marks, type Mark } from "./ruler";
import "./cont.css";

const [W, B, H] = [960, 318, 270];
const Fraction = ({ m }: { m: Mark }) => (m.q === 1 ? m.p : <span className="fr"><sup>{m.p}</sup>⁄<sub>{m.q}</sub></span>);

/** The marks in a window around a place. The reader makes the window smaller, and sees whether the spread sinks to 0. */
export default function Closer() {
  const [at, setAt] = useState(0);
  const [p, setP] = useState(2);
  const [q, setQ] = useState(5);
  const [k, setK] = useState(1);
  const own = at === PLACES.length;
  const mark = own ? lowest(p, q) : undefined;
  const c = own ? p / q : PLACES[at].x;
  const d = 2 ** -k;
  const shown = useMemo(() => marks(c, d, 160, mark), [c, d, mark?.p, mark?.q]);
  const next = shown[0];
  const X = (x: number) => W / 2 + ((x - c) / d) * (W / 2 - 20);
  const high = mark && mark.q <= next.q ? mark : next;
  const alone = mark && mark.q < next.q;
  
  return (
    <>
      <p>Choose a place, and make the window around it smaller. The marks keep their heights, and only the distances are drawn larger.</p>
      <Choose names={[...PLACES.map((x) => x.name), "a fraction"]} at={at} on={setAt} label="The place" />
      <p>
        The window reaches <Scrub value={k} min={0} max={18} px={18} label="How often the window has been halved" show={(v) => (v ? <span className="fr"><sup>1</sup>⁄<sub>{2 ** v}</sub></span> : 1)} on={setK} /> to both sides of{" "}
        {own ? (
          <>
            <Scrub value={p} min={0} max={30} label="Numerator" on={setP} /> / <Scrub value={q} min={1} max={30} label="Denominator" on={setQ} />
          </>
        ) : (
          PLACES[at].name
        )}
        .
      </p>
      <svg viewBox={`0 0 ${W} 370`} className="art" role="img" aria-label={`The highest mark in the window has the height 1/${high.q}`}>
        <path className="axis" d={`M20 ${B}H${W - 20}`} />
        {shown.map((m) => (
          <path key={`${m.p}/${m.q}`} className="tooth" d={`M${X(m.p / m.q).toFixed(1)} ${B}v${(-H / m.q).toFixed(1)}`} />
        ))}
        {mark && <path className="tooth tooth-own" d={`M${W / 2} ${B}v${-H / mark.q}`} />}
        <path className="guide" d={`M20 ${B - H / high.q}H${W - 20}`} />
        <path className="axis" d={`M${W / 2} ${B}v14`} />
        <text x={W / 2} y={B + 34} className="cap">
          {own ? `${mark!.p}${mark!.q > 1 ? `/${mark!.q}` : ""}` : PLACES[at].name}
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          The spread in this window is <Fraction m={{ p: 1, q: high.q }} />.
        </p>
        <p>
          {own ? (
            alone ? (
              <>
                The highest mark is the one in the middle. It stays in every window, so the spread never sinks below <Fraction m={{ p: 1, q: mark!.q }} />.
              </>
            ) : (
              <>
                Over <Fraction m={next} /> stands a mark that is at least as high as the one in the middle. In a smaller window it is gone, but the one in the middle stays.
              </>
            )
          ) : (
            <>
              No mark in the window is higher than the one over <Fraction m={next} />, which is not {PLACES[at].name}. A window that is small enough does not contain it. In this way the spread sinks below every positive height.
            </>
          )}
        </p>
      </div>
    </>
  );
}
