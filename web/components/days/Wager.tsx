"use client";

import { useEffect, useRef, useState } from "react";
import { Stage, type PostProps } from "./Stage";

/** What each has after 0, 1, 2, … payments. You: given once, giving back once. Your friend: given twice, giving back once. */
const LAST = 240;
const YOU = [0];
const FRIEND = [0];
for (let i = 1; i <= LAST; i++) {
  YOU.push(YOU[i - 1] + (i % 2 ? 1 : -1) / i);
  const round = Math.ceil(i / 3);
  FRIEND.push(FRIEND[i - 1] + (i % 3 === 0 ? -1 / (2 * round) : 1 / (4 * round - (i % 3 === 1 ? 3 : 1))));
}
const ROW = 34;
const euros = (v: number) => v.toFixed(3);

export default function Wager({ post }: PostProps) {
  const svg = useRef<SVGSVGElement>(null);
  const [box, setBox] = useState([1440, 700]);
  const [guess, setGuess] = useState<"same" | "other" | null>(null);
  const [n, setN] = useState(0);
  useEffect(() => {
    const watch = new ResizeObserver(([e]) => e.contentRect.width && setBox([e.contentRect.width, e.contentRect.height]));
    watch.observe(svg.current!);
    return () => watch.disconnect();
  }, []);
  useEffect(() => {
    if (!guess) return;
    if (matchMedia("(prefers-reduced-motion: reduce)").matches) return setN(LAST);
    let raf = 0;
    const from = performance.now();
    // Slowly at first, so that single payments can be followed.
    const step = (t: number) => {
      const s = Math.max(0, t - from) / 1000;
      const k = Math.min(LAST, Math.floor(1.6 * s + 0.09 * s ** 3.4));
      setN(k);
      if (k < LAST) raf = requestAnimationFrame(step);
    };
    raf = requestAnimationFrame(step);
    return () => cancelAnimationFrame(raf);
  }, [guess]);
  const [W, H] = box;
  const wide = W > 820;
  const left = wide ? 560 : 20;
  const right = W - (wide ? 150 : 92);
  const base = Math.round((H * 0.9) / ROW) * ROW;
  const top = ROW * 2;
  const shown = guess ? n : 6;
  const span = Math.max(12, shown);
  const x = (i: number) => left + ((right - left) * i) / span;
  const y = (v: number) => base - ((base - top) * v) / 1.4;
  const line = (of: number[]) => {
    let d = `M${x(0).toFixed(1)} ${y(0).toFixed(1)}`;
    for (let i = 1; i <= shown; i++) d += `H${x(i).toFixed(1)}V${y(of[i]).toFixed(1)}`;
    return d;
  };
  const done = !!guess && n >= LAST;
  const lines = [
    { name: "Your friend", of: FRIEND, ink: "#B3261E" },
    { name: "You", of: YOU, ink: "#1F4E8C" },
  ];
  return (
    <Stage
      post={post}
      art={
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} role="img" aria-label={done ? "Two lines that settle at different heights. The height that your friend’s comes close to is one and a half times that of yours." : "Two lines that go up and down with each payment, yours and your friend’s."}>
          <g stroke="#9FBCCB" strokeWidth="1">
            {Array.from({ length: Math.ceil(H / ROW) }, (_, i) => (
              <path key={i} d={`M0 ${(i + 1) * ROW + 0.5}H${W}`} opacity={0.55} />
            ))}
          </g>
          <path d={`M${left - 14.5} 0V${H}M${left - 10.5} 0V${H}M${right + 6.5} 0V${H}`} stroke="#D98C84" strokeWidth="1" />
          {[0, 0.5, 1].map((v) => (
            <text key={v} x={left - 22} y={y(v)} dy=".32em" textAnchor="end" fontSize="16" fill="#6A6251">
              {wide ? (v === 0.5 ? "½ euro" : v === 1 ? "1 euro" : "0") : ""}
            </text>
          ))}
          <path d={`M${left} ${y(0)}H${right}`} stroke="#6A6251" strokeWidth="1.2" />
          <path d={`M${left} ${y(1)}H${right}M${left} ${y(0.5)}H${right}`} stroke="#6A6251" strokeWidth="1" strokeDasharray="2 6" />
          {lines.map(({ name, of, ink }) => (
            <g key={name} fill={ink}>
              <path d={line(of)} fill="none" stroke={ink} strokeWidth={shown > 200 ? 2 : 3} strokeLinejoin="round" />
              <circle cx={x(shown)} cy={y(of[shown])} r="5" />
              <text x={x(shown) + 14} y={y(of[shown])} dy="-.1em" fontSize={wide ? 20 : 16} fontStyle="italic">
                {name}
              </text>
              <text x={x(shown) + 14} y={y(of[shown])} dy="1.05em" fontSize={wide ? 20 : 16}>
                {euros(of[shown])}
              </text>
            </g>
          ))}
        </svg>
      }
    >
      {!guess ? (
        <div className="stage__acts" role="group" aria-label="Your wager">
          <button type="button" className="is-main" onClick={() => setGuess("same")}>
            The same
          </button>
          <button type="button" className="is-main" onClick={() => setGuess("other")}>
            Not the same
          </button>
        </div>
      ) : (
        <>
          <p className="stage__told" role="status">
            {done ? `${guess === "other" ? "You were right." : "It looks as if it had to be."} But the longer you both go on, the closer your friend comes to one and a half times as much as you. It is the same money in another order.` : `You say: ${guess === "same" ? "the same" : "not the same"}. Let us see.`}
          </p>
          {!done && <p aria-hidden="true">{n} payments each</p>}
          {done && (
            <div className="stage__acts">
              <button type="button" onClick={() => (setGuess(null), setN(0))}>
                Once more
              </button>
            </div>
          )}
        </>
      )}
    </Stage>
  );
}
