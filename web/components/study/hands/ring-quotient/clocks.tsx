"use client";

import { Choose, Scrub, kept } from "../kit";
import { divides, gcd, mod, upTo } from "./integers";
import "./cells.css";
import "./clocks.css";

/** The reader's own ring Z/m, a second one Z/n, and how many ones have been added. */
export const own = kept({ m: 12, n: 8, k: 9 });
const GIVEN = [
  { m: 12, n: 8 },
  { m: 12, n: 4 },
  { m: 4, n: 6 },
  { m: 4, n: 2 },
];

function Clock({ size, at, name, off }: { size: number; at: number; name: string; off: boolean }) {
  const spot = (k: number, r: number) => [200 + r * Math.sin((2 * Math.PI * k) / size), 176 - r * Math.cos((2 * Math.PI * k) / size)].map((v) => v.toFixed(1));
  const [x, y] = spot(at, 96);
  return (
    <svg viewBox="0 0 400 372" className="art art--square" role="img" aria-label={`${name}, at ${at}`}>
      <circle cx={200} cy={176} r={124} className="face" />
      {upTo(size).map((k) => {
        const [[cx, cy], [tx, ty]] = [spot(k, 124), spot(k, 153)];
        return (
          <g key={k}>
            <circle cx={cx} cy={cy} r={k === at ? 9 : 5} className="face-dot" data-on={k === at || undefined} />
            {(size <= 12 || k % 2 === 0) && (
              <text x={tx} y={Number(ty) + 6}>
                {k}
              </text>
            )}
          </g>
        );
      })}
      <path d={`M200 176L${x} ${y}`} className="hand" data-off={off || undefined} />
      <text x={200} y={366} className="cap">
        {name}
      </text>
    </svg>
  );
}

/** Ones are added in both rings. When the first is back at 0, a ring map needs the second to be there too. */
export default function Clocks() {
  const { m, n, k } = own.use();
  const [x, y] = [mod(k, m), mod(k, n)];
  const there = divides(n, m);
  const bad = k > 0 && x === 0 && y !== 0;
  return (
    <>
      <p>
        I add <Scrub value={k} min={0} max={48} label="How many ones are added" on={(v) => own.set({ k: v })} /> {k === 1 ? "one" : "ones"}, on the left modulo{" "}
        <Scrub value={m} min={1} max={24} label="The first modulus" on={(v) => own.set({ m: v })} /> and on the right modulo <Scrub value={n} min={1} max={24} label="The second modulus" on={(v) => own.set({ n: v })} />.
      </p>
      <Choose names={GIVEN.map((g) => `${g.m} and ${g.n}`)} at={GIVEN.findIndex((g) => g.m === m && g.n === n)} on={(i) => own.set({ ...GIVEN[i], k: GIVEN[i].m - 3 })} label="Two moduli to begin with" />
      <div className="duo duo--even">
        <Clock size={m} at={x} name={`ℤ/${m}`} off={false} />
        <Clock size={n} at={y} name={`ℤ/${n}`} off={bad} />
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{bad ? `Back at 0 on the left, and at ${y} on the right. So no ring map goes from left to right.` : `${k} ${k === 1 ? "one is" : "ones are"} ${x} on the left and ${y} on the right.`}</p>
        <p>
          {bad ? (
            `It would have to send 0 to ${y}.`
          ) : there ? (
            k >= m || k === 0 ? (
              `Whenever the left hand is at 0, the right one is too, for ${m} is a multiple of ${n}. So sending the left hand to the right one is a ring map. ${m / n === 1 ? "It loses nothing." : `It sends ${m / n} elements to 0.`}`
            ) : (
              `A ring map from left to right must send ${x} to ${y}. Go on until the left hand is back at 0.`
            )
          ) : k > 0 && x === 0 ? (
            `Now both hands are at 0. But the left one was there before, after ${m} ${m === 1 ? "one" : "ones"}, and then the right one stood at ${mod(m, n)}. So there is no ring map from left to right.`
          ) : (
            `A ring map from left to right would have to send ${x} to ${y}. Go on until the left hand is back at 0.`
          )}
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => own.set({ k: Math.min(48, k + 1) })}>
          Add one more
        </button>
        <button type="button" className="drill__link" onClick={() => own.set({ k: m })}>
          Go to {m} ones
        </button>
      </p>
    </>
  );
}

const cosets = (n: number) => `${n} ${n === 1 ? "coset" : "cosets"}`;
/** An ideal of Z goes down to the reader's ring Z/m, and comes up again. */
export function DownUp() {
  const { m, n: d } = own.use();
  const g = gcd(m, d);
  const back = g === d;
  return (
    <>
      <p>
        Your ring from the beginning is ℤ/<Scrub value={m} min={1} max={24} label="The modulus" on={(v) => own.set({ m: v })} />. Send the multiples of{" "}
        <Scrub value={d} min={1} max={24} label="The ideal above" on={(v) => own.set({ n: v })} /> down, and see what comes up again.
      </p>
      <div className="places" style={{ "--n": 13, "--few": 7 } as React.CSSProperties}>
        {upTo(26).map((k) => (
          <span key={k} data-on={k % d === 0 ? "full" : k % g === 0 ? "part" : undefined}>
            {k}
          </span>
        ))}
      </div>
      <p className="lab" style={{ margin: "10px 0 6px" }}>
        above: integers. Below: their cosets modulo {m}
      </p>
      <div className="places" style={{ "--n": 13, "--few": 7 } as React.CSSProperties}>
        {upTo(m).map((k) => (
          <span key={k} data-on={k % g === 0 ? "full" : undefined}>
            {k}
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">{back ? `The multiples of ${d} go down, and the same ones come up.` : `The multiples of ${d} go down, and more comes up: ${g === 1 ? "all integers" : `all multiples of ${g}`}.`}</p>
        <p>
          {back
            ? `They contain ${m}. Below they are an ideal with ${m / g === 1 ? "one element" : `${m / g} elements`}, and if this is set to zero too, ${cosets(g)} ${g === 1 ? "is" : "are"} left, as in ℤ/${g}.`
            : `They do not contain ${m}, which becomes zero below. So the multiples of ${d} and ${m} come up together. The two ideals ${d}ℤ and ${g === 1 ? "" : g}ℤ look the same from below.`}
        </p>
      </div>
    </>
  );
}
