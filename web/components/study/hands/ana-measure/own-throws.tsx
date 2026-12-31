"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { chance, logRatio } from "./coin";

const [W, MID] = [720, 130];
const OPENING = [..."HHTHHHTHTH"].map((c) => c === "H"); // the list at the beginning of the reading
const power = (log: number) => Math.round(log / Math.LN10);
/** The ratio in digits, or as a power of ten if it is far from 1. */
const Ratio = ({ log }: { log: number }) =>
  Math.abs(log) < Math.log(1000) ? (
    <>{dec(Math.exp(log), Math.exp(log) < 0.1 ? 3 : 2)}</>
  ) : (
    <>
      about 10<sup>{power(log) < 0 ? `−${-power(log)}` : power(log)}</sup>
    </>
  );

/** The reader throws one of the two coins as often as they like, and sees what the ratio does. */
export default function OwnThrows() {
  const [p, setP] = useState(60);
  const [fair, setFair] = useState(true);
  const [list, setList] = useState(OPENING);
  const heads = list.filter(Boolean).length;
  const log = logRatio(p / 100, heads, list.length - heads);
  const start = () => setList([]);
  const go = (n: number) => setList([...list, ...Array.from({ length: n }, () => Math.random() < (fair ? 0.5 : p / 100))].slice(0, 2000));
  let sum = 0;
  const path = list.map((h) => (sum += logRatio(p / 100, h ? 1 : 0, h ? 0 : 1)));
  const top = Math.max(2, ...path.map(Math.abs));
  const every = Math.max(1, Math.floor(list.length / 360));
  const line = [0, ...path].flatMap((v, i, all) => (i % every && i < all.length - 1 ? [] : [`${(20 + (i / Math.max(20, list.length)) * (W - 40)).toFixed(1)} ${(MID - (v / top) * 110).toFixed(1)}`]));
  const u = chance(log);
  return (
    <>
      <p>
        The loaded coin shows heads with the chance{" "}
        <Scrub
          value={p}
          min={5}
          max={95}
          px={5}
          label="The chance of heads for the loaded coin, in hundredths"
          show={(v) => dec(v / 100)}
          on={(v) => {
            setP(v);
            start();
          }}
        />
        . You begin with the list from above. Decide which coin is thrown from now on, and throw.
      </p>
      <Choose
        names={["throw the fair coin", "throw the loaded one"]}
        at={fair ? 0 : 1}
        on={(i) => {
          setFair(!i);
          start();
        }}
        label="The coin that is thrown"
      />
      <svg viewBox={`0 0 ${W} 262`} className="art" role="img" aria-label={`The logarithm of the ratio after 0 to ${list.length} throws`}>
        <path className="axis" d={`M20 ${MID}H${W - 20}`} />
        <path className="hop hop-a" strokeLinejoin="round" d={`M${line.join("L")}`} />
        <text x={20} y={26} data-start="">
          speaks for the loaded coin
        </text>
        <text x={20} y={250} data-start="">
          speaks for the fair one
        </text>
      </svg>
      <p className="hands__acts">
        {[1, 10, 100].map((n) => (
          <button key={n} type="button" className="drill__link" disabled={list.length >= 2000} onClick={() => go(n)}>
            {n === 1 ? "Throw once" : `Throw ${n} times`}
          </button>
        ))}
        <button type="button" className="drill__link" disabled={!list.length} onClick={start}>
          Begin again
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em", "--say-narrow": "15em" } as React.CSSProperties}>
        <p className="big">
          {list.length ? (
            <>
              {heads} heads in {list.length} {list.length === 1 ? "throw" : "throws"}. The ratio is <Ratio log={log} />.
            </>
          ) : (
            "No throw yet. The ratio is 1."
          )}
        </p>
        <p>
          {p === 50
            ? "Both coins are the same now. The ratio is 1 for every list, and one coin has a density for the other, also for endless lists."
            : `If both coins were equally likely at the beginning, it is the loaded one with the chance u = ${u > 0.0005 && u < 0.9995 ? dec(u, 3) : u < 0.5 ? "0.000…" : "0.999…"}.`}
          {p !== 50 && list.length >= 100 && (Math.abs(log) > 3 ? ` The ratio is far from 1, and with more throws it will ${fair ? "almost surely go to 0" : "almost surely grow without bound"}. But over all lists of this length its average for the fair coin is still 1.` : " The two coins are hard to tell apart. Throw on.")}
        </p>
      </div>
    </>
  );
}
