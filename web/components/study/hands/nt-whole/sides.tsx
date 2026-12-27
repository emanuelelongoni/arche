"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { and, count } from "../nt-division/parts";
import { upTo } from "../nt-division/whole";
import { Axes, plus, to } from "./parts";
import { choose, factor, size, two, ways, type Z } from "./prime";
import "./whole.css";

const PRIMES = [5, 13, 17, 29, 37, 41];
const own = kept({ list: [13, 17, 0], flip: [false, false, false], z: [7, 4] as Z });
const GIVEN = [
  { name: "13 · 17", list: [13, 17, 0] },
  { name: "5 · 13 · 29", list: [5, 13, 29] },
  { name: "17 alone", list: [17, 0, 0] },
  { name: "5 · 5", list: [5, 5, 0] },
];
/** The circle with the norm n, all Gaussian integers on it, and the one that is meant. */
function Circle({ n, z, svg, children }: { n: number; z: Z; svg?: React.RefObject<SVGSVGElement | null>; children?: React.ReactNode }) {
  const R = 190;
  const u = R / Math.sqrt(n || 1);
  const on = ways(n).flatMap(([x, y]) => [[x, y], [y, x]].flatMap(([a, b]) => [1, -1].flatMap((s) => [1, -1].map((t) => [s * a, t * b]))));
  return (
    <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The Gaussian integers with the norm ${n} on their circle`}>
      <Axes />
      {n > 0 && <circle cx="230" cy="230" r={R} className="nt-ring" />}
      <path className="nt-side" d={`M230 230L${to(230 + z[0] * u)} ${to(230 - z[1] * u)}`} />
      {[...new Set(on.map(String))].map((k) => {
        const [x, y] = k.split(",").map(Number);
        return <circle key={k} cx={to(230 + x * u)} cy={to(230 - y * u)} r={6} className="nt-dot" data-on={(x === z[0] && y === z[1]) || undefined} />;
      })}
      <circle cx={to(230 + z[0] * u)} cy={to(230 - z[1] * u)} r={10} className="dot-a" />
      {children}
    </svg>
  );
}
const list = (n: number) => and(ways(n).map(([x, y]) => <span key={x} style={{ whiteSpace: "nowrap" }}>{x}² + {y}²</span>));

/** Sums of two squares: the reader chooses primes and a side for each (`sides`), or pulls a Gaussian integer and sees its factors (`factor`). */
export default function Sides({ show = "sides" }: { show?: "sides" | "factor" }) {
  const { list: primes, flip, z } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  if (show === "factor") {
    const N = size(z);
    const U = 20;
    const put = (x: number, y: number) => own.set({ z: [clamp(Math.round(x), -11, 11), clamp(Math.round(y), -11, 11)] });
    const f = N ? factor(z) : null;
    const r = Math.sqrt(N) * U;
    const others = ways(N).flatMap(([x, y]) => [[x, y], [y, x]].flatMap(([a, b]) => [1, -1].flatMap((s) => [1, -1].map((t) => `${s * a},${t * b}`))));
    const points = new Set(others).size;
    const unit = f && plus(f.unit[0], f.unit[1], "i");
    return (
      <>
        <p>Pull the number. The circle holds all Gaussian integers with the same norm.</p>
        <Choose names={["7 + 4i", "9 + 7i", "11", "5 + 5i"]} at={["7,4", "9,7", "11,0", "5,5"].indexOf(String(z))} on={(i) => own.set({ z: ([[7, 4], [9, 7], [11, 0], [5, 5]] as Z[])[i] })} label="A number to begin with" />
        <div className="duo">
          <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`${plus(z[0], z[1], "i")} and the other Gaussian integers with the norm ${N}`}>
            <defs>
              <clipPath id="nt-circle">
                <rect x="2" y="2" width="456" height="456" />
              </clipPath>
            </defs>
            <Axes />
            {upTo(23).flatMap((i) => upTo(23).map((j) => <circle key={`${i} ${j}`} cx={230 + (i - 11) * U} cy={230 + (j - 11) * U} r={2} className="nt-dot" />))}
            <g clipPath="url(#nt-circle)">
              <circle cx="230" cy="230" r={to(r)} className="nt-ring" />
              {[...new Set(others)].map((k) => {
                const [x, y] = k.split(",").map(Number);
                return <circle key={k} cx={230 + x * U} cy={230 - y * U} r={6} className="nt-dot" data-on />;
              })}
            </g>
            <Grip svg={svg} x={230 + z[0] * U} y={230 - z[1] * U} now={z[0]} says={plus(z[0], z[1], "i")} kind="b" label="The number" move={(x, y) => put((x - 230) / U, (230 - y) / U)} nudge={(k, upright) => (upright ? put(z[0], z[1] + k) : put(z[0] + k, z[1]))} />
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
            <p className="big">
              {plus(z[0], z[1], "i")} {!f ? "is divided by everything." : !f.primes.length ? "is a unit." : f.primes.length === 1 && f.primes[0].e === 1 ? "is a Gaussian prime." : "is a product:"}
            </p>
            {f && (f.primes.length > 1 || f.primes[0]?.e > 1) && (
              <p>
                {unit === "1" ? "" : unit === "−1" ? "−" : `${unit} · `}
                {f.primes.map(({ z: w, e }, i) => (
                  <span key={String(w)} style={{ whiteSpace: "nowrap" }}>
                    {i > 0 && " · "}
                    {w[1] ? `(${plus(w[0], w[1], "i")})` : w[0]}
                    {e > 1 && <sup>{e}</sup>}
                  </span>
                ))}
              </p>
            )}
            <p>
              {!f ? (
                "Zero has no factorisation into primes, and it is alone on its circle."
              ) : !f.primes.length ? (
                "The norm is 1. The four units lie on the smallest circle."
              ) : (
                <>
                  The norm is {N}.{" "}
                  {f.primes.length === 1 && f.primes[0].e === 1 ? (z[0] && z[1] ? "It is a prime number, so the number cannot be split." : `It is the square of ${Math.abs(z[0] || z[1])}, a prime that leaves the remainder 3 modulo 4.`) : ""} On the circle lie {points} Gaussian integers. {ways(N).length === 1 ? "They all give the one sum" : "They give the sums"} {list(N)}.
                </>
              )}
            </p>
          </div>
        </div>
      </>
    );
  }
  const chosen = primes.filter(Boolean);
  const w = chosen.length ? choose(chosen, flip.filter((_, i) => primes[i])) : ([1, 0] as Z);
  const n = size(w);
  const [x, y] = w.map(Math.abs).sort((a, b) => b - a);
  const all = ways(n);
  const twice = new Set(chosen).size < chosen.length;
  return (
    <>
      <p>
        Up to three primes:{" "}
        {primes.map((p, i) => (
          <span key={i}>
            {i > 0 && " · "}
            <Scrub value={PRIMES.indexOf(p)} min={-1} max={PRIMES.length - 1} px={24} label={`Prime number ${i + 1}`} show={(k) => (k < 0 ? "none" : PRIMES[k])} on={(k) => own.set({ list: primes.map((v, j) => (j === i ? (PRIMES[k] ?? 0) : v)) })} />
          </span>
        ))}
        . Touch a factor to put its mirror image into the first group.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.list) === String(primes))} on={(i) => own.set({ list: GIVEN[i].list })} label="Primes to begin with" />
      <div className="duo">
        <Circle n={n} z={w} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <div className="nt-line" style={{ minHeight: 50, marginBottom: 18 }}>
            {primes.map((p, i) => {
              if (!p) return null;
              const [a, b] = two(p)!;
              return (
                <button key={i} type="button" className="nt-flip" aria-pressed={flip[i]} aria-label={`The factor of ${p}: ${plus(a, flip[i] ? -b : b, "i")}`} onClick={() => own.set({ flip: flip.map((f, j) => (j === i ? !f : f)) })}>
                  {plus(a, flip[i] ? -b : b, "i")}
                </button>
              );
            })}
          </div>
          <p className="big">
            {n} = {x}² + {y}²
          </p>
          <p>
            {!chosen.length ? (
              "Without a prime the product is 1, and nothing is chosen."
            ) : (
              <>
                The product is {plus(w[0], w[1], "i")}. {twice ? "Two of your primes are equal. So different choices can give the same sum, and " : ""}
                {twice ? "among" : "Among"} all choices one meets {count(all.length, "sum")}: {list(n)}.
              </>
            )}
          </p>
          {chosen.length > 0 && !twice && <p>{chosen.length === 1 ? "The other choice is the mirror image, with the same squares." : `There are ${2 ** chosen.length} choices, and they form ${2 ** (chosen.length - 1)} pairs of mirror images.`}</p>}
        </div>
      </div>
    </>
  );
}
