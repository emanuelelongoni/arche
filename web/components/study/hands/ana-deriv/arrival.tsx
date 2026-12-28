"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { NAMES, VALUE, bound, exact, grows, polynomial } from "./arrive";
import "./deriv.css";

const X = (x: number) => 480 + x * 110;
const XS = Array.from({ length: 421 }, (_, j) => -4.2 + j / 50);
const RANGE = [[-2.2, 2.2], [-12, 58], [-1, 2], [-0.6, 1.4]];

/** A size in words: with decimals, or by a power of ten if it is very small or very large. */
function Size({ v }: { v: number }) {
  if (v >= 1e4) return <>more than 10<sup>{Math.floor(Math.log10(v) - 1e-9)}</sup></>;
  if (v >= 1e-4) return <>{dec(v, v < 0.01 ? 6 : 4)}</>;
  return <>less than 10<sup>−{Math.floor(-Math.log10(v) - 1e-9)}</sup></>;
}

/** Rounded up to the decimals that are shown, so that "at most" stays true. */
const up = (v: number) => (v >= 1e4 ? v : Math.ceil(v * (v < 0.01 ? 1e6 : 1e4) - 1e-6) / (v < 0.01 ? 1e6 : 1e4));

/** The centre stays at 0, and the reader takes more and more terms. Two functions are reached everywhere, one only near 0, one nowhere else. */
export default function Arrival() {
  const [i, setI] = useState(0);
  const [n, setN] = useState(3);
  const [x, setX] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const [low, high] = RANGE[i];
  const Y = (y: number) => 300 - ((clamp(y, low - 3 * (high - low), high + 3 * (high - low)) - low) / (high - low)) * 280;
  const line = (f: (v: number) => number) => `M${XS.map((v) => `${X(v).toFixed(1)} ${Y(f(v)).toFixed(1)}`).join("L")}`;
  const [value, given] = [VALUE[i](x), polynomial(i, n, x)];
  const size = Math.abs(x);
  const most = i < 2 ? bound(i as 0 | 1, n, x) : 0;
  const off = i > 1 ? Math.abs(exact(i as 2 | 3, n, x)) : 0;
  return (
    <>
      <p>
        Now the centre stays at 0. Take a place <i>x</i>, and then a higher and higher degree: <Scrub value={n} min={0} max={30} px={14} label="The degree at the centre 0" on={setN} />. Do the polynomials arrive at the function?
      </p>
      <Choose names={NAMES} at={i} on={setI} label="The function" />
      <svg ref={svg} viewBox="0 0 960 350" className="art" role="group" aria-label={`${NAMES[i]} and its polynomial of degree ${n}`}>
        <clipPath id="arrival-view"><rect x={10} y={6} width={940} height={304} /></clipPath>
        <path className="axis" d="M12 316H948" />
        <g clipPath="url(#arrival-view)">
          <path className="hop hop-a thin" d={line(VALUE[i])} />
          <path className="hop hop-b thin" d={line((v) => polynomial(i, n, v))} />
          <path className="guide" d={`M${X(x).toFixed(1)} 316V${Y(value).toFixed(1)}`} />
          <path className="error-bar" d={`M${X(x).toFixed(1)} ${Y(value).toFixed(1)}V${Y(given).toFixed(1)}`} />
        </g>
        {[-4, -2, 0, 2, 4].map((v) => (
          <text key={v} x={X(v)} y={346} textAnchor="middle">{dec(v, 0)}</text>
        ))}
        <Grip svg={svg} x={Number(X(x).toFixed(1))} y={316} now={x} min={-4} max={4} kind="a" label="The place x" move={(px) => setX(clamp(Math.round((px - 480) / 11) / 10, -4, 4))} nudge={(d) => setX(clamp(Math.round(x * 10 + d) / 10, -4, 4))} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
        <p>
          At <i>x</i> = {dec(x, 1)} the polynomial of degree {n} gives {Math.abs(given) < 1e4 ? dec(given, 4) : <>a number whose size is <Size v={Math.abs(given)} /></>}.
        </p>
        {x === 0 ? (
          <p className="big">This is the centre. Here the value is exact, for every function and every degree.</p>
        ) : i < 2 ? (
          <>
            <p className="big">The size of the error is surely {most < 1e-4 ? <Size v={most} /> : <>at most <Size v={up(most)} /></>}.</p>
            <p>{grows(i as 0 | 1, n, x) ? "Here the bound still grows with the degree, for the factorials have not caught up with the powers. Take a higher degree." : "From here on the bound sinks to 0. So the polynomials arrive, here and at every other place."}</p>
          </>
        ) : i === 2 ? (
          <>
            <p className="big">The size of the error is {off === 0.5 ? "0.5, for every degree" : <Size v={off} />}.</p>
            <p>
              {size < 1
                ? "Every further term makes it smaller by the factor x². So here the polynomials arrive."
                : size === 1
                  ? "The polynomials give 1 and 0 in turn, for ever, and the function has ½."
                  : "Every further term makes it larger by the factor x². The polynomials run away, although this function has derivatives of all orders on the whole line."}
            </p>
          </>
        ) : (
          <>
            <p className="big">The size of the error is {off < 1e-4 ? <Size v={off} /> : dec(off, 4)}. It is the whole value.</p>
            <p>All polynomials are 0, whatever the degree. They arrive nowhere but at the centre, however near to it you go.</p>
          </>
        )}
      </div>
    </>
  );
}
