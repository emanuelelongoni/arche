"use client";

import type { ReactNode } from "react";
import { at, CX, CY, Hold, Plane, Said, through } from "../ana-complex/plane";
import { kept } from "../kit";
import { clamp, dec } from "../numbers";
import type { Point } from "../ana-complex/loops";
import { CROSSES, formula, FOUR, go, HOME, loop, places, roots, same, SIXTEEN, type Crossing, type Trip } from "./round";
import "./pull.css";

const own = kept<{ trip: Trip }>({ trip: loop(HOME, [0, 1]) });
const [T, X] = [32, 84]; // the length of 1 in the plane of t, and in that of the roots
const NAMES = ["α", "β", "γ", "δ"];
const SPOKEN = ["alpha", "beta", "gamma", "delta"];
const ROUND = ["4", "4i", "−4", "−4i"];
const START = roots(HOME);
const BEGIN = formula(HOME);

const number = ([a, b]: Point) => {
  const [x, y] = [a, b].map((v) => Number(v.toFixed(2)));
  const short = (v: number) => dec(v, Number.isInteger(v) ? 0 : 2);
  if (y === 0) return short(x);
  const i = `${Math.abs(y) === 1 ? "" : short(Math.abs(y))}i`;
  return x === 0 ? (y < 0 ? "−" : "") + i : `${short(x)} ${y < 0 ? "−" : "+"} ${i}`;
};
const Piece = ({ c: [k, way] }: { c: Crossing }) => <span className={way < 0 ? "fo-back" : undefined}>{NAMES[k]}</span>;
const Word = ({ w }: { w: readonly Crossing[] }) => (
  <span className="fo-word">
    {w.length > 16 && "… "}
    {w.slice(-16).map((c, i) => (
      <Piece key={i} c={c} />
    ))}
  </span>
);
const list = (parts: ReactNode[]) => parts.map((p, i) => (i === 0 ? p : <span key={i}>{i === parts.length - 1 ? " and " : ", "}{p}</span>));

/** The formula of the plate. The names of the lines are those of the text beside it. */
const LINES: { name: string; is: ReactNode }[] = [
  { name: "A", is: <>√(1 − t/4)</> },
  { name: "B", is: <>ln(1 − t/4i)</> },
  { name: "C", is: <>∫ 256/(256 − t<sup>4</sup>) dt</> },
  { name: "D", is: <>√(1 − A/√(1 − i))</> },
];

/** t is pulled through its plane. The five roots of x^5 - 5x + t follow, and on demand the lines of a formula. */
export default function Pull({ show = "roots" }: { show?: "roots" | "formula" }) {
  const { trip } = own.use();
  const set = (v: Trip) => own.set({ trip: v });
  const { t, word, trail, hit } = trip;
  const x = roots(trip);
  const home = t[0] === 0 && t[1] === 0;
  const p = places(word);
  const moved = p.flatMap((q, i) => (q === i ? [] : [[i, q] as const]));
  const now = formula(trip);
  const lost = now.flatMap((v, i) => (same(v, BEGIN[i]) ? [] : [LINES[i].name]));
  const walk = (w: readonly Crossing[]) => set(w.reduce(loop, home ? trip : { ...trip, t: [0, 0] }));
  const where = moved.map(([i, q]) => `root ${i + 1} stands where root ${q + 1} began`);

  return (
    <>
      <p>
        {show === "roots"
          ? "Pull t round one of the crosses and back to the middle. The five roots follow. Or let t run by a button: α goes once round 4, β round 4i, γ round −4 and δ round −4i, all counterclockwise. A stroke means backwards."
          : "This is your t again, and now four lines of a formula go with it. Look for a trip that brings all four lines home and still moves a root."}
      </p>
      <div className="fo-two">
        <div>
          <Plane label="The plane of t, with four crosses">
            {(svg) => (
              <>
                <rect className="pl-fill" x={2} y={4} width={456} height={336} rx={14} />
                {CROSSES.map((c, k) => (
                  <g key={k} transform={`translate(${at(c, T)})`}>
                    <path className="fo-cross" d="M-6 -6L6 6M-6 6L6 -6" />
                    <text className="fo-num" x={k === 1 ? 26 : k === 3 ? 30 : 0} y={k % 2 ? 7 : 32}>
                      {ROUND[k]}
                    </text>
                  </g>
                ))}
                <circle className="pl-ring fo-start" cx={CX} cy={CY} r={8} />
                {trail.length > 1 && <path className="pl-way" d={through([...trail], T)} />}
                <Hold svg={svg} p={t} one={T} step={0.5} reach={7} keep={([a, b]) => [clamp(a, -7, 7), clamp(b, -5, 5)]} set={(q) => set(go(trip, q))} label="The coefficient t" />
              </>
            )}
          </Plane>
          <p className="lab">the plane of t</p>
        </div>
        <div>
          <Plane still label={`The five roots. ${x.map((z, i) => `Root ${i + 1} at ${number(z)}`).join(", ")}.`}>
            {() => (
              <>
                <rect className="pl-fill" x={2} y={4} width={456} height={336} rx={14} />
                {START.map((z, i) => (
                  <circle key={i} className="pl-ring fo-start" cx={+(CX + z[0] * X).toFixed(1)} cy={+(CY - z[1] * X).toFixed(1)} r={19} />
                ))}
                {x.map((z, i) => (
                  <g key={i} transform={`translate(${at(z, X)})`}>
                    <circle className={p[i] === i ? "fo-root" : "fo-root fo-root--moved"} r={14} />
                    <text className="fo-name" y={6.5}>
                      {i + 1}
                    </text>
                  </g>
                ))}
              </>
            )}
          </Plane>
          <p className="lab">
            the roots of x<sup>5</sup> − 5x + t
          </p>
        </div>
      </div>
      <div className="fo-keys" role="group" aria-label="Let t run once round a cross">
        {[1, -1].flatMap((way) =>
          NAMES.map((_, k) => (
            <button key={`${k}${way}`} type="button" aria-label={`${SPOKEN[k]}${way < 0 ? " backwards" : ""}, round ${ROUND[k]}`} onClick={() => walk([[k, way as 1 | -1]])}>
              <Piece c={[k, way as 1 | -1]} />
            </button>
          )),
        )}
      </div>
      <div className="hands__acts">
        {show === "formula" && (
          <>
            <button type="button" className="drill__link" onClick={() => walk(FOUR)}>
              four pieces
            </button>
            <button type="button" className="drill__link" onClick={() => walk(SIXTEEN)}>
              sixteen pieces
            </button>
          </>
        )}
        <button type="button" className="drill__link" onClick={() => set(HOME)}>
          begin again
        </button>
      </div>
      <Said tall={show === "roots" ? "8.5em" : "19em"}>
        {show === "formula" && (
          <table className="fo-lines">
            <thead>
              <tr>
                <th scope="col">line</th>
                <th scope="col">at the start</th>
                <th scope="col">now</th>
              </tr>
            </thead>
            <tbody>
              {LINES.map((l, i) => (
                <tr key={l.name}>
                  <th scope="row">
                    {l.name} = {l.is}
                  </th>
                  <td>{number(BEGIN[i])}</td>
                  <td className={home && !same(now[i], BEGIN[i]) ? "fo-off" : undefined}>{number(now[i])}</td>
                </tr>
              ))}
            </tbody>
          </table>
        )}
        {word.length > 0 && (
          <p>
            The trip: <Word w={word} />
          </p>
        )}
        {hit ? (
          <p className="big">Not through a cross. Two roots meet there, and afterwards nobody can say which is which.</p>
        ) : !home ? (
          <p className="big">t is under way. Bring it back to 0.</p>
        ) : word.length === 0 ? (
          <p className="big">{trail.length ? "This trip can be drawn together to the point 0. Everything is home." : "Everything is at its beginning."}</p>
        ) : show === "roots" ? (
          moved.length ? (
            <p className="big">t is back at 0, but {list(where)}.</p>
          ) : (
            <p className="big">t is back at 0, and so is every root.</p>
          )
        ) : (
          <p className="big">
            {lost.length === 0 ? "The whole formula is home. " : `Not home: ${lost.join(", ")}. `}
            {moved.length === 0 ? (lost.length ? "The roots are home." : "So are the roots.") : <>{lost.length === 0 ? "But " : "And "}{list(where)}.</>}
          </p>
        )}
      </Said>
    </>
  );
}
