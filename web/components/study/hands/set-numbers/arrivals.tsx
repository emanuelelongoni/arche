"use client";

import { useRef, useState, type PointerEvent } from "react";
import { Choose, kept, place, signed } from "../kit";
import { clamp } from "../numbers";
import { HOUSES, sign, upTo, type Town } from "./counting";
import { INSTRUCTIONS, remembered, told, walkers } from "./remembered";
import "./town.css";

const TOWNS: (Town & { name: string })[] = [
  { name: "a circle", next: [1, 2, 3, 4, 5, 0], road: false },
  { name: "a circle further on", next: [1, 2, 3, 4, 5, 2], road: false },
  { name: "a road without end", next: [1, 2, 3, 4, 5, 6], road: true },
];
const mine = kept({ next: TOWNS[1].next, road: false });
const X = (i: number) => 52 + i * 88;
const Y = 150;
const WALL = "M-27 -12L0 -36L27 -12V24H-27Z";

/** The sign of one house as an arrow over the roofs, `pitch` from house to house. */
function Sign({ x, y, pitch }: { x: number; y: number; pitch: number }) {
  const at = (i: number) => 52 + i * pitch;
  const d = Math.sign(y - x);
  if (!d) return <path className="edge" d={`M${at(x) - 9} ${Y - 40}c-26 -44 44 -44 18 0m-1 -11l1 11l9 -7`} />;
  const [p, q, r] = [at(x) + 9 * d, at(y) - 9 * d, (Math.abs(y - x) * pitch) / 2 - 9];
  return <path className="edge" d={`M${p} ${Y - 40}A${r} ${Math.min(24 + Math.abs(y - x) * 14, 100)} 0 0 ${d > 0 ? 1 : 0} ${q} ${Y - 40}m-5 -9l5 9l5 -9`} />;
}

/** The reader's own town. Without more: an instruction goes through it, or two values meet. show=remember: each house remembers where one came from. show=two: two walkers find the house with two origins. */
export default function Arrivals({ show = "try" }: { show?: string }) {
  return show === "remember" ? <Remember /> : show === "two" ? <Two /> : <Try />;
}

function Try() {
  const svg = useRef<SVGSVGElement>(null);
  const held = useRef(false);
  const [which, choose] = useState(0);
  const { next, road } = mine.use();
  const town = { next, road };
  const top = road ? HOUSES : HOUSES - 1;
  const send = (i: number, y: number) => mine.set({ next: next.map((v, k) => (k === i ? clamp(y, 0, top) : v)) });
  const it = INSTRUCTIONS[which];
  const { way, back, written, clash } = told(town, it);
  const chalk = (x: number) => {
    const k = x < HOUSES || back >= 0 ? way.indexOf(x) : way.length + x - HOUSES;
    return k < 0 ? "" : signed(upTo(k).reduce(it.g, it.first));
  };
  const shown = [...upTo(HOUSES), ...(road ? [6, 7] : [])];
  const at = TOWNS.findIndex((t) => t.road === road && t.next.every((v, i) => v === next[i]));
  const missed = shown.some((x) => !chalk(x));
  return (
    <>
      <p>
        Your town. Pull a house sideways, and its sign points to the house below your finger. Look for a town that bears the second instruction and neither of the others.
      </p>
      <Choose names={TOWNS.map((t) => t.name)} at={at} on={(i) => mine.set({ next: TOWNS[i].next, road: TOWNS[i].road })} label="A town" />
      <svg ref={svg} viewBox="0 0 720 214" className="art town" role="group" aria-label="The houses and their signs">
        {shown.map((x) => (sign(town, x) > 7 ? <path key={x} className="edge" d={`M${X(x) + 26} ${Y - 14}h20m-8 -5l8 5l-8 5`} /> : <Sign key={x} x={x} y={sign(town, x)} pitch={88} />))}
        {shown.map((x) => {
          const end = () => (held.current = false);
          return (
            <g
              key={x}
              className="cot"
              data-off={!chalk(x) || undefined}
              data-quarrel={clash?.house === x || undefined}
              transform={`translate(${X(x)} ${Y})`}
              {...(x < HOUSES && {
                role: "slider",
                tabIndex: 0,
                "aria-label": `The sign of house ${x}`,
                "aria-valuenow": next[x],
                "aria-valuemin": 0,
                "aria-valuemax": top,
                onPointerDown: (e: PointerEvent<SVGGElement>) => {
                  held.current = true;
                  e.currentTarget.setPointerCapture(e.pointerId);
                },
                onPointerMove: (e: PointerEvent) => held.current && send(x, Math.round((place(svg.current!, e).x - X(0)) / 88)),
                onPointerUp: end,
                onPointerCancel: end,
                onKeyDown: (e: React.KeyboardEvent) => {
                  const d = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[e.key];
                  if (!d) return;
                  e.preventDefault();
                  send(x, next[x] + d);
                },
              })}
            >
              <rect x={-43} y={-44} width={86} height={104} className="hit" />
              <path className="wall" d={WALL} />
              <text y={14} className="chalk">
                {chalk(x)}
              </text>
              <text y={52} className="cap">
                {x}
              </text>
            </g>
          );
        })}
      </svg>
      <Choose names={INSTRUCTIONS.map((o) => o.name)} at={which} on={choose} label="The instruction" />
      <div className="duo__say" style={{ "--say": "8.5em" } as React.CSSProperties} aria-live="polite">
        <p>{it.says}</p>
        <p className="big">{clash ? `Two values are due at house ${clash.house}: ${signed(clash.old)} and ${signed(clash.now)}.` : "The walk never brings two values to one house."}</p>
        <p>
          {clash
            ? `The ${signed(clash.old)} ${clash.from < 0 ? "is the first value" : `came from house ${clash.from}`}, and the ${signed(clash.now)} comes from house ${clash.sender}.`
            : back >= 0
              ? `It comes back to house ${way[back]} with the value ${signed(written[back])}, and this is what stands there.`
              : "It never comes back to a house."}
          {missed && " At the houses with dashed walls it never arrives, and what must stand there is not asked here."}
        </p>
      </div>
    </>
  );
}

const SMALL: (Town & { name: string })[] = [
  { name: "one house", next: [0, 2, 3, 4, 5, 0], road: false },
  { name: "a circle of three", next: [1, 2, 0, 4, 5, 0], road: false },
];
const MOST = 3;

function Remember() {
  const own = mine.use();
  const [{ which, times }, set] = useState({ which: SMALL.length, times: 0 });
  const town = SMALL[which] ?? own;
  const { homes, back } = remembered(town, times, 9);
  const endless = back < 0;
  const round = homes.length - back;
  return (
    <>
      <p>Let each house remember where one came from. What changes each time, and what does not? Houses that the walk never reaches are left out.</p>
      <Choose names={[...SMALL.map((t) => t.name), "your town"]} at={which} on={(i) => set({ which: i, times: 0 })} label="A town" />
      <svg viewBox="0 0 720 280" className="art town" role="img" aria-label={endless ? "A road without end" : `${homes.length} houses. The sign of the last one leads to house number ${back + 1} of the walk`}>
        {homes.map((_, k) => (k < homes.length - 1 ? <Sign key={k} x={k} y={k + 1} pitch={77} /> : endless ? null : <Sign key={k} x={k} y={back} pitch={77} />))}
        {homes.map(({ house, from }, k) => (
          <g key={k} className="cot" data-quarrel={k === back || undefined} transform={`translate(${52 + k * 77} ${Y})`}>
            <path className="wall" d={WALL} />
            <text y={14} className="chalk">
              {house}
            </text>
            {from.map((x, i) => (
              <text key={i} y={52 + i * 27}>
                {x === "nobody" ? "–" : x}
              </text>
            ))}
          </g>
        ))}
      </svg>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={times === MOST} onClick={() => set({ which, times: times + 1 })}>
          Remember
        </button>
        <button type="button" className="btn" disabled={!times} onClick={() => set({ which, times: times - 1 })}>
          Forget
        </button>
      </p>
      <div className="duo__say" style={{ "--say": "9em" } as React.CSSProperties} aria-live="polite">
        <p className="big">
          {endless
            ? times ? "Nothing has been gained." : "A road without end."
            : `${homes.length === 1 ? "1 house" : `${homes.length} houses`}: ${back || "none"} before the circle, and ${round} in it.`}
        </p>
        <p>
          {endless
            ? times ? "Each house has only one origin, so what it remembers was known before." : "Let its houses remember."
            : back
              ? "At the house with the strong frame one can arrive from two houses. If it remembers from which, it becomes two."
              : "The house with the strong frame is the first one, and still a sign leads to it. If it remembers, it becomes two."}
          {times > 0 && " Below each house: where one comes from, with the last house on top. A dash means that one comes from nobody."}
        </p>
      </div>
    </>
  );
}

function Two() {
  const own = mine.use();
  const [{ which, k, of }, set] = useState({ which: 2, k: 0, of: own });
  const town = [TOWNS[0], TOWNS[2], own][which];
  // Whoever pulls at a sign of the town further up begins anew here.
  const moves = which === 2 && of !== own ? 0 : k;
  const { slow, quick, phase } = walkers(town, moves);
  const shown = upTo(town.road ? 8 : HOUSES);
  const go = (n: number) => set({ which, k: n, of: own });
  return (
    <>
      <p>At each move the slow one takes one step, and the quick one two. Let them go until they stand together.</p>
      <Choose names={["a circle", "a road without end", "your town"]} at={which} on={(i) => set({ which: i, k: 0, of: own })} label="A town" />
      <svg viewBox="0 0 720 250" className="art town" role="img" aria-label={`The slow one is at house ${slow}, and the quick one at house ${quick}`}>
        {shown.map((x) => (sign(town, x) > 7 ? <path key={x} className="edge" d={`M${X(x) + 26} ${Y - 14}h20m-8 -5l8 5l-8 5`} /> : <Sign key={x} x={x} y={sign(town, x)} pitch={88} />))}
        {shown.map((x) => (
          <g key={x} className="cot" data-quarrel={(phase === "found" && x === slow) || undefined} transform={`translate(${X(x)} ${Y})`}>
            <path className="wall" d={WALL} />
            <text y={14} className="cap">
              {x}
            </text>
            {x === slow && <text y={54}>slow</text>}
            {x === quick && <text y={84}>quick</text>}
          </g>
        ))}
      </svg>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={phase === "found"} onClick={() => go(moves + 1)}>
          {phase === "met" ? "The slow one goes back" : "One move"}
        </button>
        <button type="button" className="btn" disabled={!moves} onClick={() => go(0)}>
          Begin again
        </button>
      </p>
      <div className="duo__say" style={{ "--say": "6.5em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{moves === 0 ? "Both stand at house 0." : slow === quick ? `They stand together at house ${slow}.` : `The slow one is at house ${slow}, and the quick one at house ${quick}.`}</p>
        <p>
          {phase === "met"
            ? "This was the first meeting."
            : phase === "again"
              ? "Now both take one step at each move."
              : phase === "found"
                ? "This is the second meeting."
                : moves > 0 && "They have not met so far."}
        </p>
      </div>
    </>
  );
}
