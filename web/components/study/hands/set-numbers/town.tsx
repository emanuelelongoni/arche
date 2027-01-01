"use client";

import { useRef, type PointerEvent } from "react";
import { Choose, kept, place, signed } from "../kit";
import { clamp } from "../numbers";
import { count, listed } from "../set-maps/words";
import { HOUSES, ORDERS, carried, faults, journey, sign, upTo, type Town } from "./counting";
import "./town.css";

const TOWNS: (Town & { name: string })[] = [
  { name: "a circle", next: [1, 2, 3, 4, 5, 0], road: false },
  { name: "a circle further on", next: [1, 2, 3, 4, 5, 2], road: false },
  { name: "a house apart", next: [1, 2, 3, 4, 6, 5], road: true },
  { name: "a road without end", next: [1, 2, 3, 4, 5, 6], road: true },
];
const mine = kept({ next: TOWNS[1].next, road: false, order: 0 });
const X = (i: number) => 52 + i * 88;
const Y = 150;
const doors = (o: number[]) => `${o.length === 1 ? "house" : "houses"} ${listed(o)}`;

/** The reader's own town. show=order: the order is carried out, or ends in a quarrel. show=walk: the town as a picture of the numbers. */
export default function OwnTown({ show = "order" }: { show?: string }) {
  const svg = useRef<SVGSVGElement>(null);
  const held = useRef(false);
  const { next, road, order } = mine.use();
  const town = { next, road };
  const top = road ? HOUSES : HOUSES - 1;
  const send = (i: number, y: number) => mine.set({ next: next.map((v, k) => (k === i ? clamp(y, 0, top) : v)) });
  const { way, back } = journey(town);
  const { written, quarrel } = carried(town, ORDERS[order].g);
  const { home, meet, left, lost } = faults(town);
  const round = way.length - back;
  const all = show === "walk";
  /** What stands below the house x: the numbers of steps after which the walker is there. */
  const steps = (x: number) => {
    const k = x < HOUSES ? way.indexOf(x) : back < 0 ? way.length + x - HOUSES : -1;
    return k < 0 ? [] : back >= 0 && k >= back ? [k, k + round, "…"] : [k];
  };
  const chalk = (x: number) => {
    // The numbers go on along the road, if the postman comes there.
    const k = x < HOUSES || back >= 0 ? way.indexOf(x) : way.length + x - HOUSES;
    return k < 0 ? "" : signed(upTo(Math.max(0, k + 1 - written.length)).reduce(ORDERS[order].g, written[Math.min(k, written.length - 1)]));
  };
  const shown = [...upTo(HOUSES), ...(road ? [6, 7] : [])];
  const at = TOWNS.findIndex((t) => t.road === road && t.next.every((v, i) => v === next[i]));
  return (
    <>
      <p>{all ? "Your town once more. Below each house: after how many steps the walker is there." : "Your town. Pull a house sideways, and its sign points to the house below your finger."}</p>
      <Choose names={TOWNS.map((t) => t.name)} at={at} on={(i) => mine.set({ next: TOWNS[i].next, road: TOWNS[i].road })} label="A town" />
      <svg ref={svg} viewBox={`0 0 720 ${all ? 292 : 214}`} className="art town" role="group" aria-label="The houses and their signs">
        {shown.map((x) => {
          const y = sign(town, x);
          if (y > 7) return <path key={x} className="edge" d={`M${X(x) + 26} ${Y - 14}h20m-8 -5l8 5l-8 5`} />;
          const d = Math.sign(y - x);
          if (!d) return <path key={x} className="edge" d={`M${X(x) - 9} ${Y - 40}c-26 -44 44 -44 18 0m-1 -11l1 11l9 -7`} />;
          const [p, q, r] = [X(x) + 9 * d, X(y) - 9 * d, Math.abs(y - x) * 44 - 9];
          return <path key={x} className="edge" d={`M${p} ${Y - 40}A${r} ${Math.min(24 + Math.abs(y - x) * 14, 100)} 0 0 ${d > 0 ? 1 : 0} ${q} ${Y - 40}m-5 -9l5 9l5 -9`} />;
        })}
        {shown.map((x) => {
          const own = x < HOUSES;
          const end = () => (held.current = false);
          return (
            <g
              key={x}
              className="cot"
              data-off={(own ? left.includes(x) : lost) || undefined}
              data-quarrel={(!all && quarrel?.house === x) || undefined}
              transform={`translate(${X(x)} ${Y})`}
              {...(own && {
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
              <path className="wall" d="M-27 -12L0 -36L27 -12V24H-27Z" />
              {!all && (
                <text y={14} className="chalk">
                  {chalk(x)}
                </text>
              )}
              <text y={52} className="cap">
                {x}
              </text>
              {all &&
                steps(x).map((k, i) => (
                  <text key={i} y={84 + i * 25}>
                    {k}
                  </text>
                ))}
            </g>
          );
        })}
      </svg>
      {all ? (
        <div className="duo__say" style={{ "--say": "7em" } as React.CSSProperties} aria-live="polite">
          <p className="big">{back < 0 ? "No two numbers fall together." : `${way.length} is the first number that falls on an earlier one: on ${back}.`}</p>
          <p>
            {back < 0
              ? "The walk never comes back. What it sees is ℕ itself, only with other names."
              : `So ${way.length + 1} falls on ${back + 1}, and so on: from ${back} on, two numbers fall on the same house exactly if they differ by a multiple of ${round}. ${back ? `The first ${back === 1 ? "house is" : `${back} houses are`} never seen again.` : "ℕ is wound up on a circle, from its beginning on."}`}{" "}
            {(left.length > 0 || lost) && `The walk never sees ${[left.length ? doors(left) : "", lost ? "the endless road" : ""].filter(Boolean).join(" and ")}.`}
          </p>
        </div>
      ) : (
        <>
          <p style={{ marginTop: 14 }}>The order: 1 on the door of the post office, which is house 0, and then</p>
          <Choose names={ORDERS.map((o) => o.name)} at={order} on={(i) => mine.set({ order: i })} label="The order" />
          <div className="duo__say" style={{ "--say": "11em" } as React.CSSProperties} aria-live="polite">
            <p className="big">
              {quarrel ? `A quarrel at house ${quarrel.house}: ${signed(quarrel.old)} is written there, and now it should be ${signed(quarrel.now)}.` : left.length || lost ? "No quarrel, but some doors stay empty." : back < 0 ? "The order is carried out, and so is every other." : "This order is carried out. It is good luck."}
            </p>
            <ul>
              <li>{home.length ? `There is a way back: ${home.length > 1 ? "the signs" : "the sign"} of ${listed(home)} ${home.length > 1 ? "point" : "points"} to the post office.` : "No way back: this holds."}</li>
              <li>{meet.length ? `There is a meeting: ${meet.map(({ to, from }) => `${listed(from)} point to ${to}`).join("; ")}.` : "No meeting: this holds."}</li>
              <li>{left.length || lost ? `Something is left over: ${[left.length ? doors(left) : "", lost ? "the endless road" : ""].filter(Boolean).join(" and ")}.` : "Nothing left over: this holds."}</li>
            </ul>
            {!quarrel && back >= 0 && <p>The postman is back at house {way[back]} after {count(round, "step")}, and the number that is due is the one that stands there.</p>}
          </div>
        </>
      )}
    </>
  );
}
