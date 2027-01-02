"use client";

import { useMemo, useRef, useState, type CSSProperties } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { corridor, cube, depth, doors, neighbours, nested, turned, visits, type Net, type Room } from "./nets";
import "./walk.css";

type Kind = { name: string; net: Net; n: number };
const inside = (n: number): Kind => ({ name: `${6 * n + 4} towns`, net: nested(n), n });
const PLAIN: Kind[] = [inside(0), { name: "a cube", net: cube, n: -1 }, inside(1), inside(2)];
const DEEP: Kind[] = [inside(1), inside(2), inside(3), inside(4)];

const count = (k: number, one: string, many = `${one}s`) => `${k === 1 ? "one" : k} ${k === 1 ? one : many}`;
const [LEFT, WIDE, FLOOR, STEP] = [16, 928, 128, 22];

/** The reader bends the end of a path again and again. With show="depth" the page also draws how deep the end lies in nets within nets. With show="turn" each round trip can also be walked from backwards. */
export default function Walk({ show }: { show?: string }) {
  const turns = show === "turn";
  const deep = show === "depth" || turns;
  const kinds = deep ? DEEP : PLAIN;
  const [which, choose] = useState(deep ? 1 : 2);
  const [i, set] = useState(0);
  // The round trip from which this walk begins, if it is not the given one, and the lengths of the walks before.
  const [start, from] = useState<Room>();
  const [before, keep] = useState<number[]>([]);
  const strip = useRef<SVGSVGElement>(null);
  const { net, n } = kinds[which];
  const { next, rooms } = useMemo(() => ({ next: neighbours(net), rooms: corridor(net, start) }), [net, start]);
  const last = rooms.length - 1;
  const room = rooms[i];
  const end = room[room.length - 1];
  const at = (t: string) => net.at[t].join(" ");
  // Of the two doors one leads to the next room and one to the room before.
  const leads = doors(next, room).map((x) => {
    const then = room[room.indexOf(x) + 1];
    return { x, to: i < last && rooms[i + 1][room.length - 1] === then && rooms[i + 1].indexOf(x) === room.indexOf(x) ? i + 1 : i - 1 };
  });
  const depths = useMemo(() => rooms.map((r) => depth(r[r.length - 1], n)), [rooms, n]);
  const blocks = visits(depths, n);
  const closed = i === 0 || i === last;
  const X = (k: number) => Math.round((LEFT + (WIDE * k) / last) * 10) / 10;
  const Y = (d: number) => FLOOR - STEP * (d - 0.2);

  return (
    <>
      <Choose
        names={kinds.map((k) => k.name)}
        at={which}
        on={(k) => {
          choose(k);
          set(0);
          from(undefined);
          keep([]);
        }}
        label="The net"
      />
      <div className="duo duo--even">
        <svg viewBox="-230 -262 460 400" className="art art--square towns" role="group" aria-label={`A net of ${room.length} towns. A path through all of them, and ${count(leads.length, "door")} at its end`}>
          {deep && <circle className="inmost" r={(235 * 2.5) / (2 * n + 1)} />}
          {net.roads.map(([a, b]) => (
            <path key={a + b} className="road" d={`M${at(a)}L${at(b)}`} />
          ))}
          <path className="way" d={`M${room.map(at).join("L")}`} />
          {closed && <path className="close" d={`M${at(end)}L${at(net.from)}`} />}
          {leads.map(({ x }) => (
            <path key={x} className="ajar" d={`M${at(end)}L${at(x)}`} />
          ))}
          {room.map((t) => (
            <circle key={t} className={t === net.from ? "town town--start" : "town"} cx={net.at[t][0]} cy={net.at[t][1]} r={t === net.from ? 9 : 4} />
          ))}
          <circle className="dot-b" cx={net.at[end][0]} cy={net.at[end][1]} r={8} style={{ fill: "var(--other)" }} />
          {leads.map(({ x, to }) => {
            const press = () => set(to);
            return (
              <g
                key={x}
                className={to > i ? "door" : "door door--back"}
                role="button"
                tabIndex={0}
                aria-label={to > i ? "The door further on" : "The door back"}
                transform={`translate(${at(x)})`}
                onClick={press}
                onKeyDown={(e) => {
                  if (e.key !== "Enter" && e.key !== " ") return;
                  e.preventDefault();
                  press();
                }}
              >
                <circle className="hit" r={20} />
                <circle r={8} />
              </g>
            );
          })}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
            <p className="big">
              {i === 0 ? (start ? "This is that round trip, begun the other way round." : "This is the round trip that is given.") : i === last ? `This is ${turns ? "another" : "a second"} round trip, after ${count(last, "door")}.` : `You have gone through ${count(i, "door")}.`}
            </p>
            <p>
              {closed
                ? `Without the red road it is a path from the large black town to the red one. ${i ? "No door leads on." : "One door is open, at the red ring."}`
                : "A path through all towns, and no road leads from its end to its beginning. The red ring leads on, the grey one back."}
              {deep && ` On the whole way the end of the path comes into the innermost piece ${blocks.length === 1 ? "once" : `${blocks.length} times`}.`}
            </p>
          </div>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={i === last} onClick={() => set(i + 1)}>
              One door further
            </button>
            <button type="button" className="drill__link" disabled={i === last} onClick={() => set(last)}>
              Walk to the end
            </button>
            <button type="button" className="drill__link" disabled={i === 0} onClick={() => set(0)}>
              {turns ? "Back to the beginning of this walk" : "Back to the first round trip"}
            </button>
            {turns && (
              <button
                type="button"
                className="drill__link"
                disabled={!closed}
                onClick={() => {
                  if (i === last) keep([...before, last]);
                  from(turned(room));
                  set(0);
                }}
              >
                Turn this trip round
              </button>
            )}
          </p>
          {before.length > 0 && <p className="lab">Doors of the walks before: {before.join(", ")}.</p>}
        </div>
      </div>
      {deep && (
        <svg ref={strip} viewBox="0 0 960 152" className="art deepness" role="group" aria-label={`How deep the end of the path lies in each of the ${rooms.length} rooms`}>
          {blocks.map(([from, to]) => (
            <rect key={from} className="in" x={X(from - 0.5)} y={6} width={X(to + 0.5) - X(from - 0.5)} height={FLOOR - 6} />
          ))}
          <path className="axis" d={`M${LEFT} ${FLOOR + 6}H${LEFT + WIDE}`} />
          <path className="run" d={`M${depths.map((d, k) => `${X(k)} ${Y(d)}`).join("L")}`} />
          <Grip svg={strip} x={X(i)} y={Y(depths[i])} now={i} min={0} max={last} kind="a" label="The room" move={(x) => set(clamp(Math.round(((x - LEFT) / WIDE) * last), 0, last))} nudge={(d) => set(clamp(i + d, 0, last))} />
        </svg>
      )}
    </>
  );
}
