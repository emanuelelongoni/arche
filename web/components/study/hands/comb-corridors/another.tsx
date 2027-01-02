"use client";

import { useMemo, useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { cube, nested, neighbours, stepTo, trip, type Net } from "./nets";
import "./walk.css";

const MAPS: { name: string; net: Net }[] = [
  { name: "a cube", net: cube },
  { name: "10 towns", net: nested(1) },
  { name: "16 towns", net: nested(2) },
];

/** One round trip is given. The reader looks for another one over the same first road, town by town. */
export default function Another() {
  const [which, choose] = useState(1);
  const { net } = MAPS[which];
  const { next, given } = useMemo(() => ({ next: neighbours(net), given: trip(net) }), [net]);
  const start = [net.from, net.first];
  const [path, set] = useState(start);
  const end = path[path.length - 1];
  const full = path.length === given.length;
  const home = full && next[end].includes(net.from);
  const on = next[end].filter((t) => !path.includes(t));
  const at = (t: string) => net.at[t].join(" ");
  const line = (ts: string[]) => `M${ts.map(at).join("L")}`;
  const left = given.length - path.length;
  const [big, small] = home
    ? path.join() === given.join()
      ? ["This is the trip you had.", "Go back a few towns and leave it somewhere."]
      : ["A second round trip!", "It uses the same first road, and it is not the one that was given."]
    : full
      ? ["Every town, but no way home.", "From the red town no road leads to the large black one. Go back a few towns."]
      : on.length
        ? [`${left === 1 ? "One town is" : `${left} towns are`} still to be visited.`, "Choose the next town among the rings. To go back, choose a town on your way."]
        : ["A dead end.", `No road leads on to a new town, and ${left === 1 ? "one is" : `${left} are`} still missing. To go back, choose a town on your way.`];

  return (
    <>
      <Choose
        names={MAPS.map((m) => m.name)}
        at={which}
        on={(k) => {
          choose(k);
          set([MAPS[k].net.from, MAPS[k].net.first]);
        }}
        label="The map"
      />
      <div className="duo duo--even">
        <svg viewBox="-230 -262 460 400" className="art art--square towns" role="group" aria-label={`A map of ${given.length} towns with a round trip that is given, and your own way, which has come to ${path.length} towns`}>
          {net.roads.map(([a, b]) => (
            <path key={a + b} className="road" d={`M${at(a)}L${at(b)}`} />
          ))}
          <path className="given" d={`${line(given)}Z`} />
          <path className="way" d={line(path)} />
          {home && <path className="close" d={line([end, net.from])} />}
          {given.map((t, k) => {
            const open = on.includes(t);
            const back = path.indexOf(t) > 0 && t !== end;
            const press = () => set(stepTo(next, path, t));
            const dot = <circle className={t === net.from ? "town town--start" : "town"} r={t === net.from ? 9 : 4} />;
            if (!open && !back)
              return (
                // The focus stays at the end of the way, so that the tab key goes on from there.
                <g key={t} transform={`translate(${at(t)})`} tabIndex={t === end ? -1 : undefined}>
                  {t === end ? <circle className="dot-b" r={8} style={{ fill: "var(--other)" }} /> : dot}
                </g>
              );
            return (
              <g
                key={t}
                className={open ? "door" : "trod"}
                role="button"
                tabIndex={0}
                aria-label={open ? `On to town ${k + 1}` : `Back to town ${k + 1}`}
                transform={`translate(${at(t)})`}
                onClick={press}
                onKeyDown={(e) => {
                  if (e.key !== "Enter" && e.key !== " ") return;
                  e.preventDefault();
                  press();
                }}
              >
                <circle className="hit" r={20} />
                {open ? <circle r={8} /> : dot}
              </g>
            );
          })}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as CSSProperties}>
            <p className="big">{big}</p>
            <p>{small}</p>
          </div>
          <p className="lab">Dashed: the round trip that is given.</p>
          <p className="hands__acts">
            <button type="button" className="drill__link" disabled={path.length === 2} onClick={() => set(start)}>
              Begin again
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
