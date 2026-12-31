"use client";

import { useEffect, useMemo, useRef, useState, type CSSProperties } from "react";
import type { DescentData, Rest } from "../../lib/faces/data";
import { Card, useData } from "./parts";
import "./descent.css";

type Colour = number[];
/** From the sky to the bottom, by depth. */
const GROUND: [number, Colour][] = [
  [0, [222, 233, 236]],
  [0.16, [240, 233, 214]],
  [0.36, [232, 176, 62]],
  [0.58, [201, 82, 38]],
  [0.78, [108, 27, 32]],
  [1, [20, 15, 13]],
];
/** Mixed as light mixes, so that no grey lies between two colours. */
function ground(depth: number): Colour {
  const i = Math.max(1, GROUND.findIndex(([d]) => d >= depth));
  const [[a, from], [b, to]] = [GROUND[i - 1], GROUND[i]];
  const part = (depth - a) / (b - a);
  return from.map((v, k) => Math.round(((v / 255) ** 2.2 * (1 - part) + (to[k] / 255) ** 2.2 * part) ** (1 / 2.2) * 255));
}
const inkOn = ([r, g, b]: Colour) => (0.3 * r + 0.59 * g + 0.11 * b > 118 ? "#140f0d" : "#fff3e0");

interface Drawn {
  height: number;
  stops: [number, string][];
  threads: { from: number; d: string }[];
}

function Strata({ all, others, which, choose }: { all: Rest[]; others: string[]; which: number; choose: (i: number) => void }) {
  const box = useRef<HTMLDivElement>(null);
  const [drawn, setDrawn] = useState<Drawn | null>(null);
  const [chosen, setChosen] = useState<{ i: number; keys: boolean } | null>(null);
  const bands = useMemo(() => {
    const deepest = Math.max(...all.map((e) => e.layer));
    return Array.from({ length: deepest + 1 }, (_, layer) => {
      const colour = ground(deepest ? layer / deepest : 0);
      return { colour: `rgb(${colour})`, ink: inkOn(colour), entries: all.flatMap((e, i) => (e.layer === layer ? [i] : [])) };
    });
  }, [all]);
  const lit = useMemo(() => {
    const on = new Set<number>();
    const todo = chosen ? [chosen.i] : [];
    while (todo.length) {
      const i = todo.pop()!;
      if (!on.has(i)) {
        on.add(i);
        todo.push(...all[i].on);
      }
    }
    return on;
  }, [all, chosen]);

  useEffect(() => {
    const room = box.current!;
    const draw = () => {
      const o = room.getBoundingClientRect();
      const places = [...room.querySelectorAll<HTMLElement>("[data-i]")].map((b) => {
        const r = b.getBoundingClientRect();
        return { i: Number(b.dataset.i), x: r.left - o.left + r.width / 2, top: r.top - o.top, bottom: r.bottom - o.top };
      });
      const at = new Map(places.map((p) => [p.i, p]));
      const stops = [...room.querySelectorAll<HTMLElement>(".band")].flatMap((b): [number, string][] => {
        const r = b.getBoundingClientRect();
        return [r.top, r.bottom].map((y) => [(y - o.top) / o.height, b.style.color]);
      });
      const threads = all.flatMap((e, from) =>
        e.on.map((to) => {
          const [a, b] = [at.get(from)!, at.get(to)!];
          const bend = Math.max(20, (b.top - a.bottom) / 2);
          return { from, d: `M${a.x} ${a.bottom}C${a.x} ${a.bottom + bend} ${b.x} ${b.top - bend} ${b.x} ${b.top}` };
        }),
      );
      setDrawn({ height: o.height, stops, threads });
    };
    const eye = new ResizeObserver(draw);
    eye.observe(room);
    return () => eye.disconnect();
  }, [all]);

  return (
    <>
      <div ref={box} className={chosen ? "descent is-chosen" : "descent"}>
        {drawn && (
          <svg aria-hidden="true">
            <defs>
              <linearGradient id="descent-ink" gradientUnits="userSpaceOnUse" x1="0" x2="0" y1="0" y2={drawn.height}>
                {drawn.stops.map(([at, colour], i) => (
                  <stop key={i} offset={at} stopColor={colour} />
                ))}
              </linearGradient>
            </defs>
            {drawn.threads.map((t, i) => (
              <path key={i} d={t.d} className={lit.has(t.from) ? "is-on" : undefined} />
            ))}
          </svg>
        )}
        <div className="descent__others" role="group" aria-label="Another theorem" style={{ background: bands[0].colour, color: bands[0].ink }}>
          {others.map((t, i) => (
            <button key={t} type="button" aria-pressed={i === which} onClick={() => choose(i)}>
              {t}
            </button>
          ))}
        </div>
        {bands.map((b, layer) => (
          <div key={layer} className="band" style={{ "--band": b.colour, background: b.colour, color: b.ink } as CSSProperties}>
            {b.entries.map((i) => (
              <button
                key={i}
                type="button"
                data-i={i}
                aria-pressed={chosen?.i === i}
                className={lit.has(i) ? "is-on" : undefined}
                onClick={(e) => setChosen(chosen?.i === i ? null : { i, keys: e.detail === 0 })}
              >
                {all[i].title}
              </button>
            ))}
          </div>
        ))}
      </div>
      <Card entry={chosen && all[chosen.i]} keys={chosen?.keys ?? false} close={() => setChosen(null)} />
    </>
  );
}

/** One theorem at the top, and under it what it rests on along one proof, down to the ground. */
export default function Descent() {
  const all = useData<DescentData>("descent");
  const [which, choose] = useState(0);
  return all && <Strata key={which} all={all[which]} others={all.map((d) => d[0].title)} which={which} choose={choose} />;
}
