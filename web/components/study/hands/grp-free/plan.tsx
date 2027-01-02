"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { PLANS, generator, rings, spans, walk } from "./plans";
import { Word } from "./word";
import "./free.css";

const LONG = 12;
const n1 = (v: number) => v.toFixed(1);

/** The curve of an arrow, its head in the middle, and the place of its letter. */
const draw = (p: number[], q: number[], bend: number) => {
  if (p === q) {
    // a loop: bend is its direction in degrees, 0 to the right and 180 to the left
    const s = bend === 0 ? 1 : -1;
    const [x, y] = p;
    return { d: `M${x} ${y}C${x + s * 78} ${y - 58} ${x + s * 78} ${y + 58} ${x} ${y}`, head: [x + s * 58.5, y, 0, 1], text: [x + s * 42, y + 6] };
  }
  const [dx, dy] = [q[0] - p[0], q[1] - p[1]];
  const l = Math.hypot(dx, dy);
  const [nx, ny] = [dy / l, -dx / l];
  const c = [(p[0] + q[0]) / 2 + 2 * bend * nx, (p[1] + q[1]) / 2 + 2 * bend * ny];
  const m = [(p[0] + q[0]) / 2 + bend * nx, (p[1] + q[1]) / 2 + bend * ny];
  const s = bend < 0 ? -1 : 1;
  return { d: `M${p.join(" ")}Q${n1(c[0])} ${n1(c[1])} ${q.join(" ")}`, head: [m[0], m[1], dx / l, dy / l], text: [m[0] + 16 * s * nx, m[1] + 16 * s * ny + 6] };
};

/** The plan of a subgroup. The reader chooses a tree, gets the generators, and walks a word. */
export default function PlanOf() {
  const [n, go] = useState(0);
  const [tree, plant] = useState<number[]>(PLANS[0].tree);
  const [w, put] = useState("baBBab");
  const [no, refuse] = useState(false);
  const p = PLANS[n];
  const full = spans(p, tree);
  const { steps, at } = walk(p, w);
  const outside = p.arrows.map((_, k) => k).filter((k) => !tree.includes(k));
  const names = "uvwxyz";
  const press = (k: number) => {
    const on = tree.includes(k);
    const bad = !on && rings(p, tree, k);
    refuse(bad);
    if (!bad) plant(on ? tree.filter((j) => j !== k) : [...tree, k]);
  };
  const said = full ? steps.filter((s) => !tree.includes(s.k)).map((s) => ({ c: names[outside.indexOf(s.k)], up: s.forwards })) : [];
  return (
    <>
      <Choose names={PLANS.map((q) => q.name)} at={n} on={(i) => (go(i), plant(PLANS[i].tree), refuse(false), put("baBBab"))} label="Which plan" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square plan" role="group" aria-label="The points and arrows of the plan. Press an arrow to put it into the tree or to take it out">
          {p.arrows.map((a, k) => {
            const { d, head: [x, y, u, v], text } = draw(p.points[a.from], p.points[a.to], a.bend);
            const on = tree.includes(k);
            return (
              <g
                key={`${n}-${k}`}
                role="button"
                tabIndex={0}
                aria-pressed={on}
                aria-label={`Arrow ${a.x} from point ${a.from + (p.first ?? 1)} to point ${a.to + (p.first ?? 1)}`}
                className={`plan__arrow plan__arrow--${a.x} ${on ? "plan__arrow--tree" : ""}`}
                onClick={() => press(k)}
                onKeyDown={(e) => {
                  if (e.key !== "Enter" && e.key !== " ") return;
                  e.preventDefault();
                  press(k);
                }}
              >
                <path className="plan__hit" d={d} />
                <path className="plan__line" d={d} />
                <path className="plan__line plan__head" d={`M${n1(x - 7 * u - 6 * v)} ${n1(y - 7 * v + 6 * u)}L${n1(x + 3 * u)} ${n1(y + 3 * v)}L${n1(x - 7 * u + 6 * v)} ${n1(y - 7 * v - 6 * u)}`} />
                <text x={n1(text[0])} y={n1(text[1])}>
                  {a.x}
                </text>
              </g>
            );
          })}
          {p.points.map(([x, y], i) => (
            <g key={i} className={i === at ? "plan__point plan__point--here" : "plan__point"}>
              <circle cx={x} cy={y} r={14} />
              <text x={x} y={y + 6}>
                {i + (p.first ?? 1)}
              </text>
            </g>
          ))}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            {p.says && <p>{p.says}</p>}
            {full ? (
              <>
                <p>The {tree.length === 1 ? "thick arrow is a tree" : "thick arrows form a tree"} that reaches every point. The others give a free basis. The underlined letter is that of the arrow:</p>
                <p className="plan__basis">
                  {outside.map((k, i) => (
                    <span key={k}>
                      <i>{names[i]}</i> ={" "}
                      {generator(p, tree, k).map((g, j) => (g ? <span key={j} className={j === 1 ? "plan__middle" : ""}><Word w={g} powers /></span> : null))}
                    </span>
                  ))}
                </p>
              </>
            ) : (
              <p>Press arrows until {p.points.length - 1 === 1 ? "one thick arrow joins" : `${p.points.length - 1} thick arrows join`} all points. Press a thick one to take it out.</p>
            )}
            {no && <p>With this arrow a ring would be closed, so the thick arrows could no longer belong to a spanning tree.</p>}
          </div>
          <p className="wordline">
            <Word w={w} />
          </p>
          <div className="choose" role="group" aria-label="Go on with the word">
            {[..."aAbB"].map((c) => (
              <button key={c} type="button" disabled={w.length >= LONG} onClick={() => put(w + c)}>
                <Word w={c} />
              </button>
            ))}
            <button type="button" onClick={() => put("")}>
              Empty
            </button>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "5em" } as React.CSSProperties}>
            <p>
              The word leads from {p.first ?? 1} to {at + (p.first ?? 1)}, so it {at ? "is not in the subgroup." : "is in the subgroup."}{" "}
              {at === 0 && full && (
                <>
                  In the basis it is{" "}
                  {said.length ? said.map((s, i) => <span key={i} className="word__letter"><i>{s.c}</i>{!s.up && <sup>−1</sup>}</span>) : <i>ε</i>}.
                </>
              )}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
