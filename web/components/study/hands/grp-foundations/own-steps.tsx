"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { upTo } from "./groups";
import { after, back, differ, merged, undoable, type Step } from "./steps";
import "./own-steps.css";

/** The reader's two steps on the places 1, …, n: `g` is done first, then `f`. */
const own = kept<{ f: Step; g: Step }>({ f: [1, 0, 2, 3], g: [1, 2, 3, 0] });
const GIVEN = [
  { name: "a turn, then an exchange", g: [1, 2, 3, 0], f: [1, 0, 2, 3] },
  { name: "two exchanges apart", g: [1, 0, 2, 3], f: [0, 1, 3, 2] },
  { name: "one of them merges", g: [1, 2, 0], f: [0, 0, 2] },
];
const [W, ROW] = [420, 118];
const across = (i: number, n: number) => W / 2 + (i - (n - 1) / 2) * 76;
const list = (f: Step) => f.map((v) => v + 1).join(", ");

function Order({ f, g }: { f: Step; g: Step }) {
  const [fg, gf] = [after(f, g), after(g, f)];
  const at = differ(fg, gf);
  return (
    <>
      <p className="big">{at < 0 ? "For yours the order does not matter." : "For yours the order matters."}</p>
      <p>
        First g, then f: <i>fg</i> sends {list(upTo(f.length))} to {list(fg)}.
        <br />
        First f, then g: <i>gf</i> sends them to {list(gf)}.
      </p>
      <p>{at < 0 ? (f.length > 1 ? "The two products agree at every place. Move one arrow, and see whether they still do." : "There is only one place, and only one step.") : `They differ at ${at + 1}, which goes to ${fg[at] + 1} the one way and to ${gf[at] + 1} the other.`}</p>
    </>
  );
}

function Undo({ f, g }: { f: Step; g: Step }) {
  const say = (name: string, h: Step) => {
    const m = merged(h);
    const missed = h.findIndex((_, y) => !h.includes(y)) + 1;
    return m ? `${name} sends both ${m[0] + 1} and ${m[1] + 1} to ${m[2] + 1}, and nothing to ${missed}. It cannot be undone.` : `${name} can be undone. The way back sends ${list(upTo(h.length))} to ${list(back(h))}.`;
  };
  const both = undoable(f) && undoable(g);
  return (
    <>
      <p className="big">{both ? "Both of yours can be undone." : undoable(f) || undoable(g) ? "One of yours can be undone, the other cannot." : "Neither of yours can be undone."}</p>
      <p>{say("The step g", g)}</p>
      <p>{say("The step f", f)}</p>
      <p>{say(both ? "So the product fg" : "And the product fg", after(f, g))}</p>
    </>
  );
}

function Back({ f, g }: { f: Step; g: Step }) {
  if (!undoable(f) || !undoable(g))
    return (
      <>
        <p className="big">There is no way back to compare.</p>
        <p>One of your steps sends two places to the same place. Let all arrows of a step end at different places, and the way back appears.</p>
      </>
    );
  const [right, wrong] = [back(after(f, g)), after(back(f), back(g))];
  const at = differ(right, wrong);
  return (
    <>
      <p className="big">
        Undo a first, then b: {list(upTo(f.length))} {f.length === 1 ? "goes" : "go"} back to {list(right)}.
      </p>
      <p>
        {at < 0
          ? "For these two the other order, first b undone and then a, gives the same. They are two steps with ab = ba."
          : `Whoever undoes b first sends ${at + 1} to ${wrong[at] + 1}. But ab brought ${right[at] + 1} to ${at + 1}, and not ${wrong[at] + 1}.`}
      </p>
    </>
  );
}

/** Two steps in a row, of which the reader pulls the arrows: does the order matter (`order`), can they be undone (`undo`), and in which order (`back`). */
export default function OwnSteps({ show = "order" }: { show?: "order" | "undo" | "back" }) {
  const { f, g } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const n = f.length;
  const goesBack = show === "back" && undoable(f) && undoable(g);
  const [first, then] = show === "back" ? ["b", "a"] : ["g", "f"];
  const size = (to: number) => {
    const cut = (h: Step) => {
      const kept = h.slice(0, to).map((v) => Math.min(v, to - 1));
      return upTo(to).map((i) => kept[i] ?? i);
    };
    own.set({ f: cut(f), g: cut(g) });
  };
  const rows = [
    { h: g, name: first, set: (h: Step) => own.set({ g: h }) },
    { h: f, name: then, set: (h: Step) => own.set({ f: h }) },
  ];
  const Say = { order: Order, undo: Undo, back: Back }[show];
  return (
    <>
      <p>
        {show === "order" ? "Two steps" : "Your two steps"} on <Scrub value={n} min={1} max={5} px={26} label="Number of places" on={size} /> {n === 1 ? "place" : "places"}: first <i>{first}</i>, then <i>{then}</i>. {show === "order" && "Pull a dot to where its arrow shall go."}
        {show === "back" && "They are now called as in the text."}
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.f.join() === f.join() && x.g.join() === g.join())} on={(i) => own.set({ f: GIVEN[i].f, g: GIVEN[i].g })} label="Two steps to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} 314`} className="art art--square steps" role="group" aria-label={rows.map((r) => `${r.name} sends ${list(upTo(n))} to ${list(r.h)}`).join("; ")}>
          {rows.map(({ h, name, set }, row) => {
            const y = 40 + row * ROW;
            return (
              <g key={name}>
                <text x={14} y={y + ROW / 2 + 6} className="cap">
                  {name}
                </text>
                {h.map((v, i) => {
                  // The heads that arrive at one place stand side by side.
                  const beside = (h.slice(0, i).filter((u) => u === v).length - (h.filter((u) => u === v).length - 1) / 2) * 12;
                  const [x, dx, dy] = [across(i, n), across(v, n) + beside - across(i, n), ROW - 34];
                  const l = Math.hypot(dx, dy);
                  const at = (d: number, side: number) => `${x + (dx * d) / l + (dy * side) / l} ${y + 17 + (dy * d) / l - (dx * side) / l}`;
                  const on = row ? g[0] === i : i === 0;
                  return (
                    <path
                      key={i}
                      className="steps__arrow"
                      data-on={on || undefined}
                      d={`M${at(0, 0)}L${at(l, 0)}` + (goesBack ? `M${at(9, 5)}L${at(0, 0)}L${at(9, -5)}` : `M${at(l - 9, 5)}L${at(l, 0)}L${at(l - 9, -5)}`)}
                    />
                  );
                })}
                {h.map((v, i) => (
                  <Grip
                    key={i}
                    svg={svg}
                    x={across(i, n)}
                    y={y}
                    now={v + 1}
                    min={1}
                    max={n}
                    kind="a"
                    label={`Where ${name} sends ${i + 1}`}
                    move={(x) => set(h.map((u, j) => (j === i ? clamp(Math.round((x - across(0, n)) / 76), 0, n - 1) : u)))}
                    nudge={(d) => set(h.map((u, j) => (j === i ? clamp(u + d, 0, n - 1) : u)))}
                  />
                ))}
              </g>
            );
          })}
          {upTo(n).map((i) => (
            <g key={i}>
              <text x={across(i, n)} y={20} className="sym">
                {i + 1}
              </text>
              <circle cx={across(i, n)} cy={40 + 2 * ROW} r={9} className={after(f, g).includes(i) ? "dot-a" : "hole"} />
              <text x={across(i, n)} y={40 + 2 * ROW + 32} className="sym">
                {i + 1}
              </text>
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <Say f={f} g={g} />
        </div>
      </div>
    </>
  );
}
