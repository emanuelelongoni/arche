"use client";

import { useState } from "react";
import { Choose, Mixed, Scrub } from "../kit";
import { q, type Q } from "../lin-shared/exact";
import { Combination, Ratio, and } from "../lin-shared/parts";
import { NETS, join, reach, state, type Net } from "./network";
import "./lamps.css";

const [W, H] = [480, 380];
/** The lamps stand on a circle; the first one is at the top, or two are if there are four. */
const spot = (i: number, n: number) => {
  const a = -Math.PI / 2 + ((i + (n === 4 ? -0.5 : 0)) * 2 * Math.PI) / n;
  // Rounded, so that the page and the server write the same numbers.
  return [W / 2 + Math.cos(a) * 140, (n === 3 ? 215 : 190) + Math.sin(a) * 140].map((v) => Math.round(v * 10) / 10);
};
const press = (f: () => void) => ({
  role: "button",
  tabIndex: 0,
  onClick: f,
  onKeyDown: (e: React.KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    f();
  },
});
const NAMES = "abc";

function Lamps({ net, lit, edge, lamp, marks }: { net: Net; lit: Q[]; edge?: (a: number, b: number) => void; lamp?: (i: number) => void; marks?: Q[] }) {
  const all = Array.from({ length: net.n }, (_, i) => i);
  const pairs = edge ? all.flatMap((a) => all.slice(a + 1).map((b) => [a, b] as [number, number])) : net.edges;
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="art art--square lamps" role="group" aria-label="The lamps and their connections">
      {pairs.map(([a, b]) => {
        const [p, r] = [spot(a, net.n), spot(b, net.n)];
        const on = net.edges.some(([x, y]) => x === a && y === b);
        const d = `M${p}L${r}`;
        return (
          <g key={`${a}${b}`} className={edge && "tie"} {...(edge && { ...press(() => edge(a, b)), "aria-pressed": on, "aria-label": `Connection between lamp ${a + 1} and lamp ${b + 1}` })}>
            <path d={d} className={on ? "cord" : "cord cord--no"} />
            {edge && <path d={d} className="cord__hit" />}
          </g>
        );
      })}
      {all.map((i) => {
        const [x, y] = spot(i, net.n);
        const v = lit[i][0] / lit[i][1];
        const off = 48;
        const m = marks?.[i];
        return (
          <g key={i} className={lamp && "tie"} {...(lamp && { ...press(() => lamp(i)), "aria-pressed": v !== 0, "aria-label": `Lamp ${i + 1}` })}>
            <circle cx={x} cy={y} r={26} className="lamp" />
            <circle cx={x} cy={y} r={26} className={v < 0 ? "lamp__below" : "lamp__glow"} style={{ opacity: Math.min(1, Math.abs(v)) }} />
            <text x={x} y={y + 6} className="lamp__no">
              {i + 1}
            </text>
            {m && m[0] !== 0 && (
              <text x={x + ((x - W / 2) / 140) * off} y={y + ((y - (net.n === 3 ? 215 : 190)) / 140) * off + 7} className="cap">
                {m[0] < 0 ? "−1" : "+1"}
              </text>
            )}
          </g>
        );
      })}
    </svg>
  );
}

const TRIANGLE = NETS[0].net;
/** The three lamps of the opening, with switches or with dials. */
function Three({ dials }: { dials: boolean }) {
  const [x, set] = useState<Q[]>(TRIANGLE.edges.map(() => q(0)));
  const lit = state(TRIANGLE, x, dials);
  const n = lit.filter((v) => v[0]).length;
  const done = n === 1 && lit.some((v) => v[0] === 1 && v[1] === 1);
  const used = x.filter((v) => v[0]).length;
  const names = TRIANGLE.edges.map(([a, b]) => `lamps ${a + 1} and ${b + 1}`);
  return (
    <div className="duo">
      <Lamps net={TRIANGLE} lit={lit} />
      <div>
        <p className="lab">{dials ? "Pull at the dials" : "Press the switches"}</p>
        <div className="pulls">
          {x.map((v, k) => (
            <div key={k}>
              {dials ? (
                <Scrub value={v[0] / v[1]} min={-2} max={2} step={0.5} px={16} label={`Dial between ${names[k]}`} show={(s) => <Mixed v={s} />} on={(s) => set(x.map((o, i) => (i === k ? q(s * 2, 2) : o)))} />
              ) : (
                <button type="button" aria-pressed={v[0] === 1} aria-label={`Switch between ${names[k]}`} onClick={() => set(x.map((o, i) => (i === k ? q(1 - o[0]) : o)))}>
                  {NAMES[k]}
                </button>
              )}
              <span>{names[k]}</span>
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
          {dials ? (
            <>
              <p className="big">{done ? "One lamp at 1, and the others at 0." : <>The lamps stand at {and(lit.map((v, i) => <Ratio key={i} v={v} />))}.</>}</p>
              <p>{done ? "It took halves. With whole steps alone the sum of the three lamps is always even, and so it is never 1." : "Can you bring one lamp to 1 and the others to 0?"}</p>
            </>
          ) : (
            <>
              <p className="big">{n ? `${n === 2 ? "Two lamps are" : `${n} lamps are`} lit.` : used ? "All three are dark again." : "All lamps are dark."}</p>
              <p>{used === 3 ? "All three switches together do nothing." : used === 2 ? "Two switches together do what the third one does alone." : used ? "One switch, and the two lamps at its ends." : "Can you light exactly one?"}</p>
            </>
          )}
        </div>
      </div>
    </div>
  );
}

/** The reader's own network and a state they wish for. The page finds the way, or a witness that there is none. */
function Network() {
  const [net, setNet] = useState<Net>(NETS[1].net);
  const [goal, setGoal] = useState([1, 0, 0, 0, 0, 0]);
  const [dials, setDials] = useState(1);
  const wish = goal.slice(0, net.n);
  const { x, witness } = reach(net, wish, dials === 1);
  const same = (o: Net) => o.n === net.n && o.edges.length === net.edges.length && o.edges.every(([a, b]) => net.edges.some(([c, d]) => a === c && b === d));
  const ties = net.edges.map(([a, b]) => `${a + 1}–${b + 1}`);
  const marks = witness?.map((v) => q(Math.sign(v[0])));
  return (
    <>
      <Choose names={NETS.map((o) => o.name)} at={NETS.findIndex((o) => same(o.net))} on={(i) => setNet(NETS[i].net)} label="A network to begin with" />{" "}
      <Choose names={["switches", "dials"]} at={dials} on={setDials} label="Switches or dials" />
      <div className="duo">
        <Lamps net={net} lit={wish.map((v) => q(v))} edge={(a, b) => setNet(join(net, a, b))} lamp={(i) => setGoal(goal.map((v, k) => (k === i ? 1 - v : v)))} marks={marks} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="lab">
            Touch the lamps that shall be lit. Touch a line to connect two lamps, or to cut them apart.{" "}
            <Scrub value={net.n} min={1} max={6} px={26} label="How many lamps" on={(n) => setNet({ n, edges: net.edges.filter(([, b]) => b < n) })} /> {net.n === 1 ? "lamp" : "lamps"}.
          </p>
          {witness ? (
            <>
              <p className="big">Nobody can reach this.</p>
              <p>
                {dials
                  ? "Add up the lamps with the signs that are written beside them. Every dial changes this sum by 0, and at your state it is not 0."
                  : `Count the lit ones among the lamps marked +1. Every switch keeps this number even, and at your state it is ${wish.reduce((s, v, i) => s + (witness[i][0] ? v : 0), 0)}.`}
              </p>
            </>
          ) : wish.some(Boolean) ? (
            <>
              <p className="big">This can be reached.</p>
              <p>
                {dials ? (
                  <>
                    Turn the dials: <Combination of={x.map((c, i) => ({ c, v: <span className="tied">({ties[i]})</span> }))} />.
                  </>
                ) : (
                  <>Press the switches {and(ties.filter((_, i) => x[i][0]))}.</>
                )}
              </p>
            </>
          ) : (
            <>
              <p className="big">All dark: that is where you begin.</p>
              <p>The sum with no terms is 0, and it can always be reached.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

/** Lamps that are changed two at a time: three with `switches`, three with `dials`, and a `network` of the reader's own. */
export default function LampsLive({ show = "switches" }: { show?: "switches" | "dials" | "network" }) {
  return show === "network" ? <Network /> : <Three dials={show === "dials"} />;
}
