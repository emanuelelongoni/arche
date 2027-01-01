"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { q } from "../lin-shared/exact";
import { Lamps } from "../lin-shared/lamps";
import { and } from "../lin-shared/parts";
import { join, type Net } from "../lin-spaces/network";
import { HALLS, SQUARE, after, plan } from "./hall-plan";

const none = (n: number) => Array<number>(n).fill(0);
const grid = (i: number) => [120 + (i % 3) * 120, 70 + Math.floor(i / 3) * 120];

/** The nine lamps of the text: each button switches its lamp and the neighbours. */
function Square() {
  const [x, set] = useState(none(9));
  const lit = after(SQUARE, x);
  const [n, used] = [lit, x].map((l) => l.filter(Boolean).length);
  return (
    <div className="duo">
      <Lamps net={SQUARE} lit={lit.map((v) => q(v))} rings={x.map(Boolean)} at={grid} lamp={(i) => set(x.map((v, k) => (k === i ? 1 - v : v)))} called="Button" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p className="lab">Press the lamps. A ring marks a button that has been pressed.</p>
        <p className="big">{n === 9 ? "All nine are lit." : n ? `${n} of 9 are lit.` : used ? "All are dark again." : "All are dark."}</p>
        <p>
          {n === 9
            ? `You needed ${used} buttons. The order does not matter, and pressing one twice does nothing.`
            : used
              ? "Press a ringed lamp again, and its button is undone."
              : "Can you light all of them?"}
        </p>
        {used > 0 && (
          <button type="button" className="drill__link" onClick={() => set(none(9))}>
            Begin again
          </button>
        )}
      </div>
    </div>
  );
}

/** A hall of the reader's own, and the state that they wish for. */
function Hall() {
  const [net, setNet] = useState<Net>(HALLS[0].net);
  const [dark, setDark] = useState<number[]>([]);
  const goal = none(net.n).map((_, i) => (dark.includes(i) ? 0 : 1));
  const { x, witness } = plan(net, goal);
  const same = (o: Net) => o.n === net.n && o.edges.length === net.edges.length && o.edges.every(([a, b]) => net.edges.some(([c, d]) => a === c && b === d));
  const all = goal.every(Boolean);
  const pressed = x?.flatMap((v, i) => (v ? [i + 1] : [])) ?? [];
  const seen = witness?.flatMap((v, i) => (v ? [i] : [])) ?? [];
  return (
    <>
      <Choose
        names={HALLS.map((h) => h.name)}
        at={HALLS.findIndex((h) => same(h.net))}
        on={(i) => {
          setNet(HALLS[i].net);
          setDark([]);
        }}
        label="A hall to begin with"
      />
      <div className="duo">
        <Lamps net={net} lit={goal.map((v) => q(v))} rings={(x ?? none(net.n)).map(Boolean)} marks={witness?.map((v) => q(v))} edge={(a, b) => setNet(join(net, a, b))} lamp={(i) => setDark(dark.includes(i) ? dark.filter((d) => d !== i) : [...dark, i])} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="lab">
            Touch a line to make two lamps neighbours, or to part them. Touch a lamp if it shall stay dark. <Scrub value={net.n} min={1} max={7} px={26} label="How many lamps" on={(n) => setNet({ n, edges: net.edges.filter(([, b]) => b < n) })} /> {net.n === 1 ? "lamp" : "lamps"}.
          </p>
          <p className="big">{witness ? "Nobody can reach this pattern." : all ? "All of them can be lit." : goal.some(Boolean) ? "This pattern can be reached." : "All dark: nothing has to be pressed."}</p>
          {witness ? (
            <>
              <p>
                Look at the lamps marked +1, that is, {and(seen.map((i) => i + 1))}. Every button switches an even number of them. But you want {seen.filter((i) => goal[i]).length} of them lit, and this is odd.
              </p>
              <p>&ldquo;All on&rdquo; does not fail here: there are {seen.length} marked lamps, an even number.</p>
            </>
          ) : (
            <p>
              {pressed.length > 0 && `Press ${pressed.length === 1 ? "button" : "the buttons"} `}
              {pressed.length > 0 && and(pressed)}
              {pressed.length > 0 && `, with the ${pressed.length === 1 ? "ring" : "rings"}. `}
              {all ? "Now draw any hall you like, and try to find one where it fails." : ""}
            </p>
          )}
        </div>
      </div>
    </>
  );
}

/** Lamps whose buttons switch the neighbours too: the `square` of nine to try, or `own` halls, where the page finds a plan or what speaks against it. */
export default function HallLive({ show = "square" }: { show?: "square" | "own" }) {
  return show === "own" ? <Hall /> : <Square />;
}
