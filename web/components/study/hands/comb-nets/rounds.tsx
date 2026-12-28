"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Board, letter, list, spot, times, type Spot } from "./board";
import { along, cycles, fresh, theta, type Tiles } from "./nets";

const SIGN = { L: "left", R: "right", l: "left back", r: "right back" };
type Step = keyof typeof SIGN;
const NETS: Record<string, { name: string; ways: [number, number, number] }[]> = {
  line: [
    { name: "one common line", ways: [4, 0, 4] },
    { name: "a smaller pair", ways: [2, 0, 3] },
  ],
  way: [
    { name: "one place on the common way", ways: [3, 1, 3] },
    { name: "three on the common way", ways: [1, 3, 3] },
    { name: "seven places", ways: [1, 2, 2] },
  ],
};

/** The places: the hubs above and below, the common way straight between them, the others as bows. */
export function places([a, b, c]: [number, number, number]): Spot[] {
  const [top, low, mid] = [46, 384, 230];
  const bow = (k: number, side: number) => Array.from({ length: k }, (_, i) => {
    const t = ((i + 1) / (k + 1)) * Math.PI;
    return spot(mid + side * 176 * Math.sin(t) ** 0.7, (top + low) / 2 - (k === 1 ? 0 : 169 * Math.cos(t)));
  });
  return [[mid, top], [mid, low], ...bow(a, -1), ...Array.from({ length: b }, (_, i) => spot(mid, top + ((i + 1) / (b + 1)) * (low - top))), ...bow(c, 1)];
}

/** Two rounds of the hole. Both go down on the common way and return on their own side. */
export function doStep(net: ReturnType<typeof theta>, tiles: Tiles, s: Step) {
  const walk = net.round(1, s === "L" || s === "l" ? 0 : 2);
  return along(tiles, s === "L" || s === "R" ? walk : walk.reverse());
}

export default function Rounds({ show = "line" }: { show?: "line" | "way" }) {
  const [which, choose] = useState(0);
  const [steps, go] = useState<Step[]>([]);
  const { ways } = NETS[show][which];
  const net = theta(...ways);
  const name = (t: number) => letter(t);
  const start = fresh(net.n, 0);
  const tiles = steps.reduce((t, s) => doStep(net, t, s), start);
  const moved = cycles(start, tiles);
  const count = moved.flat().length;
  const add = (s: Step[]) => go((old) => (old.length + s.length > 60 ? old : [...old, ...s]));
  const said = moved.map((c) => (c.length === 2 ? `${name(c[0])} and ${name(c[1])} have changed places` : `${list(c.map(name))} have gone round`));
  return (
    <>
      <Choose
        names={NETS[show].map((x) => x.name)}
        at={which}
        on={(i) => {
          choose(i);
          go([]);
        }}
        label="Which net"
      />
      <div className="duo">
        <Board at={places(ways)} lines={net.lines} tiles={tiles} box={[460, 430]} lit={moved.flat()} />
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13.5em" } as React.CSSProperties}>
            <p className="lab">{steps.length ? `${times(steps.length, "round")}: ${steps.slice(-8).map((s) => SIGN[s]).join(", ").replace(/^/, steps.length > 8 ? "…, " : "")}` : "the hole is above; both rounds begin on the common way"}</p>
            <p className="big">{!steps.length ? "Move as few tiles as you can, but not none." : count ? `${times(count, "tile")} out of place.` : "Every tile is at home again."}</p>
            <p>{count ? `${said.join("; ")}.` : ""}</p>
          </div>
          <p className="hands__acts">
            {(["L", "R", "l", "r"] as Step[]).map((s) => (
              <button key={s} type="button" className="btn" onClick={() => add([s])}>
                {SIGN[s]}
              </button>
            ))}
          </p>
          <p className="hands__acts">
            {show === "way" && (
              <button type="button" className="btn" onClick={() => add(["L", "R", "l", "r"])}>
                all four in this order
              </button>
            )}
            <button type="button" className="btn" disabled={!steps.length} onClick={() => add(steps)}>
              the same once more
            </button>
            <button type="button" className="btn" disabled={!steps.length} onClick={() => go([])}>
              Begin again
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
