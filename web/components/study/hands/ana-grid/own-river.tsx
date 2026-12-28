"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { hears, hump, reach, travel, type Rule } from "./schemes";
import { Size } from "./size";

const RULES: { name: string; rule: Rule }[] = [
  { name: "Asks the left", rule: "left" },
  { name: "Asks the right", rule: "right" },
  { name: "Asks both", rule: "both" },
];
const [X, S, TOP, LOW, H] = [280, 205, 105, 300, 78];
const px = (x: number) => X + x * S;
const line = (points: [number, number][]) => `M${points.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`;
const curve = (by: number, base: number) => line(Array.from({ length: 41 }, (_, i) => -0.2 + i / 100).map((x) => [px(x + by), base - hump(x) * H]));

/** The reader's own river: its speed, the neighbour that is asked, and how fine the table is. */
export default function OwnRiver({ rule: first = "left" }: { rule?: "left" | "both" }) {
  const both = first === "both";
  const [rule, setRule] = useState<Rule>(first);
  const [r, setR] = useState(both ? 0.5 : 0.75);
  const [fine, setFine] = useState(both ? 2 : 1);
  const svg = useRef<SVGSVGElement>(null);
  const n = 10 * 2 ** fine;
  const { at, row, wrong, top } = travel(rule, r, n);
  const [q, p] = reach(rule);
  const heard = hears(rule, r);
  const end = r / 2;
  const put = (v: number) => setR(clamp(Math.round(v * 4) / 4, -2, 2) + 0);
  const dots = at.map((x, i) => [x, row[i]]).filter(([x]) => Math.abs(x) <= 1.32);
  const shown = both ? RULES : RULES.slice(0, 2);
  return (
    <>
      <Choose names={shown.map((x) => x.name)} at={shown.findIndex((x) => x.rule === rule)} on={(i) => setRule(shown[i].rule)} label="The neighbour that is asked" />
      <p>
        Pull the top of the hump: the river moves it by <Scrub value={r} min={-2} max={2} step={0.25} px={16} show={(v) => dec(v)} label="Columns in each step" on={(v) => put(v)} /> columns in each step. The table makes{" "}
        <Scrub value={fine} min={0} max={4} px={26} show={(v) => 10 * 2 ** v} label="Number of steps" on={setFine} /> steps in the same time.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 330" className="art" role="group" aria-label="The hump at the start below, the hump at the end above, and what the table has asked">
          <defs>
            <clipPath id={`own-river-${first}`}>
              <rect x={0} y={0} width={560} height={330} />
            </clipPath>
          </defs>
          <path d={line([[px(end), TOP], [px(end - q / 2), LOW], [px(end + p / 2), LOW]]) + "Z"} style={{ fill: "var(--moss-soft)" }} />
          <path className="axis" d={`M5 ${TOP}H555M5 ${LOW}H555`} />
          <path className="goal" d={curve(0, LOW)} />
          <path className="goal" d={curve(end, TOP)} />
          <path className="guide" d={`M${px(end)} ${TOP - H}V${TOP}L${px(0)} ${LOW}`} style={{ strokeWidth: 1.6 }} />
          <g clipPath={`url(#own-river-${first})`}>
            <path className="hop hop-b" d={line(dots.map(([x, v]) => [px(x), TOP - clamp(v, -9, 9) * H]))} style={{ strokeWidth: 2.2 }} />
          </g>
          <circle cx={px(0)} cy={LOW - H} r={5} style={{ fill: "var(--ink)" }} />
          <Grip svg={svg} x={px(end)} y={TOP - H} now={r} min={-2} max={2} says={`${dec(r)} columns in each step`} kind="a" label="The top of the hump at the end" move={(x) => put(((x - X) / S) * 2)} nudge={(d) => put(r + d / 4)} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{r === 0 ? "The river stands still." : !heard ? "The table does not hear what is coming." : rule === "both" ? (top > 1.5 ? "It hears enough, and explodes." : "It hears enough.") : Math.abs(r) === 1 ? "Handed on, and exact." : "The hump arrives, and it is flatter."}</p>
          <p>
            {r === 0
              ? "Then every rule leaves the values as they are."
              : !heard
                ? "The slanted line ends outside the triangle. More steps make the triangle no wider."
                : rule === "both"
                  ? "The slanted line ends inside the triangle. Take more steps, and see what this is worth."
                  : Math.abs(r) === 1
                    ? "Each value is the old value of the neighbour. The slanted line is a side of the triangle."
                    : `The top has now the height ${dec(top)}. It had the height 1.`}
          </p>
          <p>
            The largest error {wrong < 1e-9 ? "is 0" : <>is <Size v={wrong} /></>}.{" "}
            {!heard && rule !== "both" && "And the wave from the second theorem has begun to grow."}
          </p>
        </div>
      </div>
      <p className="lab">Below the start, above the end. The thin line is the river, and the coloured one is the table.</p>
    </>
  );
}
