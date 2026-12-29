"use client";

import { Choose, kept } from "../kit";
import { RULES, bright } from "./lamps";
import "./near.css";

const FIRST = 6;
/** The first lamps are the reader's, the others follow a rule. */
const own = kept<{ first: number[]; rule: number }>({ first: [1, 0, 1, 0, 1, 0], rule: 1 });
const [W, H] = [960, 330];
/** The foot of lamp n: 1/n below the horizon, and as much nearer to the point where the road ends. */
const HOR = 84;
const foot = (n: number) => [836 - 760 / n, HOR + 216 / n] as const;
const COUNT = 60;

function Say({ rule, first }: { rule: number; first: number[] }) {
  const r = RULES[rule];
  const odd = first.some((v, i) => Math.abs(v - r.f(i + 1)) > 1e-9);
  const early = odd ? " What you did with the first six changes nothing here: whether there is a limit, and which one, only the lamps far away decide." : "";
  if (r.limit !== null)
    return (
      <>
        <p className="big">The horizon must be {r.limit ? "bright" : "dark"}.</p>
        <p>
          {r.f(7) === r.limit ? `All lamps from the seventh on are ${r.limit ? "bright" : "dark"}.` : "The light of the lamps tends to 0."} With this value the function is continuous at every lamp and at the horizon.{early}
        </p>
      </>
    );
  const why = [
    "",
    <>Lamp <i>n</i> and lamp <i>n</i> + 1 come as close to each other as you like, and from the seventh lamp on one is bright and the other dark. So for ε = 1 no δ serves for all lamps.</>,
    "From the seventh lamp on only every tenth is bright. But however near the horizon you look, there is a bright one, and right beside it a dark one.",
    "",
    <>The difference between neighbours goes to 0. But lamp <i>n</i> and lamp 2<i>n</i> come as close to each other as you like too, and when <i>n</i> is 8, 16, 32 or a later power of 2, one of them is bright and the other dark.</>,
  ][rule];
  return (
    <>
      <p className="big">Nothing fits the horizon.</p>
      <p>
        {why}
        {early}
      </p>
    </>
  );
}

/** Give the lamps a brightness, and see whether the horizon can have one. */
export default function Horizon() {
  const { first, rule } = own.use();
  const r = RULES[rule];
  const turn = (i: number) => own.set({ first: first.map((v, j) => (j === i ? (v > 0.5 ? 0 : 1) : v)) });
  return (
    <>
      <p>Touch one of the first six lamps to switch it. For all the others choose a rule:</p>
      <Choose names={RULES.map((x) => x.name)} at={rule} on={(i) => own.set({ rule: i })} label="The lamps from the seventh on" />
      <svg viewBox={`0 0 ${W} ${H}`} className="art road" role="group" aria-label="Lamps beside a road, up to the horizon">
        <path className="axis" d={`M20 ${HOR}H${W - 20}`} />
        <path className="guide" d={`M${foot(1).join(" ")}L836 ${HOR}`} />
        {Array.from({ length: COUNT }, (_, i) => COUNT - i).map((n) => {
          const [x, y] = foot(n);
          const v = bright(first, r, n);
          const [tall, wide] = [250 / n, Math.round(Math.max(2, 26 / n ** 0.8) * 1000) / 1000];
          const lamp = (
            <>
              <path className="post" d={`M${x} ${y}V${y - tall}`} style={{ strokeWidth: Math.max(0.6, 5 / n) }} />
              <circle className="bulb" cx={x} cy={y - tall} r={wide} style={{ "--light": `${Math.round(v * 100)}%` } as React.CSSProperties} />
            </>
          );
          if (n > FIRST) return <g key={n}>{lamp}</g>;
          return (
            <g key={n} className="lampkey" role="button" tabIndex={0} aria-pressed={v > 0.5} aria-label={`Lamp ${n}`} onClick={() => turn(n - 1)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), turn(n - 1))}>
              <rect x={x - Math.max(24, wide)} y={y - tall - 34} width={Math.max(48, wide * 2)} height={tall + 40} className="hit" />
              {lamp}
              {n < 5 && (
                <text x={x + 14} y={y + 6} data-start="">
                  {n}
                </text>
              )}
            </g>
          );
        })}
        <circle className={r.limit === null ? "hole" : "bulb"} cx={836} cy={HOR} r={11} style={{ "--light": `${(r.limit ?? 0) * 100}%` } as React.CSSProperties} />
        <text x={856} y={HOR + 30} data-start="">
          {r.limit === null ? "?" : r.limit ? "bright" : "dark"}
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <Say rule={rule} first={first} />
      </div>
    </>
  );
}
