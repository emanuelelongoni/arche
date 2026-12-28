"use client";

import { Fragment, useRef, useState, useSyncExternalStore, type ReactNode } from "react";
import { Choose, Grip, Mixed, Scrub, place, signed } from "../kit";
import { clamp, dec } from "../numbers";
import { GIVEN, N, above, at, drawn, fixed, onOwn, ownNow, setOwn, steepest, verdict, walk } from "./own";

const STEPS = [
  { name: "Halve and add 1", f: (x: number) => x / 2 + 1 },
  { name: "Double and subtract 2", f: (x: number) => 2 * x - 2 },
];
type Start = "a" | "b" | "c";
const [LOW, HIGH] = [-4, 14];

/* The two sentences of the opening and the picture below them tell the same three walks. */
let starts: Record<Start, number> = { a: 10, b: 0, c: 3 };
const FIRST = starts;
const listeners = new Set<() => void>();
const setStart = (k: Start, v: number) => {
  starts = { ...starts, [k]: clamp(Math.round(v), LOW, HIGH) };
  listeners.forEach((l) => l());
};
const useStarts = () =>
  useSyncExternalStore(
    (l) => (listeners.add(l), () => void listeners.delete(l)),
    () => starts,
    () => FIRST,
  );

const List = ({ of }: { of: number[] }) =>
  of.map((v, i) => (
    <Fragment key={i}>
      {i > 0 && ", "}
      <Mixed v={v} />
    </Fragment>
  ));

/** What the text says of a walk, for whatever number stands in it. */
export function WalkSaid({ step }: { step: number }) {
  const now = useStarts();
  const number = (k: Start) => <Scrub value={now[k]} min={LOW} max={HIGH} label="The number to start from" on={(v) => setStart(k, v)} />;
  if (step === 1) {
    const x = now.c;
    return (
      <p>
        But start at {number("c")}
        {x === 2 ? (
          ", and you get 2, again and again."
        ) : (
          <>
            {Math.abs(x - 2) === 1 && ", right beside it"}, and you get <List of={walk(STEPS[1].f, x, 4).slice(1)} />.
          </>
        )}{" "}
        The solution is there, and {x === 2 ? "from any other start the walk runs away from it." : "the walk runs away from it."}
      </p>
    );
  }
  const from = (k: Start, n: number) => (
    <>
      From {number(k)}{" "}
      {now[k] === 2 ? (
        "you get 2, again and again."
      ) : (
        <>
          you get <Mixed v={STEPS[0].f(now[k])} />, then <List of={walk(STEPS[0].f, now[k], n).slice(2)} />.
        </>
      )}
    </>
  );
  return (
    <p>
      {from("a", 5)} {from("b", 3)} Wherever you begin, you are drawn to 2.
    </p>
  );
}

/** Both steps on number lines, with the walks of the text. */
export function Walks() {
  const now = useStarts();
  const svg = useRef<SVGSVGElement>(null);
  const [W, L, R, hi] = [960, 40, 920, 18];
  const X = (v: number) => L + ((v - LOW) / (hi - LOW)) * (R - L);
  const back = (x: number) => LOW + ((x - L) / (R - L)) * (hi - LOW);
  const rows: { y: number; ks: Start[]; step: number }[] = [
    { y: 118, ks: ["a", "b"], step: 0 },
    { y: 292, ks: ["c"], step: 1 },
  ];
  const hue = (k: Start) => (k === "b" ? "b" : "a");
  return (
    <>
      <svg ref={svg} viewBox={`0 0 ${W} 330`} className="art" role="group" aria-label="Two number lines with the walks of both steps">
        {rows.map((r) => (
          <g key={r.y}>
            <path d={`M${L - 20} ${r.y}H${R + 20}`} className="axis" />
            {Array.from({ length: (hi - LOW) / 2 + 1 }, (_, i) => LOW + 2 * i).map((v) => (
              <g key={v}>
                <path d={`M${X(v)} ${r.y - 4}v8`} className="axis" />
                <text x={X(v)} y={r.y + 26} className={v === 2 ? "num--goal" : undefined}>
                  {signed(v)}
                </text>
              </g>
            ))}
            <text x={L - 20} y={r.y - 88} className="cap" data-start="">
              {STEPS[r.step].name}
            </text>
            <circle cx={X(2)} cy={r.y} r={9} className="goal" />
          </g>
        ))}
        {/* A nested drawing cuts off what runs out of the picture. */}
        <svg x={0} y={0} width={W} height={330} viewBox={`0 0 ${W} 330`} overflow="hidden">
          {rows.flatMap((r) =>
            r.ks.map((k) => {
              const o = walk(STEPS[r.step].f, now[k], 7).map((v) => X(clamp(v, -40, 60)));
              return (
                <g key={k}>
                  {o.slice(0, -1).map((a, i) => {
                    const b = o[i + 1];
                    const rise = Math.min(74, Math.abs(b - a) * 0.42) * 1.6;
                    return (
                      <g key={i}>
                        {Math.abs(b - a) > 1 && <path d={`M${a} ${r.y}Q${(a + b) / 2} ${r.y - rise} ${b} ${r.y}`} className={`hop hop-${hue(k)}`} />}
                        {i > 0 && <circle cx={a} cy={r.y} r={4} className={`dot-${hue(k)}`} />}
                      </g>
                    );
                  })}
                </g>
              );
            }),
          )}
        </svg>
        {rows.flatMap((r) => r.ks.map((k) => <Grip key={k} svg={svg} x={X(now[k])} y={r.y} now={now[k]} min={LOW} max={HIGH} kind={hue(k)} label={`Start of a walk: ${STEPS[r.step].name}`} move={(x) => setStart(k, back(x))} nudge={(d) => setStart(k, now[k] + d)} />))}
      </svg>
      <p>Take a starting point in your hand, here or in the text. The two say the same.</p>
    </>
  );
}

/** Two walkers, and the distance between them after each step. */
export function TwoWalkers() {
  const [step, setStep] = useState(0);
  const [x, setX] = useState(1);
  const [y, setY] = useState(11);
  const svg = useRef<SVGSVGElement>(null);
  const [W, L, R] = [960, 60, 900];
  const X = (v: number) => L + ((v - LOW) / (HIGH - LOW)) * (R - L);
  const to = (set: (v: number) => void) => (px: number) => set(clamp(Math.round(LOW + ((px - L) / (R - L)) * (HIGH - LOW)), LOW, HIGH));
  const [a, b] = [walk(STEPS[step].f, x, 5), walk(STEPS[step].f, y, 5)];
  const gap = Math.abs(x - y);
  return (
    <>
      <Choose names={STEPS.map((s) => s.name)} at={step} on={setStep} label="The step" />
      <svg ref={svg} viewBox={`0 0 ${W} 330`} className="art" role="group" aria-label="Two walkers and the distance between them after each step">
        <path d={`M${X(2)} 14V312`} className="guide" />
        <text x={X(2)} y={328} className="num--goal">
          2
        </text>
        {a.map((p, i) => {
          const t = 34 + i * 52;
          const [l, r] = [Math.min(p, b[i]), Math.max(p, b[i])].map((v) => clamp(X(v), 0, W));
          const g = Math.abs(p - b[i]);
          const said = Number.isInteger(g) ? g : Number(g.toFixed(3));
          return (
            <g key={i}>
              <path d={`M${l} ${t}H${r}`} className="gap" />
              {i > 0 && <circle cx={X(p)} cy={t} r={6} className="dot-a" />}
              {i > 0 && <circle cx={X(b[i])} cy={t} r={6} className="dot-b" />}
              {g > 0 &&
                (r - l > 90 ? (
                  <text x={(l + r) / 2} y={t - 8}>
                    {said}
                  </text>
                ) : (
                  <text x={r + 16} y={t + 6} data-start="">
                    {said}
                  </text>
                ))}
            </g>
          );
        })}
        <Grip svg={svg} x={X(x)} y={34} now={x} min={LOW} max={HIGH} kind="a" label="First walker" move={to(setX)} nudge={(d) => setX(clamp(x + d, LOW, HIGH))} />
        <Grip svg={svg} x={X(y)} y={34} now={y} min={LOW} max={HIGH} kind="b" label="Second walker" move={to(setY)} nudge={(d) => setY(clamp(y + d, LOW, HIGH))} />
      </svg>
      <p aria-live="polite">
        {!gap ? (
          "Both begin at the same place, and they stay together."
        ) : (
          <>
            They begin <Mixed v={gap} /> apart. After one step it is <Mixed v={step ? gap * 2 : gap / 2} />, {step ? "twice as much" : "half of it"}, wherever the two stand.
            {!step && " Neither of them has to know where 2 is."}
          </>
        )}
      </p>
    </>
  );
}

const useOwn = () => useSyncExternalStore(onOwn, ownNow, ownNow);
const NAMES = [
  <>
    ½<i>x</i> + ¼
  </>,
  <>
    cos <i>x</i>
  </>,
  <>
    4<i>x</i>(1 − <i>x</i>)
  </>,
];

/** The reader draws a step, and two walkers follow it. */
export function OwnStep() {
  const own = useOwn();
  const svg = useRef<SVGSVGElement>(null);
  const line = useRef<[number, number][] | null>(null);
  const [raw, setRaw] = useState("");
  const [Z, O] = [440, 34];
  const P = (v: number) => O + v * Z;
  const Q = (v: number) => 14 + (1 - v) * Z;
  const { curve, a, b, steps: n } = own;
  const f = (x: number) => at(curve, x);
  const [wa, wb] = [walk(f, a, n), walk(f, b, n)];
  const web = (w: number[]) => `M${P(w[0])} ${Q(0)}` + w.slice(1).map((v) => `V${Q(v)}H${P(v)}`).join("");
  const { q, x } = steepest(curve);
  const mid = Math.round(x * N);
  const from = Math.max(0, mid - 7);
  const first = Math.max(0, n - 7);
  const gaps = wa.slice(first).map((v, i) => Math.abs(v - wb[first + i]));
  const widest = Math.max(1e-9, ...gaps);

  const add = (e: { clientX: number; clientY: number }) => {
    const p = place(svg.current!, e);
    line.current!.push([clamp((p.x - O) / Z, 0, 1), clamp(1 - (p.y - 14) / Z, 0, 1)]);
  };
  const end = () => {
    const c = line.current && drawn(line.current);
    line.current = null;
    setRaw("");
    if (c) setOwn({ curve: c, given: -1, steps: 1 });
  };
  const go = (steps: number) => setOwn({ steps: clamp(steps, 0, 60) });
  const says = verdict(q);
  const steepWord = `Near ${dec(x)}, on the dark piece, the curve is steepest.`;
  return (
    <div className="ownstep">
      <svg ref={svg} viewBox={`0 0 ${Z + 60} ${Z + 74}`} className="art art--square" role="group" aria-label="The curve of a step, with two walks on it">
        <rect
          x={O}
          y={14}
          width={Z}
          height={Z}
          className="field"
          onPointerDown={(e) => {
            line.current = [];
            e.currentTarget.setPointerCapture(e.pointerId);
            add(e);
            e.preventDefault();
          }}
          onPointerMove={(e) => {
            if (!line.current) return;
            const all = e.nativeEvent.getCoalescedEvents?.() ?? [];
            (all.length ? all : [e]).forEach(add);
            setRaw("M" + line.current.map(([u, v]) => `${P(u)} ${Q(v)}`).join("L"));
          }}
          onPointerUp={end}
          onPointerCancel={end}
        />
        <path d={`M${P(0)} ${Q(0)}L${P(1)} ${Q(1)}`} className="diag" />
        <text x={P(0.12)} y={Q(0.12) + 26}>
          stays
        </text>
        <text x={P(0)} y={Q(0) + 24}>
          0
        </text>
        <text x={P(1)} y={Q(0) + 24}>
          1
        </text>
        <path className="curve" d={"M" + curve.map((v, i) => `${P(i / N).toFixed(1)} ${Q(v).toFixed(1)}`).join("L")} />
        {q > 0.001 && <path className="steep" d={"M" + curve.slice(from, mid + 8).map((v, i) => `${P((from + i) / N).toFixed(1)} ${Q(v).toFixed(1)}`).join("L")} />}
        <path className="web hop-a" d={web(wa)} />
        <path className="web hop-b" d={web(wb)} />
        {n > 0 && <circle cx={P(wa[n])} cy={Q(wa[n])} r={6} className="dot-a" />}
        {n > 0 && <circle cx={P(wb[n])} cy={Q(wb[n])} r={6} className="dot-b" />}
        <path className="raw" d={raw} />
        <Grip svg={svg} x={P(a)} y={Q(0)} now={a} min={0} max={1} kind="a" label="Start of the first walker" move={(px) => setOwn({ a: clamp((px - O) / Z, 0, 1) })} nudge={(d) => setOwn({ a: clamp(a + d * 0.02, 0, 1) })} />
        <Grip svg={svg} x={P(b)} y={Q(0)} now={b} min={0} max={1} kind="b" label="Start of the second walker" move={(px) => setOwn({ b: clamp((px - O) / Z, 0, 1) })} nudge={(d) => setOwn({ b: clamp(b + d * 0.02, 0, 1) })} />
      </svg>
      <div className="ownstep__side">
        <p className="lab">Draw a curve from left to right, or begin with</p>
        <Choose names={NAMES} at={own.given} on={(i) => setOwn({ curve: GIVEN[i], given: i, steps: 1 })} label="A step to begin with" />
        <div className="ownstep__said" aria-live="polite">
          {says === "yes" && (
            <p>
              <b>A contraction.</b>{" "}
              {q > 0.001
                ? `${steepWord} Distances there are multiplied by at most ${dec(above(q))}, and nowhere by more. So q = ${dec(above(q))} serves for all pairs, and every walk goes to ${dec(fixed(curve), 3)}.`
                : "It sends everything to one place. After one step the walk has arrived."}
            </p>
          )}
          {says === "no" && (
            <>
              <p>
                <b>Not a contraction.</b> {steepWord} Two places close together there move apart, by a factor of about {dec(q, 1)}. The theorem promises nothing.
              </p>
              <p>Some place is still left alone, since a curve from the left edge to the right one must meet the diagonal. But a walk need not find it.</p>
            </>
          )}
          {says === "edge" && (
            <p>
              <b>On the edge.</b> {steepWord} There it is about as steep as the diagonal, and a drawing is too coarse to say more.
            </p>
          )}
        </div>
        <p className="hands__acts">
          <button type="button" className="btn btn--primary" onClick={() => go(n + 1)}>
            One step
          </button>
          <button type="button" className="drill__link" onClick={() => go(n + 10)}>
            Ten steps
          </button>
          <button type="button" className="drill__link" onClick={() => go(0)}>
            Back to the start
          </button>
        </p>
        <div className="gaps" role="img" aria-label={`Distance between the two walkers after ${n} steps: ${dec(Math.abs(wa[n] - wb[n]), 4)}`}>
          <p className="lab">The distance between the two walkers</p>
          {gaps.map((g, i) => (
            <div key={first + i}>
              <span>{first + i ? `step ${first + i}` : "at first"}</span>
              <i style={{ width: `${(g / widest) * 100}%` }} />
              <b>{dec(g, 4)}</b>
            </div>
          ))}
        </div>
      </div>
    </div>
  );
}

const UP = ["", "", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹"];
/** The steps of a walk laid end to end, each `q` times as long as the one before. */
export function StepsLaid() {
  const [q, set] = useState(0.5);
  const [W, L, R] = [960, 20, 940];
  const all = 1 / (1 - q);
  const unit = (R - L) / Math.max(all, 2);
  const bars: { x: number; w: number }[] = [];
  for (let x = L, w = unit; bars.length < 90 && w > 0.6; x += w, w *= q) bars.push({ x, w });
  const round = Number(all.toFixed(2));
  return (
    <>
      <svg viewBox={`0 0 ${W} 120`} className="art" role="img" aria-label="The steps of a walk laid end to end">
        {bars.map(({ x, w }, i) => (
          <g key={i}>
            <rect x={x} y={34} width={Math.max(0.6, w - 1.5)} height={34} rx={3} className="bar" style={{ opacity: Math.max(0.3, 1 - i * 0.08) }} />
            {w > 44 && i < UP.length && (
              <text x={x + w / 2} y={57} className="sym sym--on">
                {i ? `q${UP[i]}c` : "c"}
              </text>
            )}
          </g>
        ))}
        <path d={`M${L} 88v8H${L + all * unit}v-8`} className="axis" />
        <text x={L + (all * unit) / 2} y={116}>
          {q ? `${Math.abs(round - all) < 1e-9 ? "" : "about "}${round} c` : "c"}
        </text>
      </svg>
      <p>
        For <i>q</i> = <Scrub value={q} min={0} max={0.95} step={0.05} px={16} label="The factor q" show={(v) => v.toFixed(2)} on={(v) => set(Number(v.toFixed(2)))} />
        {q
          ? `, however many steps are added, the walk is never longer than ${Math.abs(round - all) < 1e-9 ? "" : "about "}${round} times the first step. Pull at the number: near 1 the bound becomes large, but it is there.`
          : ": one step, and the walker has arrived."}
      </p>
    </>
  );
}

const GOLD = (1 + Math.sqrt(5)) / 2;
const FIB = [1, 1];
while (FIB.length < 40) FIB.push(FIB.at(-1)! + FIB.at(-2)!);
/** The places of the walk 2, 3/2, 5/3, … Each differs from the goal by exactly (1 − goal)ⁿ divided by its denominator. */
const PLACES = FIB.slice(1, 38).map((_, i) => ({ name: i ? `${FIB[i + 2]}/${FIB[i + 1]}` : "2", off: (1 - GOLD) ** (i + 2) / FIB[i + 1] }));

/** The walk near the place where it closes in, magnified as far as one likes. */
export function Hole() {
  const [z, setZ] = useState(0);
  const [real, setReal] = useState(0);
  const [W, M] = [960, 480];
  const half = 0.42 * 10 ** -z;
  const X = (d: number) => M + (d / half) * (M - 30);
  const unit = 10 ** Math.floor(Math.log10(half * 0.9));
  const marks: number[] = [];
  for (let i = Math.ceil((GOLD - half) / unit); i * unit <= GOLD + half; i++) marks.push(i * unit);
  const seen = PLACES.filter((p) => Math.abs(p.off) <= half * 1.02).slice(0, 9);
  const times = 10 ** z;
  const words: ReactNode = `${times < 1.05 ? "" : `Magnified about ${Number(times.toPrecision(1)).toLocaleString("en-GB")} times. `}${seen[0] ? `The walk comes into view at ${seen[0].name}. ` : ""}${
    real ? "Among the real numbers the walk has somewhere to go." : "However close you look, there are fractions to the left and to the right, and the walk still jumps from side to side. There is no fraction where it closes in."
  }`;
  return (
    <>
      <Choose names={["Only fractions", "All real numbers"]} at={real} on={setReal} label="The numbers there are" />
      <svg viewBox={`0 0 ${W} 210`} className="art" role="img" aria-label="The walk near the place where it closes in">
        <path d={`M0 110H${W}`} className="axis" />
        {marks.map((v) => {
          const x = X(v - GOLD);
          return (
            <g key={v}>
              <path d={`M${x} 106v8`} className="axis" />
              {Math.abs(x - M) > 60 && (
                <text x={clamp(x, 40, W - 40)} y={136} className="num--pale">
                  {v.toFixed(Math.max(1, Math.round(-Math.log10(unit))))}
                </text>
              )}
            </g>
          );
        })}
        {seen.map((p, i) => {
          const x = X(p.off);
          const next = seen[i + 1] && X(seen[i + 1].off);
          const up = i % 2 ? 40 : 62;
          return (
            <g key={p.name}>
              {next !== undefined && <path d={`M${x} 110Q${(x + next) / 2} ${110 - Math.abs(x - next) * 0.18} ${next} 110`} className="hop hop-a" />}
              <circle cx={x} cy={110} r={Math.max(2, 6 - i)} className="dot-a" />
              {i < 3 && (
                <>
                  <path d={`M${x} ${up + 6}V100`} className="guide" />
                  <text x={clamp(x, 50, W - 50)} y={up}>
                    {p.name}
                  </text>
                </>
              )}
            </g>
          );
        })}
        <circle cx={M} cy={110} r={8} className={real ? "found" : "hole"} />
        <text x={M} y={176} className="num--goal">
          {real ? "(1 + √5)/2" : "no fraction is here"}
        </text>
      </svg>
      <label className="zoom">
        <span>Look closer</span>
        <input type="range" min={0} max={8} step={0.01} value={z} onChange={(e) => setZ(Number(e.target.value))} />
      </label>
      <p aria-live="polite">{words}</p>
    </>
  );
}
