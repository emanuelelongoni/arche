"use client";

import { Choose, Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { Pieces, Say, about, graph } from "../prob-shared/parts";
import { averaged, judge, type Rule } from "./rule";

const own = kept<{ rule: Rule; N: number }>({ rule: { u: 0.5, v: 1, w: 0 }, N: 40 });
const GIVEN: { name: string; rule: Rule }[] = [
  { name: "half and half", rule: { u: 0.5, v: 1, w: 0 } },
  { name: "twice the average, minus 1", rule: { u: 0, v: 2, w: -1 } },
  { name: "the largest ticket", rule: { u: 1, v: 0, w: 0 } },
  { name: "6/5 of the largest, minus 1", rule: { u: 1.2, v: 0, w: -1 } },
  { name: "always 40", rule: { u: 0, v: 0, w: 40 } },
];
const near = (a: Rule, b: Rule) => Math.abs(a.u - b.u) + Math.abs(a.v - b.v) + Math.abs(a.w - b.w) < 1e-6;
const UNBIASED: Rule = { u: 1.25, v: 0, w: -1 };
const SIZES = Array.from({ length: 57 }, (_, i) => i + 4);
const exact = (x: number) => String(Math.round(x * 1e5) / 1e5);
/** The rule after averaging, in words. */
const inWords = ({ u, w }: { u: number; w: number }) => (u ? `${u === 1 ? "" : `${exact(u)} times `}the largest ticket${w ? `, ${w < 0 ? "minus" : "plus"}\u00a0${Math.abs(w)}` : ""}` : `the fixed number ${w}`);
const amount = (x: number) => (x >= 100 ? dec(x, 0) : dec(x, 1));
const amounts = (x: number) => about(x, x >= 100 ? 0 : 1);

function Error({ rule, N }: { rule: Rule; N: number }) {
  const [was, now] = [judge(rule, N), judge(averaged(rule), N)];
  const full = Math.max(was.error, 1e-9);
  return (
    <div className="duo">
      <div>
        <Pieces
          full={full}
          rows={[
            { name: "your rule", parts: [was.bias ** 2, was.stays, was.gone], says: amount(was.error) },
            { name: "averaged", parts: [now.bias ** 2, now.stays], says: amount(now.error) },
          ]}
        />
        <p className="lab">
          <span className="pb-key" />
          square of the bias, <span className="pb-key pb-key--2" />
          variance, <span className="pb-key pb-key--3" />
          the part of the variance that averaging removes
        </p>
      </div>
      <Say tall={12.2} narrow={18.5}>
        <p className="big">
          Mean squared error {amounts(was.error)}
          {rule.v ? `, and averaged ${amounts(now.error)}` : ""}.
        </p>
        <p>
          {Math.abs(was.bias) < 1e-9 ? "For this box your rule is right on average. " : `For this box your rule is ${about(Math.abs(was.bias), 1)} too ${was.bias > 0 ? "large" : "small"} on average. `}
          {N === 4
            ? "All four tickets are drawn, so every draw is the same, and there is no variance."
            : !rule.v
              ? rule.u
                ? "It uses only the largest ticket already, so averaging over the draws with the same largest ticket changes nothing."
                : "It does not look at the tickets at all. It has no variance, and averaging changes nothing."
              : `For the draws with the same largest ticket it can give different answers. Their average is ${inWords(averaged(rule))}. The bias has not changed.`}
        </p>
      </Say>
    </div>
  );
}

const spans = (all: number[]) => {
  const out: [number, number][] = [];
  for (const N of all) {
    if (out.length && out.at(-1)![1] === N - 1) out.at(-1)![1] = N;
    else out.push([N, N]);
  }
  return out.map(([a, b]) => (a === b ? `${a}` : `${a} to ${b}`)).join(", ");
};

function Everywhere({ rule, N }: { rule: Rule; N: number }) {
  const mine = averaged(rule);
  const against = (n: number) => judge(mine, Math.round(n)).error / judge(UNBIASED, Math.round(n)).error;
  const root = (r: Rule, n: number) => Math.sqrt(judge(r, Math.round(n)).error);
  const [X, Y] = [(n: number) => 40 + (n - 4) * 9.4, (e: number) => 250 - e * 95];
  const wins = SIZES.filter((n) => judge(mine, n).error < judge(UNBIASED, n).error - 1e-9);
  const same = near(mine, UNBIASED);
  /** The drawing ends at this quotient. */
  const top = 2.4;
  const outside = SIZES.slice(1).every((n) => against(n) > top + 1e-9);
  return (
    <div className="duo">
      <svg viewBox="0 -30 600 330" className="art" role="img" aria-label="The mean squared error of your averaged rule divided by that of 1.25 times the largest ticket minus 1, for boxes with 5 to 60 tickets">
        <path className="axis" d="M34 250H580M34 250V20" />
        <path className="guide" d={`M${X(N)} 250V20`} />
        <path className="pb-line pb-line--other" d={`M${X(4)} ${Y(1)}H${X(60)}`} />
        {/* The whole curve, cut at the top of the drawing: a part between two sizes stays visible, also if only one of them lies below. */}
        <svg x={0} y={Y(top) - 3} width={600} height={255 - Y(top)} viewBox={`0 ${Y(top) - 3} 600 ${255 - Y(top)}`}>
          <path className="pb-line" d={graph(against, 5, 60, X, Y, 0, Infinity, 55)} />
        </svg>
        {[4, 20, 40, 60].map((n) => (
          <text key={n} x={X(n)} y={288}>
            {n}
          </text>
        ))}
        <text x={34} y={3} data-start="">
          quotient of the errors, up to {top}
        </text>
        {outside && (
          <text x={304} y={90}>
            all quotients lie above {top}
          </text>
        )}
      </svg>
      <Say tall={18.4} narrow={26.2}>
        <p className="big">{same ? "Averaged, yours is the unbiased rule itself." : !wins.length ? "Averaged, your rule is better for none of the boxes shown." : wins.length === SIZES.length - 1 ? "Averaged, your rule is better for all boxes shown with more than 4 tickets." : `Of the boxes shown, your averaged rule is better for N from ${spans(wins)}.`}</p>
        <p>
          For 5 to 60 tickets the green curve divides the mean squared error of your rule after averaging by that of the unbiased rule, <span style={{ whiteSpace: "nowrap" }}>1.25 times</span> the largest ticket minus&nbsp;1. (For 4 tickets this one makes no error.) Yours is now {inWords(mine)}. For {N} tickets the roots of the two errors are {about(root(mine, N), 1)} and {about(root(UNBIASED, N), 1)}.
        </p>
      </Say>
    </div>
  );
}

/** A rule for four tickets, made by the reader: its error in two or three pieces (`error`), and against the unbiased rule for every box (`everywhere`). */
export default function OwnRule({ show = "error" }: { show?: "error" | "everywhere" }) {
  const { rule, N } = own.use();
  const put = (r: Partial<Rule>) => own.set({ rule: { ...rule, ...r } });
  return (
    <>
      <p>
        {show === "error" ? "Make a rule of your own" : "Your rule"}: <Scrub value={rule.u} min={0} max={2} step={0.05} px={12} label="Factor of the largest ticket" show={(v) => dec(v)} on={(u) => put({ u: Math.round(u * 100) / 100 })} /> times the largest ticket, plus <Scrub value={rule.v} min={0} max={2} step={0.25} px={24} label="Factor of the average" show={(v) => dec(v)} on={(v) => put({ v })} /> times the average, plus <Scrub value={rule.w} min={-5} max={60} px={10} label="Number to add" on={(w) => put({ w })} />. The box holds <Scrub value={N} min={4} max={60} px={8} label="Tickets in the box" on={(n) => own.set({ N: n })} /> tickets.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => near(g.rule, rule))} on={(i) => own.set({ rule: GIVEN[i].rule })} label="A rule to begin with" />
      {show === "error" ? <Error rule={rule} N={N} /> : <Everywhere rule={rule} N={N} />}
    </>
  );
}
