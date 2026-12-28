"use client";

import { kept } from "../kit";
import { Choose, Say, Up, and, raised } from "../ring-shared/parts";
import { climb, reduce, shorten, type Letter } from "./words";
import "./own-word.css";

const own = kept<{ w: Letter[] }>({ w: ["D", "J", "J", "D", "D"] });
const GIVEN = ["DJ", "JD", "JJDD", "DJJDD"].map((t) => [...t] as Letter[]);
const MOST = 8;
const RUNGS = [0, 1, 2, 3, 4, 5];
const X = (k: number) => 90 + k * 92;

const times = (l: string, n: number) => (n ? `${l}${n > 1 ? raised(n) : ""}` : "");
const short = ({ i, j }: { i: number; j: number }) => times("J", i) + times("D", j) || "1";
/** 1, x, x²/2, x³/6 … */
const rung = (k: number) => ["1", "x", "x²/2", "x³/6", "x⁴/24", "x⁵/120"][k] ?? `x${raised(k)}/${k}!`;

function Ladder({ w }: { w: Letter[] }) {
  const { i, j } = reduce(w);
  return (
    <Up>
      <svg viewBox="0 0 640 210" className="art" role="img" aria-label={RUNGS.map((k) => `rung ${k} goes to ${climb(w, k) === null ? "the zero polynomial" : `rung ${climb(w, k)}`}`).join(", ")}>
        {RUNGS.map((k) => {
          const to = climb(w, k);
          const end = to === null ? X(k) : X(to);
          const out = to !== null && to > 5;
          return (
            <g key={k}>
              <path className={`hop hop-${to === null ? "b" : "a"}`} d={to === null ? `M${X(k)} 62V108` : out ? `M${X(k)} 62L${X(k) + (end - X(k)) * 0.6} ${62 + 86 * 0.6}` : `M${X(k)} 62L${end} 148`} strokeDasharray={out ? "4 5" : undefined} />
              <circle cx={X(k)} cy={56} r={8} className="dot-a" />
              <text x={X(k)} y={34} className="sym">
                {rung(k)}
              </text>
              {to === null && (
                <text x={X(k)} y={128} className="num--goal">
                  0
                </text>
              )}
              <circle cx={X(k)} cy={154} r={8} className={RUNGS.some((m) => climb(w, m) === k) ? "dot-a" : "hole"} />
              <text x={X(k)} y={190} className="sym">
                {rung(k)}
              </text>
            </g>
          );
        })}
      </svg>
      <Say high="6em">
        <p className="big">{!j ? "Your word loses nothing." : `Your word loses the ${j === 1 ? "constant" : j > RUNGS.length ? `${j} lowest rungs` : `rungs ${and(RUNGS.slice(0, j).map(rung))}`}.`}</p>
        <p>
          {i === j ? "Every other rung comes back to its place." : `Every other rung goes ${Math.abs(i - j) === 1 ? "one place" : `${Math.abs(i - j)} places`} ${i > j ? "up" : "down"}.`}{" "}
          {j ? `On its way the word goes down ${j === 1 ? "one step" : `${j} steps`} below the place where it begins, and what falls off the ladder does not come back.` : "On its way it never goes below the place where it begins."}
          {i > 0 && ` Nothing arrives at ${i === 1 ? "the lowest rung" : `the ${i} lowest rungs`}.`}
        </p>
      </Say>
    </Up>
  );
}

function Rule({ w }: { w: Letter[] }) {
  const r = reduce(w);
  const done = shorten(w).length === w.length;
  const places = RUNGS.map((n) => (n < r.i ? "0" : `x${[...String(n - r.i + r.j)].map((c) => "₀₁₂₃₄₅₆₇₈₉"[Number(c)]).join("")}`)).join(", ");
  const twice = reduce([...w, ...w]);
  return (
    <Say high="9em">
      <p className="big">{done ? `This is ${short(r)}. Nothing more disappears.` : `Somewhere D stands directly before J. Take the two away.`}</p>
      <p>
        {done ? "So it" : `In the end ${short(r)} will be left. It`} sends the sequence x₀, x₁, x₂, … to {places}, …, if D drops the first term and J writes a 0 in front.
      </p>
      <p>
        Twice the word is {short(twice)}
        {short(twice) === short(r) ? ", the same again. So the word is an idempotent." : "."}
      </p>
    </Say>
  );
}

/** A word in D and J in two parts of the text: what it does on the ladder (`ladder`), and what remains of it by the rule DJ = 1 alone (`rule`). */
export default function OwnWord({ show = "ladder" }: { show?: "ladder" | "rule" }) {
  const { w } = own.use();
  const gone = show === "rule" ? w.findIndex((l, k) => l === "D" && w[k + 1] === "J") : -2;
  const add = (l: Letter) => own.set({ w: [l, ...w] });
  return (
    <Up>
      <p>{show === "ladder" ? "Make a word of D and J, and see what it does on the ladder. The letter on the right acts first." : "Your word again. Now nothing is used but DJ = 1."}</p>
      <Choose names={GIVEN.map((g) => <i key={g.join("")}>{g.join("")}</i>)} at={GIVEN.findIndex((g) => g.join() === w.join())} on={(i) => own.set({ w: GIVEN[i] })} label="A word to begin with" />
      <div className="word">
        {w.map((l, k) => (
          <span key={k} data-gone={gone >= 0 && (k === gone || k === gone + 1) ? "" : undefined}>
            {l}
          </span>
        ))}
        {!w.length && <span>1</span>}
        <small />
        {show === "rule" && (
          <button type="button" disabled={gone < 0} onClick={() => own.set({ w: shorten(w) })}>
            Take DJ away
          </button>
        )}
        {(["D", "J"] as const).map((l) => (
          <button key={l} type="button" disabled={w.length >= MOST} onClick={() => add(l)}>
            {l} in front
          </button>
        ))}
        <button type="button" disabled={!w.length} onClick={() => own.set({ w: w.slice(1) })}>
          Remove the first
        </button>
      </div>
      {show === "ladder" ? <Ladder w={w} /> : <Rule w={w} />}
    </Up>
  );
}
