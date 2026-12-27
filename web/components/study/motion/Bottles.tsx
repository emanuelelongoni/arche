"use client";

import { useState } from "react";
import { PAIRS, PORTIONS, STEPS, TESTS, fill, left, separate, type Pair, type Sample } from "./bottle-case";

const NAMES = ["A", "B", "C"];
const SAY: Record<Pair, string> = { neighbours: "neighbours", between: "one between", opposite: "opposite" };

interface Line {
  text: string;
  cost: number;
  bottle?: number;
  samples: Sample[];
  struck?: string;
}
export interface BottlesState {
  /** Fixes what is in the bottles. Without it they are still empty. */
  seed: number | null;
}
export const BOTTLES: BottlesState = { seed: null };

const amount = (share: number) => (share > 0.9999 ? "all" : share < 0.001 ? "less than 0.1 in 100" : `${(share * 100).toFixed(1)} in 100`);
const degrees = (t: number) => `${t.toFixed(1)}°`;

/** Three bottles with the three pairs, a budget, a notebook that forgets nothing, and a case that opens at the end. */
export function Bottles({ state }: { state?: Partial<BottlesState>; onChange?: (s: BottlesState) => void }) {
  const [seed, setSeed] = useState<number | null>(state?.seed ?? null);
  const [lines, setLines] = useState<Line[]>([]);
  const [bottle, setBottle] = useState(0);
  const [test, setTest] = useState(0);
  const [mix, setMix] = useState(["", ""]);
  const [strike, setStrike] = useState<number | null>(null);
  const [reason, setReason] = useState("");
  const [answer, setAnswer] = useState(["", "", ""]);
  const [open, setOpen] = useState(false);

  const begin = () => {
    setSeed(Math.floor(Math.random() * 2 ** 31));
    setLines([]);
    setMix(["", ""]);
    setStrike(null);
    setAnswer(["", "", ""]);
    setOpen(false);
  };
  if (seed === null)
    return (
      <div className="motion" data-study="">
        <p className="motion__do">
          <button type="button" onClick={begin}>
            Fill the three bottles
          </button>
          <span>They are filled at random, and only for you.</span>
        </p>
      </div>
    );

  const inside = fill(seed);
  const rest = PORTIONS - lines.reduce((sum, l) => sum + l.cost, 0);
  const samples = lines.flatMap((l, i) => l.samples.map((s, k) => ({ ...s, name: `${i + 1}${"abc"[k]}`, bottle: l.bottle! })));
  const add = (l: Line) => setLines([...lines, l]);
  const run = () => {
    const found = separate(inside, bottle, test, seed + 7919 * (lines.length + 1));
    add({ text: `Bottle ${NAMES[bottle]}, separated ${TESTS[test].name}`, cost: TESTS[test].cost, bottle, samples: found });
  };
  const two = mix.map((name) => samples.find((s) => s.name === name));
  const melt = () => {
    const [a, b] = two;
    if (!a || !b) return;
    const text = `${a.name} mixed with ${b.name} melts ${a.product === b.product ? "as before" : "lower than either of them"}`;
    add({ text, cost: 1, samples: [] });
  };

  const trusted = NAMES.map((_, b) => new Set(lines.filter((l) => l.bottle === b && l.struck === undefined).flatMap((l) => l.samples.map((s) => s.product))));
  const ever = NAMES.map((_, b) => new Set(lines.filter((l) => l.bottle === b).flatMap((l) => l.samples.map((s) => s.product))));
  const ways = left(trusted).length;
  const named = answer.filter((a) => a !== "open");
  const wrong = answer.some((a, i) => a !== "open" && a !== inside.holds[i]);
  const verdict = wrong
    ? "At least one name is wrong. Look for the finding, or the missing finding, on which it rested."
    : named.length === 0
      ? ways === 1
        ? "You said “not yet”. But what you found was already enough."
        : "“Not yet” was the right answer. What you found does not settle it."
      : ways === 1
        ? "The names you gave are right, and the lines that you did not strike out leave no other way."
        : `The names you gave are right. But the lines that you did not strike out also fit ${ways - 1 === 1 ? "another way" : `${ways - 1} other ways`} to name the bottles.`;

  return (
    <div className="motion bottles" data-study="">
      <p className="motion__say" aria-live="polite">
        <b>{rest}</b> of {PORTIONS} portions left.
      </p>
      {!open && (
        <>
          <div className="motion__set">
            <label>
              Bottle
              <select value={bottle} onChange={(e) => setBottle(Number(e.target.value))}>
                {NAMES.map((n, i) => (
                  <option key={n} value={i}>
                    {n}
                  </option>
                ))}
              </select>
            </label>
            <label>
              put a third bromine in and separate
              <select value={test} onChange={(e) => setTest(Number(e.target.value))}>
                {TESTS.map((t, i) => (
                  <option key={t.name} value={i}>
                    {t.name}: {t.cost === 1 ? "1 portion" : `${t.cost} portions`}, sees {t.least * 100} in 100
                  </option>
                ))}
              </select>
            </label>
          </div>
          <p className="motion__do">
            <button type="button" onClick={run} disabled={TESTS[test].cost > rest}>
              Do it
            </button>
          </p>
          {samples.length > 1 && (
            <>
              <div className="motion__set">
                {[0, 1].map((k) => (
                  <label key={k}>
                    {k ? "with" : "Mix"}
                    <select aria-label={k ? "second sample" : "first sample"} value={mix[k]} onChange={(e) => setMix(k ? [mix[0], e.target.value] : [e.target.value, mix[1]])}>
                      <option value="">a sample</option>
                      {samples.map((s) => (
                        <option key={s.name} value={s.name}>
                          {s.name} from {NAMES[s.bottle]}, {degrees(s.shown)}
                        </option>
                      ))}
                    </select>
                  </label>
                ))}
              </div>
              <p className="motion__do">
                <button type="button" onClick={melt} disabled={rest < 1 || !two[0] || !two[1] || two[0].name === two[1].name}>
                  Melt the mixture
                </button>
                <span>1 portion</span>
              </p>
            </>
          )}
        </>
      )}
      {lines.length > 0 && (
        <ol className="bottles__book" aria-label="Notebook">
          {lines.map((l, i) => (
            <li key={i}>
              <span data-struck={l.struck !== undefined || undefined}>
                {l.text}
                {l.samples.length > 0 && ": "}
                {l.samples.map((s, k) => `${i + 1}${"abc"[k]} melts at ${degrees(s.shown)}`).join(", ")}
              </span>
              {l.struck !== undefined && <small> Struck out: {l.struck}</small>}
              {!open && l.struck === undefined && strike !== i && (
                <button type="button" className="bottles__strike" onClick={() => (setStrike(i), setReason(""))}>
                  strike out
                </button>
              )}
              {!open && strike === i && (
                <form
                  onSubmit={(e) => {
                    e.preventDefault();
                    if (!reason.trim()) return;
                    setLines(lines.map((m, j) => (j === i ? { ...m, struck: reason.trim() } : m)));
                    setStrike(null);
                  }}
                >
                  <label>
                    Why? <input value={reason} onChange={(e) => setReason(e.target.value)} autoFocus />
                  </label>
                  <button type="submit" className="bottles__strike" disabled={!reason.trim()}>
                    strike out
                  </button>
                </form>
              )}
            </li>
          ))}
        </ol>
      )}
      {lines.length > 0 && !open && (
        <>
          <div className="motion__set">
            {NAMES.map((n, i) => (
              <label key={n}>
                {n} holds
                <select value={answer[i]} onChange={(e) => setAnswer(answer.map((a, j) => (j === i ? e.target.value : a)))}>
                  <option value="">your result</option>
                  {PAIRS.map((p) => (
                    <option key={p} value={p}>
                      {SAY[p]}
                    </option>
                  ))}
                  <option value="open">not yet known</option>
                </select>
              </label>
            ))}
          </div>
          <p className="motion__do">
            <button type="button" onClick={() => setOpen(true)} disabled={answer.includes("")}>
              Open the case
            </button>
            <span>After this nothing can be changed.</span>
          </p>
        </>
      )}
      {open && (
        <>
          <table className="motion__table">
            <thead>
              <tr>
                <th scope="col">bottle</th>
                <th scope="col">you said</th>
                <th scope="col">it holds</th>
              </tr>
            </thead>
            <tbody>
              {NAMES.map((n, b) => (
                <tr key={n}>
                  <th scope="row">{n}</th>
                  <td>{answer[b] === "open" ? "not yet" : SAY[answer[b] as Pair]}</td>
                  <td>{SAY[inside.holds[b]]}</td>
                </tr>
              ))}
            </tbody>
          </table>
          <p className="motion__say">{verdict}</p>
          <p className="motion__say">What came out, with the steps round the ring between the bromines:</p>
          <ul className="bottles__book">
            {NAMES.map((n, b) => (
              <li key={n}>
                {n}:{" "}
                {inside.shares[b]
                  .map((share, p) => ({ share, p }))
                  .filter(({ share }) => share > 0)
                  .map(({ share, p }) => `${amount(share)} with ${STEPS[p]}${ever[b].has(p) ? "" : " (not found)"}`)
                  .join("; ")}
              </li>
            ))}
          </ul>
          <p className="motion__say">
            Pure, the products melt at {inside.melts.map((m, p) => `${degrees(m)} (${STEPS[p]})`).join(", ")}. Your thermometer always showed {degrees(Math.abs(inside.zero))} too{" "}
            {inside.zero < 0 ? "little" : "much"}. This does no harm as long as you only compare. The amounts and the temperatures are invented, the numbers of products are not.
          </p>
          <p className="motion__say">
            We let a program play 20,000 readers. All of them separated each bottle once, carefully. Those who took the numbers as final were wrong in 38 of 100 cases. Those who
            concluded only from what they had found were never wrong, but in 35 of 100 cases they had to say “not yet”.
          </p>
          <p className="motion__do">
            <button type="button" onClick={begin}>
              New bottles
            </button>
          </p>
        </>
      )}
    </div>
  );
}
