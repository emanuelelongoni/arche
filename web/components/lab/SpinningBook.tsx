"use client";

import { useEffect, useState, type ReactNode } from "react";
import { AXES, NUDGES, UNSEEN, exactWait, across, fit, kinds, type Reading } from "../../lib/lab/book";
import { NOTHING, bookNotes, keepBook, type BookNotes, type Way } from "../../lib/lab/kept";
import { onDone } from "../../lib/study/drilled";
import { Answer } from "../study/Answer";
import { Choose } from "../study/hands/kit";
import { Bench } from "./Bench";
import { Paper } from "./Paper";

const WAYS: [Way, string][] = [
  ["steady", "keeps its axis"],
  ["over", "turns over"],
];
const NAMES = WAYS.map(([, n]) => n);
const placeOf = (w: Way | undefined) => WAYS.findIndex(([v]) => v === w);

/** The lab: say what you expect, measure, predict what nobody measured, and only then read why. */
export function SpinningBook({ why }: { /** The derivation, shown when the reader has compared their prediction. */ why: ReactNode }) {
  const [notes, set] = useState<BookNotes>(NOTHING);
  const [axis, setAxis] = useState(1);
  const [guess, setGuess] = useState("");
  useEffect(() => {
    const read = () => set(bookNotes());
    read();
    return onDone(read);
  }, []);
  // Always from what is kept, so that a second window loses nothing.
  const change = (f: (n: BookNotes) => BookNotes) => {
    const next = f(bookNotes());
    keepBook(next);
    set(next);
  };
  const name = AXES[axis];
  const { expect, saw, readings, said } = notes;
  const line = fit(readings);
  const enough = kinds(readings) > 2 && !!line;
  const told = enough && said !== null;
  const tell = () => {
    const v = parseFloat(guess.replace(",", "."));
    if (v >= 0 && Number.isFinite(v)) change((n) => ({ ...n, said: v }));
  };
  return (
    <>
      <section className="lab__wrap lab__lead">
        <div>
          <h2>Say what you expect</h2>
          <p>Put a rubber band round a book and throw it up with a spin. You can spin it about its long axis, its short axis, or the one of middle length. Does it keep spinning the way you threw it?</p>
          <p>Decide now, for all three. An expectation written down afterwards is worth nothing.</p>
        </div>
        <div className="lab__guess">
          {AXES.map((a) => (
            <div key={a}>
              <span>
                Spun about the <strong>{a}</strong> axis, the book
              </span>
              <Choose names={NAMES} at={placeOf(expect[a])} label={`Expected about the ${a} axis`} on={(i) => change((n) => ({ ...n, expect: { ...n.expect, [a]: WAYS[i][0] } }))} />
            </div>
          ))}
        </div>
      </section>

      <section className="lab__dark">
        <div className="lab__wrap">
          <Bench onAxis={setAxis} onWait={(nudge, wait) => change((n) => ({ ...n, readings: [...n.readings, { nudge, wait }] }))}>
            <div>
              <p className="rig__small">What you see: about the {name} axis, the book</p>
              <Choose names={NAMES} at={placeOf(saw[name])} label={`Seen about the ${name} axis`} on={(i) => change((n) => ({ ...n, saw: { ...n.saw, [name]: WAYS[i][0] } }))} />
              <p className="rig__say" aria-live="polite">
                {!saw[name] ? "" : !expect[name] ? "You wrote down no expectation for this axis." : saw[name] === expect[name] ? "As you expected. Could you say why?" : "You expected otherwise. What had you taken for granted?"}
              </p>
            </div>
          </Bench>
        </div>
      </section>

      <section className="lab__wrap lab__note">
        <div>
          <h2>How long does it wait?</h2>
          <p>About the middle axis the book spins quietly, turns over, and spins quietly again. No throw is perfect: the spin always starts a little off the axis. That angle is the nudge.</p>
          <p>
            Take the middle axis and press <strong>It turned over</strong> each time the pin has swung from one end to the other. Use at least three nudges, and measure each more than once.
          </p>
          <Notebook readings={readings} strike={(i) => change((n) => ({ ...n, readings: n.readings.map((r, j) => (j === i ? { ...r, struck: !r.struck } : r)) }))} />
        </div>
        <div>
          <Paper readings={readings} said={told ? said : null} />
          {enough && (
            <form
              onSubmit={(e) => {
                e.preventDefault();
                tell();
              }}
            >
              <p>
                Now a nudge a thousand times smaller than the smallest on the bench: 0.00001°. You have not measured it. <strong>How long will the book wait?</strong>
              </p>
              <p className="rig__row">
                <input inputMode="decimal" size={6} aria-label="Seconds" value={guess} onChange={(e) => setGuess(e.target.value)} /> <span>seconds</span> <button type="submit">Compare</button>
              </p>
            </form>
          )}
          {told && (
            <dl className="lab__compare">
              {[
                ["you said", said],
                ["the line fitted to your points", line.at + line.per * across(UNSEEN)],
                ["the exact calculation", exactWait(UNSEEN)],
              ].map(([what, much]) => (
                <div key={what}>
                  <dt>{what}</dt>
                  <dd>{Number(much).toFixed(1)} s</dd>
                </div>
              ))}
            </dl>
          )}
        </div>
      </section>

      {told && (
        <section className="lab__wrap lab__why">
          <div>
            <h2>Precision buys very little time</h2>
            <p>A nudge a thousand times smaller does not buy a thousand times the wait. By the line fitted to your points, you wait about {line.per.toFixed(1)} s more each time the nudge shrinks tenfold. How well do your readings follow it?</p>
            <p>What must the tilt be doing while the book seems to spin quietly, if every factor of ten costs nearly the same time? Write down what you think before you open the answer.</p>
            <Answer id="lab.spinning-book/why" title="The book that turns over: why each factor of ten costs nearly the same" size="short" name="answer" question="A book spins freely about its middle axis, a little tilted. Each time the initial tilt is made ten times smaller, the time between two turnovers grows by nearly the same number of seconds. What must the tilt be doing in the meantime?" />
          </div>
          <details>
            <summary>What the tilt does</summary>
            {why}
          </details>
        </section>
      )}
    </>
  );
}

/** All waits, by nudge. What is crossed out stays legible. */
function Notebook({ readings, strike }: { readings: Reading[]; strike: (i: number) => void }) {
  return (
    <>
      <table className="lab__book">
        <thead>
          <tr>
            <th>Nudge</th>
            <th>Waits, in seconds</th>
            <th>Mean</th>
          </tr>
        </thead>
        <tbody>
          {NUDGES.map((n) => {
            const mine = readings.map((r, i) => ({ ...r, i })).filter((r) => r.nudge === n);
            const good = mine.filter((r) => !r.struck);
            return (
              <tr key={n}>
                <td>{n}°</td>
                <td>
                  {mine.map((r) => (
                    <button key={r.i} type="button" aria-pressed={!!r.struck} aria-label={`${r.wait.toFixed(2)} seconds, cross out`} onClick={() => strike(r.i)}>
                      {r.wait.toFixed(2)}
                    </button>
                  ))}
                </td>
                <td>{good.length > 0 && (good.reduce((t, r) => t + r.wait, 0) / good.length).toFixed(2)}</td>
              </tr>
            );
          })}
        </tbody>
      </table>
      <p className="lab__small">Press a reading to cross it out. As in any lab notebook, it stays legible.</p>
    </>
  );
}
