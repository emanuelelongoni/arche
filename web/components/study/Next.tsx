"use client";

import Link from "next/link";
import { Fragment, useCallback, useEffect, useMemo, useRef, useState } from "react";
import type { DrillView } from "../../lib/drill";
import { keep, onDone, type Logged } from "../../lib/study/drilled";
import { ask, DAY, MOST, type Belief } from "../../lib/study/known";
import { answers, beliefOf, choose, due, further, questionFor, said, say, wayTo, type Further, type NextData, type NextReading, type Said } from "../../lib/study/next";
import { Drill } from "../Drill";
import { Grown } from "./Grown";

const STEPS = [
  "I am beginning.",
  "I have met groups, subgroups and cosets.",
  "I have worked with quotient groups and homomorphisms.",
  "I have used group actions and Sylow’s theorems.",
];

const fetched = new Map<string, Promise<DrillView[]>>();
/** The questions of a reading, fetched once. A failure is forgotten, so that one may try again. */
const questions = (r: NextReading) => {
  const f =
    fetched.get(r.slug) ??
    fetch(`/next/questions/${r.slug}`).then((x) => {
      if (!x.ok) throw new Error(`${x.status}`);
      return x.json() as Promise<DrillView[]>;
    });
  fetched.set(r.slug, f);
  f.catch(() => fetched.delete(r.slug));
  return f;
};

/** One question, fetched when it is reached. */
function Asking({ of, id, silent, was, onDone }: { of: NextReading; id: string; silent?: boolean; was?: Logged; onDone?: (r: Logged["result"], given: unknown) => void }) {
  const [drill, set] = useState<DrillView | null>(null);
  const [failed, fail] = useState(false);
  const [again, retry] = useState(0);
  useEffect(() => {
    let gone = false;
    fail(false);
    questions(of).then(
      (all) => !gone && set(all.find((d) => d.id === id) ?? null),
      () => !gone && fail(true),
    );
    return () => void (gone = true);
  }, [of, id, again]);
  if (drill) return <Drill drill={drill} silent={silent} was={was} onDone={(r, given) => onDone?.(r, given)} />;
  if (!failed) return <div className="drill drill--wait" aria-busy="true" />;
  return (
    <p className="drill__tip">
      This question could not be fetched.{" "}
      <button type="button" className="drill__link" onClick={() => retry((n) => n + 1)}>
        Try again
      </button>
    </p>
  );
}

function Interview({ data: d, start }: { data: NextData; start: (from: number, lacks: string[], ask: boolean) => void }) {
  const [from, setFrom] = useState<number | null>(null);
  const [lacks, setLacks] = useState<string[]>([]);
  return (
    <form
      className="next__talk"
      onSubmit={(e) => {
        e.preventDefault();
        if (from !== null) start(from / (STEPS.length - 1), lacks, true);
      }}
    >
      <p>
        At most {MOST} questions about groups find what you have already, and then a reading is proposed that you can follow and that is new to you. Nothing depends on the answers but that proposal: every page stays open to
        you.
      </p>
      <fieldset>
        <legend>How far have you come with groups?</legend>
        {STEPS.map((s, i) => (
          <label key={s} className="opt">
            <input type="radio" name="from" checked={from === i} onChange={() => setFrom(i)} />
            <span>{s}</span>
          </label>
        ))}
      </fieldset>
      <fieldset>
        <legend>Which of these do you know? The questions will not use the others.</legend>
        {d.background.map((b) => (
          <label key={b.id} className="opt">
            <input type="checkbox" checked={!lacks.includes(b.id)} onChange={(e) => setLacks((l) => (e.target.checked ? l.filter((x) => x !== b.id) : [...l, b.id]))} />
            <span>{b.title}</span>
          </label>
        ))}
      </fieldset>
      <p className="next__acts">
        <button type="submit" className="btn btn--primary" disabled={from === null}>
          Begin
        </button>
        <button type="button" className="drill__link" disabled={from === null} onClick={() => start(from! / (STEPS.length - 1), lacks, false)}>
          Propose something without questions
        </button>
      </p>
    </form>
  );
}

/** Why this reading, in words. Only what the choice was really made by. */
function Why({ data: d, belief: b, of, goal }: { data: NextData; belief: Belief; of: number; goal: string | null }) {
  const r = d.readings[of];
  const name = (i: number) => (
    <Link key={i} href={d.readings[i].href}>
      <span dangerouslySetInnerHTML={{ __html: d.readings[i].title }} />
    </Link>
  );
  const weak = r.needs.filter((i) => b.held[i] < 0.7);
  const firm = r.needs.filter((i) => b.held[i] >= 0.7);
  const aim = goal && wayTo(d, goal).has(of) ? d.inquiries.find((q) => q.id === goal)?.title : null;
  const list = (l: number[]) => l.flatMap((i, k) => [k ? (k === l.length - 1 ? " and " : ", ") : "", name(i)]);
  return (
    <p className="why">
      {!r.needs.length && "It needs nothing before it. "}
      {firm.length > 0 && <>You seem to have what it needs: {list(firm)} </>}
      {weak.length > 0 && (
        <>
          Whether you have {firm.length ? "this too" : "what it needs"} is less certain, so look there first if the beginning is hard: {list(weak)}{" "}
        </>
      )}
      {r.opens > 1 && `${r.opens} later readings stand on it. `}
      {aim && `It is on the way to “${aim}”. `}
      {!r.written && "It is not written as a text yet: its statements and proofs stand together on one page."}
    </p>
  );
}

const state = (p: number) => (p >= 0.75 ? "have" : p >= 0.4 ? "perhaps" : "open");
const STATE = { have: "you seem to have it", perhaps: "not certain", open: "not yet" };

export function Next({ data: d }: { data: NextData }) {
  // What this browser remembers is known only after the page has come alive.
  const [s, set] = useState<Said | null>(null);
  const [log, setLog] = useState<Logged[]>([]);
  const [again, askAgain] = useState<{ of: number; id: string; done: boolean } | null>(null);
  const box = useRef<HTMLElement>(null);
  const load = useCallback(() => {
    set(said());
    setLog(answers());
  }, []);
  useEffect(() => {
    load();
    // Another window, or the same page come back to.
    const seen = () => document.visibilityState === "visible" && load();
    const off = onDone(load);
    document.addEventListener("visibilitychange", seen);
    return () => {
      off();
      document.removeEventListener("visibilitychange", seen);
    };
  }, [load]);
  const now = Date.now();
  const belief = useMemo(() => (s && s.from !== null ? beliefOf(d, log, s) : null), [d, log, s]);
  const change = (f: (s: Said) => void) => set(say(f));

  const asking = !!s?.began && !s.ended;
  const inPlacement = s?.began ? log.filter((l) => l.by === "next" && l.at >= s.began! && l.at <= (s.ended ?? Infinity)) : [];
  // The next question of the placement: a reading, and one of its questions that was not asked in it.
  const now_ = useMemo(() => {
    if (!asking || !belief || !s?.began) return null;
    const free = d.readings.map((_, i) => questionFor(d, i, log, s, s.began!));
    const count = log.filter((l) => l.by === "next" && l.at >= s.began!).length;
    const of = ask(belief, free.map((q) => q !== null), d.readings.map((r, i) => r.questions.find((q) => q.id === free[i])?.guess ?? 0.2), count);
    return of === null ? null : { of, id: free[of]!, count };
  }, [asking, belief, d, log, s]);
  // Nothing more is worth asking.
  useEffect(() => {
    if (asking && belief && !now_) set(say((x) => void (x.ended = Date.now())));
  }, [asking, belief, now_]);

  if (!s) return <div className="drill--wait" aria-busy="true" />;
  const answered = (of: number, id: string, result: Logged["result"], given: unknown) => {
    const q = d.readings[of].questions.find((x) => x.id === id)!;
    const p = belief!.held[of] * 0.88 + (1 - belief!.held[of]) * q.guess;
    keep((k) => k.log.push({ drill: id, result, given, at: Date.now(), by: "next", p: Math.round(p * 100) / 100 }));
  };
  const top = () => requestAnimationFrame(() => box.current?.focus());

  if (s.from === null || !belief)
    return (
      <div className="desk next">
        <Interview
          data={d}
          start={(from, lacks, questions) => {
            const at = Date.now();
            change((x) => Object.assign(x, { from, lacks, began: questions ? at : null, ended: null }));
            top();
          }}
        />
      </div>
    );

  if (asking)
    return (
      <div className="desk next">
        <section className="pile next__ask" data-last="" ref={box} tabIndex={-1} aria-label="Questions" data-study="">
          <header>
            <span>
              Question {(now_?.count ?? inPlacement.length) + 1}, of {MOST} at the most
            </span>
          </header>
          {now_ && (
            <Asking
              key={now_.id}
              of={d.readings[now_.of]}
              id={now_.id}
              silent
              onDone={(r, given) => {
                answered(now_.of, now_.id, r, given);
                setLog([...answers()]);
                top();
              }}
            />
          )}
        </section>
        <p className="quiet next__hint">
          The answers are shown at the end. “Not sure” is worth more here than a guess.{" "}
          <button type="button" className="drill__link" onClick={() => change((x) => void (x.ended = Date.now()))}>
            Stop here
          </button>
        </p>
      </div>
    );

  const chosen = choose(d, belief, log, s, now);
  const back = due(d, belief, log, now).slice(0, 5);
  const deeper = further(d, belief, log, s, now, "deepen");
  const elsewhere = further(d, belief, log, s, now, "expand");
  const known = (r: { id: string }, has: boolean) => change((x) => void (x.says[r.id] = { has, at: Date.now() }));
  const Acts = ({ of }: { of: { id: string } }) => (
    <p className="next__acts">
      <button type="button" className="rows__let" onClick={() => known(of, true)}>
        I know this
      </button>
      <button type="button" className="rows__let" onClick={() => change((x) => void (x.later[of.id] = Date.now() + 7 * DAY))}>
        Not this week
      </button>
    </p>
  );
  const Offer = ({ of, first }: { of: number; first?: boolean }) => {
    const r = d.readings[of];
    return (
      <li data-first={first || undefined}>
        <Link href={r.href} className="next__title">
          <span dangerouslySetInnerHTML={{ __html: r.title }} />
        </Link>
        <Why data={d} belief={belief} of={of} goal={s.goal} />
        <Acts of={r} />
      </li>
    );
  };
  const Step = ({ of: f }: { of: Further }) => (
    <section className="next__step" data-kind={f.kind}>
      <h2 className="t-h2">{f.kind === "deepen" ? "Go deeper" : `Look across, to ${f.in!.toLowerCase()}`}</h2>
      <ul className="rows next__offers">
        <li>
          <Link href={f.href} className="next__title">
            <span dangerouslySetInnerHTML={{ __html: f.title }} />
          </Link>
          <p className="why">
            {f.idea && `The idea is “${f.idea}”. `}
            <span dangerouslySetInnerHTML={{ __html: f.why }} /> It starts from{" "}
            {f.from.map((i, k) => (
              <Fragment key={i}>
                {k > 0 && " and "}
                <Link href={d.readings[i].href}>
                  <span dangerouslySetInnerHTML={{ __html: d.readings[i].title }} />
                </Link>
              </Fragment>
            ))}
          </p>
          <Acts of={f} />
        </li>
      </ul>
    </section>
  );
  return (
    <div className="desk next">
      <section ref={box} tabIndex={-1} aria-label="What to read next">
        {chosen.length ? (
          <>
            <h2 className="t-h2">Go on</h2>
            <ul className="rows next__offers">
              <Offer key={d.readings[chosen[0]].id} of={chosen[0]} first />
            </ul>
            {chosen.length > 1 && (
              <details className="next__all">
                <summary>Or go on with {chosen.length === 2 ? "another reading" : `one of ${chosen.length - 1} others`}</summary>
                <ul className="rows next__offers">
                  {chosen.slice(1).map((of) => (
                    <Offer key={d.readings[of].id} of={of} />
                  ))}
                </ul>
              </details>
            )}
          </>
        ) : (
          <p>
            Nothing is left to propose among the readings on groups. <Link href="/plan">The plan</Link> shows the other subjects.
          </p>
        )}
        <p className="next__goal">
          <label>
            Is there something you want to reach?{" "}
            <select value={s.goal ?? ""} onChange={(e) => change((x) => void (x.goal = e.target.value || null))}>
              <option value="">Nothing in particular</option>
              {d.inquiries.map((q) => (
                <option key={q.id} value={q.id}>
                  {q.title}
                </option>
              ))}
            </select>
          </label>
        </p>
      </section>

      {deeper && <Step of={deeper} />}
      {elsewhere && <Step of={elsewhere} />}

      {(back.length > 0 || again) && (
        <section>
          <h2 className="t-h2">Keep</h2>
          <p className="quiet">You had these some time ago. One question each shows whether they are still there.</p>
          <ul className="rows">
            {[...new Set([...(again ? [again.of] : []), ...back])].map((of) => (
              <li key={of}>
                <Link href={d.readings[of].href}>
                  <span dangerouslySetInnerHTML={{ __html: d.readings[of].title }} />
                </Link>{" "}
                {again?.of === of ? (
                  <div className="pile" data-last="" data-study="">
                    <Asking
                      of={d.readings[of]}
                      id={again.id}
                      onDone={(r, given) => {
                        answered(of, again.id, r, given);
                        askAgain({ ...again, done: true });
                      }}
                    />
                    {again.done && (
                      <p className="pile__next">
                        <button
                          type="button"
                          className="btn btn--primary"
                          onClick={() => {
                            askAgain(null);
                            load();
                          }}
                        >
                          Close
                        </button>
                      </p>
                    )}
                  </div>
                ) : (
                  <button
                    type="button"
                    className="rows__let"
                    disabled={!!again && !again.done}
                    onClick={() => {
                      const id = questionFor(d, of, log, s);
                      if (id) askAgain({ of, id, done: false });
                    }}
                  >
                    Ask me
                  </button>
                )}
              </li>
            ))}
          </ul>
        </section>
      )}

      <section>
        <h2 className="t-h2">Where you are</h2>
        <Grown data={d} belief={belief} chosen={chosen} />
        <details className="next__all">
          <summary>All {d.readings.length} readings, and what you seem to have. Correct it where it is wrong.</summary>
          {d.inquiries.map((q) => (
            <div key={q.id}>
              <h3>{q.title}</h3>
              <ul className="rows">
                {d.readings.map((r, i) =>
                  r.inquiry !== q.id ? null : (
                    <li key={r.id} data-state={state(belief.held[i])}>
                      <Link href={r.href}>
                        <span dangerouslySetInnerHTML={{ __html: r.title }} />
                      </Link>
                      <span className="tag">{STATE[state(belief.held[i])]}</span>{" "}
                      {state(belief.held[i]) !== "have" && (
                        <button type="button" className="rows__let" onClick={() => known(r, true)}>
                          I know this
                        </button>
                      )}
                      {state(belief.held[i]) !== "open" && (
                        <button type="button" className="rows__let" onClick={() => known(r, false)}>
                          I do not
                        </button>
                      )}
                    </li>
                  ),
                )}
              </ul>
            </div>
          ))}
        </details>
        {inPlacement.length > 0 && (
          <details className="next__all">
            <summary>
              Your answers to the {inPlacement.length === 1 ? "one question" : `${inPlacement.length} questions`}, with explanations
            </summary>
            <Shown data={d} log={inPlacement} />
          </details>
        )}
        <p className="next__acts">
          <button
            type="button"
            className="rows__let"
            onClick={() => {
              change((x) => Object.assign(x, { from: null, began: null, ended: null }));
              top();
            }}
          >
            {inPlacement.length ? "Ask me anew" : "Ask me some questions after all"}
          </button>
        </p>
      </section>
      <p className="quiet next__foot">
        This is a guess from few answers, made in your browser and kept there. Answers to the exercises in the readings change it too. Nothing is closed to you, and nothing is counted.
      </p>
    </div>
  );
}

/** The questions of the placement again, as they were answered. */
function Shown({ data: d, log }: { data: NextData; log: Logged[] }) {
  return (
    <ol className="next__shown">
      {log.map((l) => {
        const of = d.readings.find((r) => r.questions.some((q) => q.id === l.drill));
        return (
          of && (
            <li key={l.at}>
              <Asking of={of} id={l.drill} was={l} />
            </li>
          )
        );
      })}
    </ol>
  );
}

/** At the top of the desk: the one proposal, or the way to it. */
export function NextLine({ data: d }: { data: NextData }) {
  const [first, set] = useState<{ r: NextReading | null; back: number } | null>(null);
  useEffect(() => {
    const look = () => {
      const s = said();
      if (s.from === null) return set({ r: null, back: 0 });
      const log = answers();
      const b = beliefOf(d, log, s);
      const [i] = choose(d, b, log, s, Date.now());
      set({ r: i === undefined ? null : d.readings[i], back: due(d, b, log, Date.now()).length });
    };
    look();
    return onDone(look);
  }, [d]);
  return (
    <section className="next__line">
      <h2 className="t-h2">
        <Link href="/next">What next?</Link>
      </h2>
      {first && (
        <p>
          {first.r ? (
            <Link href={first.r.href}>
              <span dangerouslySetInnerHTML={{ __html: first.r.title }} />
            </Link>
          ) : (
            "A few questions find what you have already, and what is worth reading now."
          )}
          {first.back > 0 && (
            <>
              {" "}
              Before that, <Link href="/next">{first.back === 1 ? "one thing" : `${first.back} things`} to come back to</Link>.
            </>
          )}
        </p>
      )}
    </section>
  );
}
