"use client";

import Link from "next/link";
import { useEffect, useState } from "react";
import type { Practice, Question } from "../../lib/problems";
import { drawer, reader } from "../../lib/study/reader";
import { usePaper } from "../../lib/study/store";
import { Html } from "../Html";
import { Answer } from "./Answer";
import "./practice.css";

const JUDGED = ["Whole", "Nearly", "Begun", "Not tried"] as const;
type Judged = (typeof JUDGED)[number];
/** Where the reader is in the paper. It stays in this browser; what they write is kept like every answer. */
interface State {
  at: "before" | "on" | "late" | "read";
  end: number;
  judged: Record<string, Judged>;
}
const FIRST: State = { at: "before", end: 0, judged: {} };

function Item({ q, n, title, state, judge }: { q: Question; n: number; title: string; state: State; judge: (j: Judged) => void }) {
  const late = `${q.id}.after`;
  const [after] = usePaper(`answer:${late}`, title);
  const wrote = !!after?.answer?.source.trim() || !!after?.answer?.hand?.strokes.length;
  return (
    <section className="question">
      <p className="question__n">{n}</p>
      {q.title && <h3 dangerouslySetInnerHTML={{ __html: q.title }} />}
      <Html html={q.ask} />
      {/* What was written in time stays as it was. */}
      <div inert={state.at !== "on"}>
        <Answer id={q.id} title={title} name="answer" review={false} unfolded />
      </div>
      {(state.at === "late" || (state.at === "read" && wrote)) && (
        <div className="question__after" inert={state.at === "read"}>
          <p className="question__n">After the time</p>
          <Answer id={late} title={`${title}, after the time`} name="answer" review={false} unfolded />
        </div>
      )}
      {state.at === "read" && (
        <>
          <div className="practice__said">
            <Html html={q.answer} />
          </div>
          <div className="choose" role="group" aria-label={`How your answer to question ${n} stands`}>
            {JUDGED.map((j) => (
              <button key={j} type="button" aria-pressed={state.judged[q.id] === j} onClick={() => judge(j)}>
                {j}
              </button>
            ))}
          </div>
        </>
      )}
    </section>
  );
}

function Clock({ end, over }: { end: number; over: () => void }) {
  const [now, tick] = useState(() => Date.now());
  const [exact, show] = useState(false);
  const left = Math.max(0, end - now);
  useEffect(() => {
    const beat = setInterval(() => tick(Date.now()), 1000);
    return () => clearInterval(beat);
  }, []);
  useEffect(() => {
    if (!left) over();
  }, [left, over]);
  const minutes = left / 60_000;
  return (
    <>
      <span role="timer">{exact ? `${Math.floor(minutes)} min ${Math.floor((left / 1000) % 60)} s left` : minutes <= 10 ? "The last ten minutes" : `About ${Math.ceil(minutes / 15) * 15} minutes left`}</span>
      <button type="button" className="drill__link" onClick={() => show(!exact)}>
        {exact ? "Hide the clock" : "Show the clock"}
      </button>
    </>
  );
}

/** A paper with a soft clock: what comes in time and what comes later are kept apart, and the reader judges at the end. */
export function TimedPaper({ of, title, paper }: { of: string; title: string; paper: Practice["paper"] }) {
  const key = drawer(`arche-paper:${of}`, reader);
  const [state, set] = useState<State | null>(null);
  useEffect(() => {
    try {
      const was = JSON.parse(localStorage.getItem(key) ?? "null") as State | null;
      set(was && typeof was.end === "number" && was.judged ? was : FIRST);
    } catch {
      set(FIRST);
    }
  }, [key]);
  const put = (s: State) => {
    set(s);
    try {
      localStorage.setItem(key, JSON.stringify(s));
    } catch {
      // No room, or not allowed: the clock runs for as long as the page is open.
    }
  };
  if (!state) return null;
  const all = [...paper.first, ...paper.second];
  const begin = (timed: boolean) => (put({ ...FIRST, at: "on", end: timed ? Date.now() + paper.minutes * 60_000 : 0 }), scrollTo(0, 0));
  if (state.at === "before")
    return (
      <div className="prose" data-study="">
        <p>
          Part one is for everybody: {paper.first.length} questions, about {Math.round((paper.minutes * 0.4) / 5) * 5} minutes. In part two choose {paper.choose} of {paper.second.length}. There one whole solution is worth more than three beginnings.
        </p>
        <p>Use paper and a pen, and no notes. Take it a week or more after the last reading. Nobody gives you a mark. When the time is over you may go on in a second field, so that you see both: what came in time, and what comes at all.</p>
        <p>The questions are meant to be seen once. So begin only when you have the time.</p>
        <p className="practice__acts">
          <button type="button" className="btn btn--primary" onClick={() => begin(true)}>
            Begin, {paper.minutes} minutes
          </button>
          <button type="button" className="btn" onClick={() => begin(false)}>
            Begin without a clock
          </button>
        </p>
      </div>
    );
  const count = (of: Question[], j: Judged) => of.filter((q) => state.judged[q.id] === j).length;
  const back = new Map(all.filter((q) => (state.judged[q.id] ?? "Whole") !== "Whole" && !(paper.second.includes(q) && state.judged[q.id] === "Not tried")).flatMap((q) => q.back.map((p) => [p.href, p.title] as const)));
  const part = (qs: Question[], from: number) =>
    qs.map((q, i) => <Item key={q.id} q={q} n={from + i} title={`${title}, question ${from + i}`} state={state} judge={(j) => put({ ...state, judged: { ...state.judged, [q.id]: j } })} />);
  return (
    <div data-study="">
      {state.at !== "read" && (
        <div className="paper__clock">
          {state.at === "late" ? <span role="status">The time is over. You may go on, in the second field.</span> : state.end ? <Clock end={state.end} over={() => put({ ...state, at: "late" })} /> : <span>No clock</span>}
        </div>
      )}
      <h2>Part one</h2>
      {part(paper.first, 1)}
      <h2>Part two: choose {paper.choose}</h2>
      {part(paper.second, paper.first.length + 1)}
      {state.at !== "read" ? (
        <p className="practice__acts">
          <button type="button" className="btn btn--primary" onClick={() => (put({ ...state, at: "read" }), scrollTo(0, 0))}>
            I have finished. Show me your answers
          </button>
        </p>
      ) : (
        <section className="practice__said" aria-live="polite">
          {Object.keys(state.judged).length === 0 ? (
            <p>Compare each answer with ours, and say how yours stands.</p>
          ) : (
            <p>
              Part one: {count(paper.first, "Whole")} of {paper.first.length} whole. Part two: {count(paper.second, "Whole")} whole, and {paper.choose} were asked for.
            </p>
          )}
          {back.size > 0 && (
            <>
              <p>Worth another visit:</p>
              <ul>
                {[...back].map(([href, t]) => (
                  <li key={href}>
                    <Link href={href} prefetch={false} dangerouslySetInnerHTML={{ __html: t }} />
                  </li>
                ))}
              </ul>
            </>
          )}
          <p className="practice__acts">
            <button type="button" className="drill__link" onClick={() => (put(FIRST), scrollTo(0, 0))}>
              Put the paper back to its beginning. What you wrote stays.
            </button>
          </p>
        </section>
      )}
    </div>
  );
}
