"use client";

import Link from "next/link";
import { Fragment, useCallback, useEffect, useMemo, useRef, useState, type ReactNode } from "react";
import { begin, failure } from "../../lib/diagnostics/probe";
import { onDone, type Logged } from "../../lib/study/drilled";
import { ask, DAY, type Belief } from "../../lib/study/known";
import {
  answers,
  asked,
  beliefOf,
  byReading,
  choose,
  mostDoubt,
  nextCheck,
  due,
  further,
  questionFor,
  said,
  say,
  scopeOf,
  TAKES,
  today,
  type Further,
  type Item,
  type NextData,
  type NextReading,
  type Said,
} from "../../lib/study/next";
import { aim as aimOf } from "../../lib/study/path";
import { compose, progress, settled } from "../../lib/study/stretch";
import { EVERYTHING, wayTo } from "../../lib/study/way";
import { chapterOf, hrefOf, whyOf } from "../../lib/study/works";
import { answered, Asking, Back, FromMemory } from "./Asked";
import { Calendar } from "./Calendar";
import { Grown } from "./Grown";
import { data } from "./readings";
import { Talk } from "./Talk";
import { Weeks } from "./Weeks";

/** During an assessment the belief is worked out after every answer, so it is drawn more roughly. */
const QUICK = 600;
const name = (r: { title: string }) => <span dangerouslySetInnerHTML={{ __html: r.title }} />;
const listed = (l: ReactNode[]) => l.map((x, k) => <Fragment key={k}>{[k ? (k === l.length - 1 ? " and " : ", ") : "", x]}</Fragment>);

/** Why this reading, in words. Only what the choice was really made by. */
function Why({ data: d, belief: b, of, goal, minutes }: { data: NextData; belief: Belief; of: number; goal: string | null; minutes: number }) {
  const r = d.readings[of];
  const link = (i: number) => <Link href={d.readings[i].href}>{name(d.readings[i])}</Link>;
  const weak = r.needs.filter((i) => b.held[i] < 0.7);
  const firm = r.needs.filter((i) => b.held[i] >= 0.7);
  const aim = goal && goal !== EVERYTHING && wayTo(d, goal).has(of) ? aimOf(d, goal)?.title : null;
  return (
    <p className="why">
      {d.subjects[r.tree].title}, about {r.minutes} minutes{r.minutes > minutes && ", which need not be in one go"}. {!r.needs.length && "It needs nothing before it. "}
      {firm.length > 0 && <>You seem to have what it needs: {listed(firm.map(link))} </>}
      {weak.length > 0 && (
        <>
          Whether you have {firm.length ? "this too" : "what it needs"} is less certain, so look there first if the beginning is hard: {listed(weak.map(link))}{" "}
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

/** What was last worked out. It stays while one works through a session, and an answer in it does not turn it over. */
interface View {
  s: Said;
  log: Logged[];
  now: number;
  belief: Belief;
  items: Item[];
}
/** How a session is shown is a matter of this browser alone. */
interface Form {
  minutes: number;
  one: boolean;
}
const FORM = "arche-next-form";
const MINUTES = [15, 30, 60];
const form = (): Form => {
  try {
    const f = JSON.parse(localStorage.getItem(FORM) ?? "null") as Partial<Form> | null;
    return { minutes: MINUTES.includes(f?.minutes ?? 0) ? f!.minutes! : 30, one: f?.one === true };
  } catch {
    return { minutes: 30, one: false };
  }
};

export function Next() {
  const [d, setData] = useState<NextData | null>(null);
  const [failed, fail] = useState(false);
  const fetchIt = useCallback(() => {
    fail(false);
    const end = begin("placement");
    data(said().goal, ...(said().also ?? [])).then(
      (next) => { end?.("ok"); setData(next); },
      (e) => { end?.(failure(e)); fail(true); },
    );
  }, []);
  useEffect(fetchIt, [fetchIt]);
  if (d) return <Known data={d} />;
  if (!failed) return <div className="drill--wait" aria-busy="true" />;
  return (
    <p>
      This page could not be fetched.{" "}
      <button type="button" className="drill__link" onClick={fetchIt}>
        Try again
      </button>
    </p>
  );
}

function Known({ data: d }: { data: NextData }) {
  const [talk, setTalk] = useState(() => !asked(said()));
  const [f, setForm] = useState<Form>(form);
  const work = useCallback(
    (minutes: number): View => {
      const told = said();
      const log = answers();
      const now = Date.now();
      const running = !!told.began && !told.ended;
      const belief = beliefOf(d, log, told, now, running ? QUICK : undefined);
      const s = settled(d, belief, log, told, now);
      return { s, log, now, belief, items: running ? [] : today(d, belief, log, s, now, minutes) };
    },
    [d],
  );
  const [v, setView] = useState<View>(() => work(f.minutes));
  const box = useRef<HTMLElement>(null);
  const top = () => requestAnimationFrame(() => box.current?.focus());
  // The answers given here since the session was laid out do not lay it out anew; those from elsewhere do.
  const own = useRef(v.log.length);
  const anew = useCallback(
    (minutes = form().minutes) => {
      const next = work(minutes);
      own.current = next.log.length;
      setView(next);
    },
    [work],
  );
  useEffect(() => {
    const seen = () => document.visibilityState === "visible" && (answers().length !== own.current || JSON.stringify(said()) !== JSON.stringify(v.s)) && anew();
    const off = onDone(seen);
    document.addEventListener("visibilitychange", seen);
    return () => {
      off();
      document.removeEventListener("visibilitychange", seen);
    };
  }, [anew, v.s]);
  const change = (g: (s: Said) => void) => {
    say(g);
    anew();
  };
  const set = (g: Form) => {
    setForm(g);
    try {
      localStorage.setItem(FORM, JSON.stringify(g));
    } catch {
      // It holds until the page is closed.
    }
    if (g.minutes !== f.minutes) anew(g.minutes);
  };
  /** Begins an assessment by its name. */
  const assess = (scope: string) => {
    change((x) => Object.assign(x, { scope, began: Date.now(), ended: null }));
    top();
  };

  const { s, log, belief, now } = v;
  const asking = !!s.began && !s.ended;
  const inIt = s.began ? log.filter((l) => l.by === "next" && l.at >= s.began! && l.at <= (s.ended ?? Infinity)) : [];
  // What was asked before there were several subjects was about groups.
  const scope = useMemo(() => (s.began ? scopeOf(d, s.scope ?? "tree:groups", s, log.filter((l) => l.at < s.began!)) : null), [d, s, log]);
  // The next question: a reading, and one of its questions that was not asked in this assessment.
  const turn = useMemo(() => {
    if (!asking || !scope) return null;
    const free = d.readings.map((_, i) => (scope.among[i] ? questionFor(d, i, log, s, s.began!) : null));
    const q = d.readings.map((r, i) => r.questions.find((x) => x.id === free[i]));
    const count = log.filter((l) => l.by === "next" && l.at >= s.began!).length;
    const of = ask(belief, free.map((x) => x !== null), q.map((x) => x?.guess ?? 0.2), count, { ...scope, hard: q.map((x) => x?.hard) });
    return of === null ? null : { of, id: free[of]!, count };
  }, [asking, scope, belief, d, log, s]);
  // Nothing more is worth asking.
  useEffect(() => {
    if (!asking || turn) return;
    say((x) => void (x.ended = Date.now()));
    anew();
  }, [asking, turn, anew]);

  if (talk)
    return (
      <div className="desk next">
        <Talk
          data={d}
          said={s}
          start={(told, questions) => {
            change((x) => Object.assign(x, told, { scope: x.also?.length ? "goals" : x.goal && x.goal !== EVERYTHING ? `goal:${x.goal}` : "all", began: questions ? Date.now() : null, ended: null }));
            setTalk(false);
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
              Question {(turn?.count ?? inIt.length) + 1}, of {scope!.most} at the most
            </span>
          </header>
          {turn && (
            <Asking
              key={turn.id}
              of={d.readings[turn.of]}
              id={turn.id}
              silent
              onDone={(r, given) => {
                answered(d, belief, turn.of, turn.id, r, given);
                anew();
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
  const weeks = progress(d, belief, log, s, now);
  const planned = v.items.find((i) => i.kind === "step");
  const steps = (["deepen", "expand"] as const).map((kind) => further(d, belief, log, s, now, kind)).filter((x) => x !== null && x.id !== (planned?.kind === "step" ? planned.step.id : null)) as Further[];
  const known = (r: { id: string }, has: boolean) => change((x) => void (x.says[r.id] = { has, at: Date.now() }));
  const Acts = ({ of, plan }: { of: { id: string }; plan?: NextReading }) => (
    <p className="next__acts">
      <button type="button" className="rows__let" onClick={() => known(of, true)}>
        I know this
      </button>
      <button type="button" className="rows__let" onClick={() => change((x) => void (x.later[of.id] = Date.now() + 7 * DAY))}>
        Not this week
      </button>
      {plan && <Calendar of={plan} />}
    </p>
  );
  const Offer = ({ of }: { of: number }) => (
    <>
      <Link href={d.readings[of].href} className="next__title">
        {name(d.readings[of])}
      </Link>
      <Why data={d} belief={belief} of={of} goal={s.goal} minutes={f.minutes} />
      <Acts of={d.readings[of]} plan={d.readings[of]} />
    </>
  );
  const Step = ({ of: x }: { of: Further }) => (
    <>
      <Link href={x.href} className="next__title">
        {name(x)}
      </Link>
      <p className="why">
        {x.idea && `The idea is “${x.idea}”. `}
        <span dangerouslySetInnerHTML={{ __html: x.why }} /> {x.from.length > 0 && "It starts from "}
        {listed(x.from.map((i) => <Link href={d.readings[i].href}>{name(d.readings[i])}</Link>))}
      </p>
      <Acts of={x} />
    </>
  );
  const ways = (x: Further) => (x.last ? "Go on" : x.kind === "deepen" ? "Go deeper" : `Look across, to ${x.in!.toLowerCase()}`);
  const heading = (x: Item) => (x.kind === "back" ? "Coming back" : x.kind === "assess" ? "Some questions" : x.kind === "read" ? "Go on" : x.kind === "write" ? "From memory" : x.kind === "work" ? "The larger picture" : ways(x.step));
  const show = (x: Item, done: () => void, open: boolean) => {
    if (x.kind === "read") return <Offer of={x.of} />;
    if (x.kind === "step") return <Step of={x.step} />;
    if (x.kind === "work") {
      const { work, chapter, why } = x.place;
      return (
        <>
          <Link href={hrefOf(x.place)} className="next__title" dangerouslySetInnerHTML={{ __html: work.title }} />
          <p className="why">
            <span dangerouslySetInnerHTML={{ __html: work.question }} /> {whyOf(x.place)}
          </p>
          <p className="next__acts">
            <button type="button" className="rows__let" onClick={() => change((y) => void (y.says[chapterOf(work, chapter)] = { has: true, at: Date.now() }))}>
              I have read this
            </button>
            {why !== "way" && (
              <button type="button" className="rows__let" onClick={() => change((y) => void (y.later[work.id] = Date.now() + 28 * DAY))}>
                Not this month
              </button>
            )}
          </p>
        </>
      );
    }
    if (x.kind === "assess") {
      const { trees, most } = scopeOf(d, x.scope, s, log);
      const title = d.subjects.find((t) => x.scope.endsWith(`:${t.id}`))?.title ?? d.subjects[trees[0]].title;
      return (
        <>
          <p className="why">
            {x.why === "text" ? "You have been through this question from beginning to end. What do you have of its readings by now? Those need not come again." : x.why === "reached" ? "You have done what the last weeks were for. What of it has stayed? The answers shape what comes now." : x.scope.startsWith("tree:") ? `You said that you have been at ${title.toLowerCase()} before. What do you have already?` : x.why === "begin" ? `Before you begin with ${title.toLowerCase()}: do you have what its first readings need, and are they new to you?` : `You have read on in ${title.toLowerCase()}, and time has passed. What is still there?`} At most {most} questions.
          </p>
          <p className="next__acts">
            <button type="button" className="btn" onClick={() => assess(x.scope)}>
              Ask me
            </button>
          </p>
        </>
      );
    }
    const r = d.readings[x.of];
    return (
      <Opens label={x.kind === "back" ? "Ask me" : "Write it down"} title={<Link href={r.href}>{name(r)}</Link>} open={open}>
        {x.kind === "back" ? <Back data={d} belief={belief} of={x.of} lacks={s.lacks} onDone={() => ((own.current = answers().length), done())} /> : <FromMemory of={r} onDone={() => ((own.current = answers().length), done())} />}
      </Opens>
    );
  };

  return (
    <div className="desk next">
      {inIt.length > 0 && scope && now - s.ended! < DAY && <Found data={d} belief={belief} among={scope.among} log={inIt} shown={log.some((l) => l.result === "right") || Object.values(s.says).some((x) => x.has)} />}
      <section ref={box} tabIndex={-1} aria-label="What to do now">
        <div className="next__form">
          <h2 className="t-h2">Now</h2>
          <Pick name="How long do you have?" of={MINUTES.map((m) => [m, `${m} minutes`])} value={f.minutes} set={(minutes) => set({ ...f, minutes })} />
          <Pick
            name="How is it shown?"
            of={[
              [false, "As a list"],
              [true, "One at a time"],
            ]}
            value={f.one}
            set={(one) => set({ ...f, one })}
          />
        </div>
        {v.items.length ? (
          <Session key={v.now} items={v.items} one={f.one} heading={heading} show={show} anew={() => anew()} />
        ) : (
          <p>
            Nothing is left to propose among the readings. <Link href="/plan">The plan</Link> shows what is to come.
          </p>
        )}
        {chosen.length > 1 && (
          <details className="next__all">
            <summary>Or go on with {chosen.length === 2 ? "another reading" : `one of ${chosen.length - 1} others`}</summary>
            <ul className="rows next__offers">
              {chosen.slice(1).map((of) => (
                <li key={of}>
                  <Offer of={of} />
                </li>
              ))}
            </ul>
          </details>
        )}
      </section>
      {weeks && (
        <Weeks
          data={d}
          progress={weeks}
          said={s}
          check={nextCheck(d, log, s)}
          known={(id) => known({ id }, true)}
          // Not for four weeks: then something else has its turn.
          swap={(ids) => change((x) => (ids.forEach((id) => (x.later[id] = Date.now() + 28 * DAY)), (x.stretch = null)))}
          next={() => change((x) => void (x.stretch = compose(d, belief, log, { ...s, stretch: null }, Date.now())))}
          whole={() => change((x) => void (x.fresh = {}))}
        />
      )}

      {steps.map((x) => (
        <section key={x.kind} className="next__step" data-kind={x.kind}>
          <h2 className="t-h2">{ways(x)}</h2>
          <ul className="rows next__offers">
            <li>
              <Step of={x} />
            </li>
          </ul>
        </section>
      ))}

      <Assessments data={d} belief={belief} log={log} now={now} assess={assess} again={() => (setTalk(true), top())} />

      <section>
        <h2 className="t-h2">Where you are</h2>
        <Where data={d} belief={belief} chosen={chosen} known={known} />
        {inIt.length > 0 && (
          <details className="next__all">
            <summary>
              Your answers to the {inIt.length === 1 ? "one question" : `${inIt.length} questions`}, with explanations
            </summary>
            <Shown data={d} log={inIt} />
          </details>
        )}
      </section>
      <p className="quiet next__foot">
        This is a guess from few answers, made in your browser. Answers to the exercises in the readings change it too. Nothing is closed to you, and nothing is counted.
      </p>
    </div>
  );
}

function Pick<T extends number | boolean>({ name, of, value, set }: { name: string; of: [T, string][]; value: T; set: (v: T) => void }) {
  return (
    <div className="next__pick" role="group" aria-label={name}>
      {of.map(([x, t]) => (
        <button key={t} type="button" aria-pressed={x === value} onClick={() => set(x)}>
          {t}
        </button>
      ))}
    </div>
  );
}

/** Something that is asked only when one wants it: its name and a button, and then the question. */
function Opens({ title, label, open: first, children }: { title: ReactNode; label: string; open: boolean; children: ReactNode }) {
  const [open, set] = useState(first);
  return (
    <>
      <p className="next__what">
        {title}{" "}
        {!open && (
          <button type="button" className="rows__let" onClick={() => set(true)}>
            {label}
          </button>
        )}
      </p>
      {open && children}
    </>
  );
}

/** What to do now, all of it below one another or one thing after the other. */
function Session({ items, one, heading, show, anew }: { items: Item[]; one: boolean; heading: (x: Item) => string; show: (x: Item, done: () => void, open: boolean) => ReactNode; anew: () => void }) {
  const [done, setDone] = useState<number[]>([]);
  const [at, go] = useState(0);
  const finish = (k: number) => setDone((l) => (l.includes(k) ? l : [...l, k]));
  if (one) {
    const x = items[at];
    if (!x)
      return (
        <p className="next__acts">
          That was all for now.{" "}
          <button type="button" className="btn" onClick={anew}>
            What else?
          </button>
        </p>
      );
    return (
      <div className="next__offers next__one" data-kind={x.kind} data-first={x.kind === "read" || undefined}>
        <p className="quiet">
          {at + 1} of {items.length}. {heading(x)}
          {x.kind === "read" || x.kind === "step" || x.kind === "work" ? "" : `, about ${TAKES[x.kind]} minutes`}
        </p>
        <Fragment key={at}>{show(x, () => finish(at), true)}</Fragment>
        <p className="next__acts">
          <button type="button" className={done.includes(at) ? "btn btn--primary" : "drill__link"} onClick={() => go(at + 1)}>
            {done.includes(at) ? "Go on" : "Pass over this"}
          </button>
        </p>
      </div>
    );
  }
  // What is alike stands under one heading.
  const groups: { title: string; at: number[] }[] = [];
  items.forEach((x, k) => (groups.at(-1)?.title === heading(x) ? groups.at(-1)!.at.push(k) : groups.push({ title: heading(x), at: [k] })));
  return (
    <ol className="next__plan">
      {groups.map((g) => (
        <li key={g.at[0]} data-kind={items[g.at[0]].kind}>
          <h3>{g.title}</h3>
          <ul className="rows next__offers">
            {g.at.map((k) => (
              <li key={k} data-first={items[k].kind === "read" || undefined} data-done={done.includes(k) || undefined}>
                {show(items[k], () => finish(k), false)}
              </li>
            ))}
          </ul>
        </li>
      ))}
    </ol>
  );
}

/** What an assessment found, in words: how far the reader seems to have come, and where it ends. */
function Found({ data: d, belief: b, among, log, shown }: { data: NextData; belief: Belief; among: boolean[]; log: Logged[]; shown: boolean }) {
  const own = d.readings.flatMap((_, i) => (among[i] ? [i] : []));
  // The belief is drawn by chance and varies by some hundredths. Without a single right answer, and without a word of the
  // reader's own, it is a guess from the others, and nothing is said to be there.
  const has = (i: number) => shown && b.held[i] >= 0.75;
  // The last ones that they seem to have, nearest to what was asked.
  const last = own.filter((i) => has(i) && !own.some((k) => has(k) && d.readings[k].needs.includes(i))).sort((x, y) => b.held[y] - b.held[x]);
  const edge = own.filter((i) => b.edge[i] > 0.25).sort((x, y) => b.edge[y] - b.edge[x]);
  const link = (i: number) => <Link href={d.readings[i].href}>{name(d.readings[i])}</Link>;
  return (
    <section className="next__found">
      <h2 className="t-h2">What the {log.length === 1 ? "question" : "questions"} showed</h2>
      <p>
        {last.length ? <>The furthest that you seem to have come: {listed(last.slice(0, 3).map(link))} </> : "Nothing seems to be there for certain yet, so it is best to begin at the beginning. "}
        {edge.length > 0 && <>The next things within your reach, and probably new to you: {listed(edge.slice(0, 3).map(link))}</>}
      </p>
    </section>
  );
}

const ago = (days: number) => (days < 1 ? "today" : days < 2 ? "yesterday" : days < 14 ? `${Math.floor(days)} days ago` : `${Math.floor(days / 7)} weeks ago`);
/** An assessment of each subject, whenever one wants it. The one with the most doubt is named. */
function Assessments({ data: d, belief: b, log, now, assess, again }: { data: NextData; belief: Belief; log: Logged[]; now: number; assess: (scope: string) => void; again: () => void }) {
  const own = byReading(d, log);
  const doubt = mostDoubt(d, b, log);
  return (
    <section className="next__assess">
      <h2 className="t-h2">Find out what you have</h2>
      <p className="quiet">You may ask for questions about a subject whenever you want: before you begin with it, or after some time. They are chosen for you, and end when more of them would tell little.</p>
      <ul className="rows">
        {d.subjects.map(({ id, title }, k) => {
          const last = Math.max(0, ...d.readings.flatMap((r, i) => (r.tree === k ? own[i].filter((l) => l.by === "next").map((l) => l.at) : [])));
          return (
            <li key={id}>
              {title} <span className="tag">{doubt === k ? "some of it has become doubtful" : last ? `last asked ${ago((now - last) / DAY)}` : "not asked yet"}</span>{" "}
              <button type="button" className="rows__let" aria-label={`Ask me about ${title}`} onClick={() => assess(`${doubt === k ? "check" : "tree"}:${id}`)}>
                Ask me
              </button>
            </li>
          );
        })}
      </ul>
      <p className="next__acts">
        <button type="button" className="rows__let" onClick={again}>
          Change what you said about yourself
        </button>
      </p>
    </section>
  );
}

/** The readings of one subject, as a plant and as a list. */
function Where({ data: d, belief: b, chosen, known }: { data: NextData; belief: Belief; chosen: number[]; known: (r: NextReading, has: boolean) => void }) {
  const [tree, set] = useState(chosen.length ? d.readings[chosen[0]].tree : 0);
  const own = d.readings.flatMap((r, i) => (r.tree === tree ? [i] : []));
  return (
    <>
      <p className="next__goal">
        <select aria-label="Subject" value={tree} onChange={(e) => set(Number(e.target.value))}>
          {d.subjects.map((t, k) => (
            <option key={t.id} value={k}>
              {t.title}
            </option>
          ))}
        </select>
      </p>
      <Grown data={d} belief={b} chosen={chosen} tree={tree} />
      <details className="next__all">
        <summary>All {own.length} readings of this subject, and what you seem to have. Correct it where it is wrong.</summary>
        {d.inquiries
          .filter((q) => own.some((i) => d.readings[i].inquiry === q.id))
          .map((q) => (
            <div key={q.id}>
              <h3>{q.title}</h3>
              <ul className="rows">
                {own.map((i) => {
                  const r = d.readings[i];
                  const is = state(b.held[i]);
                  return r.inquiry !== q.id ? null : (
                    <li key={r.id} data-state={is}>
                      <Link href={r.href}>{name(r)}</Link>
                      <span className="tag">{STATE[is]}</span>{" "}
                      {is !== "have" && (
                        <button type="button" className="rows__let" onClick={() => known(r, true)}>
                          I know this
                        </button>
                      )}
                      {is !== "open" && (
                        <button type="button" className="rows__let" onClick={() => known(r, false)}>
                          I do not
                        </button>
                      )}
                    </li>
                  );
                })}
              </ul>
            </div>
          ))}
      </details>
    </>
  );
}

/** The questions of the assessment again, as they were answered. */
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
export function NextLine() {
  const [first, set] = useState<{ r: NextReading | null; back: number } | null>(null);
  useEffect(() => {
    let gone = false;
    const look = async () => {
      const s = said();
      if (!asked(s)) return set({ r: null, back: 0 });
      const d = await data(s.goal, ...(s.also ?? [])).catch(() => null);
      if (!d || gone) return;
      const log = answers();
      const b = beliefOf(d, log, s, Date.now(), QUICK);
      const [i] = choose(d, b, log, s, Date.now());
      set({ r: i === undefined ? null : d.readings[i], back: due(d, b, log, Date.now(), i).length });
    };
    void look();
    const off = onDone(() => void look());
    return () => {
      gone = true;
      off();
    };
  }, []);
  return (
    <section className="next__line">
      <h2 className="t-h2">
        <Link href="/next">What next?</Link>
      </h2>
      {first && (
        <p>
          {first.r ? <Link href={first.r.href}>{name(first.r)}</Link> : "A few questions find what you have already, and what is worth studying now."}
          {first.back > 0 && (
            <>
              {" "}
              Before that, <Link href="/next">{first.back === 1 ? "one thing" : first.back > 8 ? "some things" : `${first.back} things`} to come back to</Link>.
            </>
          )}
        </p>
      )}
    </section>
  );
}
