"use client";

import { lazy, Suspense, useEffect, useRef, useState } from "react";
import { answers, numberOf, shown, writtenOf, type DrillView } from "../lib/drill";
import type { Result } from "../lib/study/drilled";
import { shows } from "../lib/study/signs";
import { Html } from "./Html";
import { MAKERS, type Tried } from "./study/Make";

// Fetched only when a wrong answer calls for it.
const Mistake = lazy(() => import("./Mistake").then((x) => ({ default: x.Mistake })));

const VERDICT: Record<Result, string> = { right: "Right.", wrong: "Not yet.", helped: "The answer." };
const YESNO = ["Yes", "No", "Not sure"];

/** Yes, no, or not sure. One press answers; then the right one is ringed. */
export function Bubble({ answer, onAnswer, silent, was }: { answer: number; onAnswer: (given: number) => void; silent?: boolean; was?: number }) {
  const [given, set] = useState<number | null>(was ?? null);
  const over = given !== null && !silent;
  return (
    <div className="bubble" role="group" aria-label="Your answer">
      {YESNO.map((t, i) => (
        <button
          key={t}
          type="button"
          aria-pressed={given === i}
          disabled={over}
          data-mark={!over ? undefined : i === answer ? "right" : i === given && i < 2 ? "wrong" : undefined}
          aria-label={over && i === answer ? `${t}, the right answer` : undefined}
          onClick={() => {
            set(i);
            onAnswer(i);
          }}
        >
          {t}
        </button>
      ))}
    </div>
  );
}

interface Props {
  drill: DrillView;
  onDone: (r: Result, given: unknown) => void;
  /** In a placement: the answer is taken and nothing is said about it. */
  silent?: boolean;
  /** Asked about a mistake: a wrong answer leads to no further question from here. */
  alone?: boolean;
  /** Shown again as it was answered. */
  was?: { result: Result; given?: unknown };
}
/** One drill. `onDone` is told once how it went, and what was answered. */
export function Drill({ drill: d, onDone, silent, alone, was }: Props) {
  const before = Array.isArray(was?.given) ? (was.given as (number | string)[]) : typeof was?.given === "number" ? [was.given] : [];
  const marked = before.map(Number);
  const [picked, pick] = useState<number[]>(d.form === "numbers" ? [] : marked);
  // Numbers are kept as they were typed, since 1.009 and 1009/1000 may be judged differently. Older answers were kept as numbers.
  const [typed, type] = useState<string[]>(() => d.rows?.map((_, i) => (typeof before[i] === "number" ? shown(before[i]) : (before[i] ?? ""))) ?? []);
  const [tried, setTried] = useState<{ t: Tried | null; given: unknown }>({ t: null, given: null });
  const [result, setResult] = useState<Result | null>(was?.result ?? null);
  const [remark, setRemark] = useState("");
  const [mistake, setMistake] = useState<string | null>(null);
  const after = useRef<HTMLDivElement>(null);
  const over = result !== null;
  const keys = d.written ?? writtenOf(d.answer);
  // What was right when it was answered stays right, also if it was judged by an older rule.
  const good = (i: number) => (result === "right" && typed[i] !== "") || answers(typed[i], keys[i]);
  // Of an older answer sometimes nothing is left, or only rounded numbers. Then no row is marked, and the key is shown.
  const lost = d.form === "numbers" && ((result === "wrong" && typeof before[0] === "number" && typed.every((_, i) => good(i))) || (result === "right" && typed.includes("")));

  const finish = (r: Result, given: unknown, more = "") => {
    if (over) return;
    if (!silent) {
      setResult(r);
      setRemark(more);
      if (r === "wrong" && !alone) setMistake(shows(d.signs, given));
    }
    onDone(r, given);
  };
  const ready = d.form === "numbers" ? typed.every((t) => !Number.isNaN(numberOf(t))) : d.form === "make" ? !!tried.t : picked.length > 0;
  const check = async () => {
    if (!ready || over) return;
    if (d.form === "numbers") return finish(typed.every((_, i) => good(i)) ? "right" : "wrong", typed.map((t) => t.trim()));
    if (d.form === "make") {
      const { t, given } = tried;
      return finish(t!.ok ? "right" : "wrong", given, (await import("../lib/say")).line(t!.say));
    }
    if (d.form === "fault") {
      const [at] = picked;
      const [key] = d.answer;
      return finish(at === key ? "right" : "wrong", at, at < key ? "That line is sound." : at > key ? "That line follows from the ones before it. The fault is earlier." : "");
    }
    const right = picked.length === d.answer.length && picked.every((i) => d.answer.includes(i));
    finish(right ? "right" : "wrong", picked, d.many ? "" : (d.notes?.[picked[0]] ?? ""));
  };
  const press = (i: number) => pick((p) => (!d.many ? [i] : p.includes(i) ? p.filter((x) => x !== i) : [...p, i]));
  const mark = (i: number) => (!over ? undefined : d.answer.includes(i) ? "right" : picked.includes(i) ? "wrong" : undefined);

  // On a small screen the answer may open below the edge.
  useEffect(() => {
    if (result && !was) after.current?.scrollIntoView({ block: "nearest" });
  }, [result, was]);

  // The key has a number that is not whole, so the reader is told how to write one.
  const broken = d.form === "numbers" && d.answer.some((x) => !Number.isInteger(x));
  const Options = d.form === "fault" ? "ol" : "div";
  const Option = d.form === "fault" ? "li" : "div";
  return (
    <div className="drill">
      <Html className="drill__ask" html={d.question} />
      {d.many && !/Select all|Mark every/.test(d.question) && <p className="drill__tip">Mark all that apply.</p>}
      {d.form === "yesno" && <Bubble answer={d.answer[0]} silent={silent} was={marked[0]} onAnswer={(i) => finish(i === 2 ? "helped" : i === d.answer[0] ? "right" : "wrong", i, i === 2 ? `${YESNO[d.answer[0]]}.` : "")} />}
      {d.options && (
        <Options className="drill__opts" data-brief={d.brief || undefined} data-many={(d.brief && d.many && d.options.length > 5) || undefined}>
          {d.options.map((o, i) => (
            <Option key={i}>
              <button type="button" aria-pressed={picked.includes(i)} disabled={over} data-mark={mark(i)} onClick={() => press(i)} dangerouslySetInnerHTML={{ __html: o }} />
            </Option>
          ))}
        </Options>
      )}
      {broken && <p className="drill__tip">Write 0.75 or 3/4, and 1000 without a comma.{d.answer.every((k) => !k || Math.abs(k) >= 0.0005) && " Three digits after the point are enough."}</p>}
      {d.rows?.map((r, i) => (
        <label key={i} className="drill__row">
          <span>
            {r.head && <b dangerouslySetInnerHTML={{ __html: r.head }} />}
            <span dangerouslySetInnerHTML={{ __html: r.label }} />
          </span>
          <input
            // A telephone's number pad has no minus.
            inputMode={d.answer[i] < 0 || broken || d.case ? "text" : "numeric"}
            autoComplete="off"
            value={typed[i]}
            disabled={over}
            data-mark={!over || lost ? undefined : good(i) ? "right" : "wrong"}
            onChange={(e) => type((t) => t.map((x, j) => (j === i ? e.target.value : x)))}
            onKeyDown={(e) => e.key === "Enter" && void check()}
          />
          {over && (lost || !good(i)) && <output>{shown(d.answer[i])}</output>}
        </label>
      ))}
      {d.form === "make" && (MAKERS[d.make ?? ""]?.({ set: (t, given) => setTried({ t, given }), over }) ?? <p>Nothing here can test an answer to this.</p>)}
      {!over && d.form !== "yesno" && (
        <p className="drill__acts">
          <button type="button" className="btn btn--primary" disabled={!ready} onClick={() => void check()}>
            {silent ? "Answer" : "Check"}
          </button>
          <button type="button" className="drill__link" onClick={() => finish("helped", null)}>
            {silent ? "Not sure" : "Show me"}
          </button>
        </p>
      )}
      <div aria-live="polite" ref={after}>
        {result && (
          <div className="drill__after">
            <p>
              <span className={result === "right" ? "chip-ok" : result === "wrong" ? "chip-miss" : "drill__shown"}>{VERDICT[result]}</span> <span dangerouslySetInnerHTML={{ __html: remark }} />
            </p>
            <Html html={d.explanation} />
            {mistake && (
              <Suspense>
                <Mistake id={mistake} from={d.id} />
              </Suspense>
            )}
          </div>
        )}
      </div>
    </div>
  );
}
