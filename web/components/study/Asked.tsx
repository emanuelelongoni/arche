"use client";

import Link from "next/link";
import { useEffect, useMemo, useState } from "react";
import type { Belief } from "../../lib/study/known";
import { rightly } from "../../lib/study/known";
import { keep, type Logged } from "../../lib/study/drilled";
import { shows } from "../../lib/study/signs";
import { again, answers, type Asks, type NextData, type NextReading } from "../../lib/study/next";
import { Drill } from "../Drill";
import { Html } from "../Html";
import { Answer } from "./Answer";

const fetched = new Map<string, Promise<Asks>>();
/** What may be asked about a reading, fetched once. A failure is forgotten, so that one may try again. */
const asks = (r: NextReading) => {
  const f =
    fetched.get(r.slug) ??
    fetch(`/next/questions/${r.slug}`).then((x) => {
      if (!x.ok) throw new Error(`${x.status}`);
      return x.json() as Promise<Asks>;
    });
  fetched.set(r.slug, f);
  f.catch(() => fetched.delete(r.slug));
  return f;
};
function useAsks(of: NextReading) {
  const [got, set] = useState<Asks | null>(null);
  const [failed, fail] = useState(false);
  const [turn, retry] = useState(0);
  useEffect(() => {
    let gone = false;
    fail(false);
    asks(of).then(
      (a) => !gone && set(a),
      () => !gone && fail(true),
    );
    return () => void (gone = true);
  }, [of, turn]);
  const wait = failed ? (
    <p className="drill__tip">
      This question could not be fetched.{" "}
      <button type="button" className="drill__link" onClick={() => retry((n) => n + 1)}>
        Try again
      </button>
    </p>
  ) : (
    <div className="drill drill--wait" aria-busy="true" />
  );
  return { got, wait };
}

/** Keeps an answer, with how probable a right one seemed before. */
export function answered(d: NextData, b: Belief, of: number, id: string, result: Logged["result"], given: unknown, hard?: 1 | 2 | 3) {
  const q = d.readings[of].questions.find((x) => x.id === id);
  const p = rightly(b.held[of], q?.guess ?? 0.25, q?.hard ?? hard);
  keep((k) => k.log.push({ drill: id, result, given, at: Date.now(), by: "next", p: Math.round(p * 100) / 100 }));
}

/** One question of an assessment, fetched when it is reached. */
export function Asking({ of, id, silent, was, onDone }: { of: NextReading; id: string; silent?: boolean; was?: Logged; onDone?: (r: Logged["result"], given: unknown) => void }) {
  const { got, wait } = useAsks(of);
  const drill = got?.drills.find((d) => d.id === id);
  return drill ? <Drill drill={drill} silent={silent} was={was} onDone={(r, given) => onDone?.(r, given)} /> : wait;
}

/**
 * Coming back to a reading: a question from all that are written for it, and not the text again. After a wrong answer
 * and its explanation the same thing is asked once more in other words, if there is another question for it.
 */
export function Back({ data: d, belief: b, of, lacks, onDone }: { data: NextData; belief: Belief; of: number; lacks: string[]; onDone: () => void }) {
  const r = d.readings[of];
  const { got, wait } = useAsks(r);
  const [turn, setTurn] = useState(0);
  // The answer fits a mistake, and the drill itself offers a question about it. A second offer would only confuse.
  const [led, setLed] = useState(false);
  const [result, setResult] = useState<Logged["result"] | null>(null);
  // Chosen once for each turn: the answer itself must not change the question.
  const q = useMemo(() => got && again(got.pool, answers(), lacks, Date.now()), [got, turn]); // eslint-disable-line react-hooks/exhaustive-deps
  const drill = got?.drills.find((x) => x.id === q?.id);
  const other = result && result !== "right" && turn === 0 && got ? again(got.pool, answers(), lacks, Date.now()) : null;
  if (got && !drill) return <p className="quiet">There is no question about this that you can be asked. {<Link href={r.href}>Its page</Link>} is open to you.</p>;
  if (!drill || !q) return wait;
  return (
    <div className="pile" data-last="" data-study="">
      <Drill
        key={`${turn}${drill.id}`}
        drill={drill}
        onDone={(x, given) => {
          answered(d, b, of, drill.id, x, given, q.hard);
          setResult(x);
          setLed(x === "wrong" && shows(drill.signs, given) !== null);
          if (x === "right" || turn > 0) onDone();
        }}
      />
      {led && turn === 0 && (
        <p className="pile__next">
          <button type="button" className="drill__link" onClick={onDone}>
            Go on
          </button>
        </p>
      )}
      {!led && other && other.id !== drill.id && (
        <p className="pile__next">
          <button
            type="button"
            className="btn btn--primary"
            onClick={() => {
              setTurn(1);
              setResult(null);
            }}
          >
            Ask me again, in another way
          </button>
          <button type="button" className="drill__link" onClick={onDone}>
            Leave it for now
          </button>
        </p>
      )}
      {!led && result && result !== "right" && (
        <p className="quiet">
          If the explanation is not enough, it is built up in{" "}
          <Link href={r.href}>
            <span dangerouslySetInnerHTML={{ __html: r.title }} />
          </Link>
        </p>
      )}
    </div>
  );
}

const JUDGED: [Logged["result"], string][] = [
  ["right", "I had it"],
  ["helped", "Something was missing"],
  ["wrong", "I did not have it"],
];
/** A statement of a reading, written down without its page and then compared. The reader judges it, or asks for a review. */
export function FromMemory({ of: r, onDone }: { of: NextReading; onDone: () => void }) {
  const { got, wait } = useAsks(r);
  const [open, setOpen] = useState(false);
  const [judged, judge] = useState<Logged["result"] | null>(null);
  const it = useMemo(() => {
    const times = (atom: string) => answers().filter((l) => l.drill === `${atom}/from-memory`).length;
    const x = got?.recall.reduce((a, y) => (times(y.atom) < times(a.atom) ? y : a), got.recall[0]);
    // Each time has a paper of its own, or the last answer would stand there.
    return x && { ...x, paper: `${x.atom}/from-memory${times(x.atom) ? `~${times(x.atom) + 1}` : ""}` };
  }, [got]);
  if (got && !it) return <p className="quiet">This reading has no statement to be written down.</p>;
  if (!it) return wait;
  return (
    <div className="next__write">
      <Html html={it.question} />
      <Answer id={it.paper} title={`${it.plain}, from memory`} name="answer" />
      {!open ? (
        <p className="next__acts">
          <button type="button" className="btn" onClick={() => setOpen(true)}>
            Compare it with the page
          </button>
        </p>
      ) : (
        <>
          <Html className="next__compare" html={it.statement} />
          <details className="next__all">
            <summary>A proof</summary>
            <Html className="next__compare" html={it.proof} />
          </details>
          <p className="next__acts" role="group" aria-label="How it went">
            {JUDGED.map(([x, t]) => (
              <button
                key={x}
                type="button"
                className="btn"
                aria-pressed={judged === x}
                disabled={judged !== null}
                onClick={() => {
                  judge(x);
                  keep((k) => k.log.push({ drill: `${it.atom}/from-memory`, result: x, given: null, at: Date.now() }));
                  onDone();
                }}
              >
                {t}
              </button>
            ))}
          </p>
        </>
      )}
    </div>
  );
}
