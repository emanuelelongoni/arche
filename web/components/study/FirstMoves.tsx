"use client";

import Link from "next/link";
import { useState } from "react";
import type { Move } from "../../lib/problems";
import { usePaper } from "../../lib/study/store";
import { Html } from "../Html";
import { Answer } from "./Answer";
import "./practice.css";

function One({ move: m, n, of, next }: { move: Move; n: number; of: number; next?: () => void }) {
  const title = `First move ${n}`;
  const [paper] = usePaper(`answer:${m.id}`, title);
  const [shown, show] = useState(false);
  const some = !!paper?.answer?.source.trim() || !!paper?.answer?.hand?.strokes.length;
  return (
    <section className="question" data-study="">
      <p className="question__n">
        {n} of {of}
      </p>
      <Html html={m.ask} />
      <Answer id={m.id} title={title} size="line" name="first move" review={false} unfolded />
      {!shown ? (
        <p className="practice__acts">
          <button type="button" className="btn" disabled={!some} onClick={() => show(true)}>
            Compare
          </button>
          {!some && (
            <button type="button" className="drill__link" onClick={() => show(true)}>
              I do not know how to begin
            </button>
          )}
        </p>
      ) : (
        <>
          <div className="practice__said" aria-live="polite">
            <Html html={m.move} />
            <p className="practice__from">
              {m.from.length ? "The tool comes from " : "No reading was needed. You had this tool before you began."}
              {m.from.map((p) => (
                <Link key={p.href} href={p.href} prefetch={false} dangerouslySetInnerHTML={{ __html: p.title }} />
              ))}
            </p>
          </div>
          <p className="practice__acts">
            {next ? (
              <button type="button" className="btn btn--primary" onClick={next}>
                The next question
              </button>
            ) : (
              "That was the last one. Where did you have to guess?"
            )}
          </p>
        </>
      )}
    </section>
  );
}

/** Questions from a whole path, one at a time and mixed. The reader says only what they would try first. */
export function FirstMoves({ moves }: { moves: Move[] }) {
  const [at, go] = useState(0);
  return <One key={at} move={moves[at]} n={at + 1} of={moves.length} next={at + 1 < moves.length ? () => go(at + 1) : undefined} />;
}
