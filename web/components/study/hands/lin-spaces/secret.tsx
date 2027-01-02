"use client";

import { useState } from "react";
import { and } from "../lin-shared/parts";
import { has, shared } from "./game-rules";
import { answer, known, left, settled } from "./secret-sets";
import "./game.css";
import "./secret.css";

const N = 4;
const NAMES = "abcd";
const COLUMNS = Array.from({ length: N }, (_, i) => i);
const ALL = Array.from({ length: 1 << N }, (_, m) => m);
const word = (odd: number) => (odd ? "odd" : "even");

/** The page has marked some of four circles, or none. The reader asks for even or odd, and sees which sets still fit the answers. */
export default function Secret() {
  const [secret, setSecret] = useState(0b0110);
  const [asked, setAsked] = useState<number[]>([]);
  const [draft, setDraft] = useState(0);
  const [note, setNote] = useState<"empty" | "known" | null>(null);
  const fits = left(N, asked, secret);
  const sides = [1, 0].map((side) => ({ side, sets: ALL.filter((m) => (m & 1) === side), fit: fits.filter((m) => (m & 1) === side).length }));
  const sure = settled(asked);
  const way = known(asked, draft) ?? 0;
  const from = and(NAMES.split("").filter((_, k) => has(way, k)).map((c) => <i key={c}>{c}</i>));
  const ask = () => {
    const said = draft === 0 ? "empty" : known(asked, draft) !== undefined ? "known" : null;
    setNote(said);
    if (said) return;
    setAsked([...asked, draft]);
    setDraft(0);
  };
  const begin = (next: number, questions: number[]) => {
    setSecret(next);
    setAsked(questions);
    setDraft(0);
    setNote(null);
  };
  return (
    <div className="duo">
      <div className="switchboard" style={{ "--n": N, "--rows": N + 2 } as React.CSSProperties}>
        <div className="switchboard__row switchboard__row--lamps" role="img" aria-label="Four circles. Any of them may be marked, perhaps none, and you do not see which.">
          <span />
          {COLUMNS.map((i) => (
            <span key={i} className="switchboard__lamp" data-goal={i === 0 || undefined}>
              {i + 1}
            </span>
          ))}
          <span />
        </div>
        {asked.map((v, k) => (
          <div className="switchboard__row" key={k}>
            <i className="switchboard__name">{NAMES[k]}</i>
            {COLUMNS.map((i) => (
              <span key={i} className="switchboard__tie" data-on={has(v, i) || undefined} />
            ))}
            <span className="switchboard__by">{word(answer(secret, v))}</span>
          </div>
        ))}
        {asked.length < N && (
          <div className="switchboard__row switchboard__row--new">
            <span className="switchboard__by">new</span>
            {COLUMNS.map((i) => (
              <button
                key={i}
                type="button"
                className="switchboard__choose"
                aria-pressed={has(draft, i)}
                aria-label={`Ask about circle ${i + 1}`}
                onClick={() => {
                  setNote(null);
                  setDraft(draft ^ (1 << i));
                }}
              />
            ))}
            <button type="button" className="switchboard__build" onClick={ask}>
              Ask
            </button>
          </div>
        )}
      </div>
      <div>
        <div className="secret">
          {sides.map(({ side, sets, fit }) => (
            <div key={side} role="img" aria-label={`Sets ${side ? "with" : "without"} circle 1 that fit the answers: ${fit}`}>
              <span className="lab">
                {side ? "with" : "without"} circle 1: {fit}
              </span>
              <div className="secret__sets">
                {sets.map((m) => (
                  <span key={m} className="secret__set" data-out={!fits.includes(m) || undefined}>
                    {COLUMNS.map((i) => (
                      <i key={i} data-on={has(m, i) || undefined} />
                    ))}
                  </span>
                ))}
              </div>
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
          {note ? (
            <>
              <p className="big">{note === "empty" ? "Ask about at least one circle." : `You know this already: ${word(answer(secret, draft))}.`}</p>
              <p>{note === "empty" ? "Touch the rings in the last row." : <>{shared(way, way) === 1 ? "It is the question" : "Add the answers to"} {from}.</>}</p>
            </>
          ) : sure ? (
            <>
              <p className="big">Now you know: circle 1 is {secret & 1 ? "" : "not "}marked.</p>
              <p>{settled(asked.slice(0, -1)) ? "The answers before your last question told you this already." : "Before your last question this was open: of the sets that were still possible, as many contained circle 1 as did not."}</p>
            </>
          ) : (
            <>
              <p className="big">{fits.length} sets fit {asked.length ? "the answers" : "so far"}.</p>
              <p>{asked.length ? `${sides[0].fit} of them ${sides[0].fit === 1 ? "contains" : "contain"} circle 1, and ${sides[1].fit} ${sides[1].fit === 1 ? "does" : "do"} not.` : "Touch the rings in the last row to choose some circles. Then ask whether the number of marked ones among them is even or odd."}</p>
            </>
          )}
          <p className="hands__acts">
            {asked.length > 0 && (
              <button type="button" className="drill__link" onClick={() => begin(secret, asked.slice(0, -1))}>
                Take the last question back
              </button>
            )}
            <button type="button" className="drill__link" onClick={() => begin(Math.floor(Math.random() * 16), [])}>
              Another secret
            </button>
          </p>
        </div>
      </div>
    </div>
  );
}
