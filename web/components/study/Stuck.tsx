"use client";

import { useState, type ReactNode } from "react";
import { usePaper } from "../../lib/study/store";
import { Html } from "../Html";
import { Answer } from "./Answer";
import "./practice.css";

const NAMES = ["A question back", "A smaller question", "The idea"];
const ENOUGH = 12;
/** Help with a hard problem, one step at a time. The first opens when the reader has said what they tried, or wants it anyway. */
export function Stuck({ id, title, helps, lab }: { id: string; title: string; helps: string[]; lab?: ReactNode }) {
  const name = `${id}/tried`;
  const [paper] = usePaper(`answer:${name}`, `${title}: what you tried`);
  const [open, setOpen] = useState(0);
  const [anyway, setAnyway] = useState(false);
  const tried = (paper?.answer?.source.trim().length ?? 0) >= ENOUGH || !!paper?.answer?.hand?.strokes.length;
  const may = tried || anyway || open > 0;
  return (
    <section className="stuck" data-study="">
      <h2>If you are stuck</h2>
      <p>Being stuck is the normal state here. Sleep on it first. Then say in a sentence what you have tried, and the first help opens.</p>
      <Answer id={name} title={`${title}: what you tried`} size="line" name="note" review={false} unfolded />
      <div aria-live="polite">
        {helps.slice(0, open).map((h, i) => (
          <div key={i} className="practice__said">
            <p className="question__n">{NAMES[i]}</p>
            <Html html={h} />
          </div>
        ))}
      </div>
      {/* Something to try things out on can give away what may be varied, so it comes with the first help. */}
      {open > 0 && lab}
      {open < helps.length && (
        <p className="practice__acts">
          <button type="button" className="btn" disabled={!may} onClick={() => setOpen(open + 1)}>
            {NAMES[open]}
          </button>
          {!may && (
            <button type="button" className="drill__link" onClick={() => setAnyway(true)}>
              Help me anyway
            </button>
          )}
        </p>
      )}
    </section>
  );
}
