"use client";

import { useState } from "react";
import { asked, farOf, type NextData, type Said } from "../../lib/study/next";

const STEPS = ["Nothing yet", "The first notions", "About a course", "More than a course"];

/** What the reader says about themselves before anything is asked: for each subject how far, and what they want now. */
export function Talk({ data: d, said: s, start }: { data: NextData; said: Said; start: (said: Pick<Said, "far" | "focus" | "lacks">, ask: boolean) => void }) {
  const [far, setFar] = useState<Record<string, number>>(() => Object.fromEntries(farOf(d, s).flatMap((x, k) => (x === null ? [] : [[d.subjects[k].id, x]]))));
  const [focus, setFocus] = useState(s.focus);
  const [lacks, setLacks] = useState(s.lacks);
  const toggle = (l: string[], id: string) => (l.includes(id) ? l.filter((x) => x !== id) : [...l, id]);
  // What was left at "Nothing yet" is said too.
  const said = { far: { ...Object.fromEntries(d.subjects.map(({ id }) => [id, 0])), ...far }, focus, lacks };
  return (
    <form
      className="next__talk"
      onSubmit={(e) => {
        e.preventDefault();
        start(said, true);
      }}
    >
      <p>Say roughly how far you have come. Then a few questions find where your knowledge ends, and you are told what to study now. Nothing depends on the answers but that: every page stays open to you.</p>
      <fieldset>
        <legend>How far have you come, and what do you want to study now?</legend>
        <ul className="next__subjects">
          {d.subjects.map(({ id, title }) => (
            <li key={id}>
              <span>{title}</span>
              <select aria-label={`How far in ${title}`} value={Math.round((far[id] ?? 0) * 3)} onChange={(e) => setFar((f) => ({ ...f, [id]: Number(e.target.value) / 3 }))}>
                {STEPS.map((t, i) => (
                  <option key={t} value={i}>
                    {t}
                  </option>
                ))}
              </select>
              <label className="opt">
                <input type="checkbox" checked={focus.includes(id)} onChange={() => setFocus((l) => toggle(l, id))} />
                <span>
                  study now<span className="sr">: {title}</span>
                </span>
              </label>
            </li>
          ))}
        </ul>
      </fieldset>
      <details className="next__all">
        <summary>What the questions may use</summary>
        <fieldset>
          <legend>Which of these do you know? The questions will not use the others.</legend>
          {d.background.map((b) => (
            <label key={b.id} className="opt">
              <input type="checkbox" checked={!lacks.includes(b.id)} onChange={() => setLacks((l) => toggle(l, b.id))} />
              <span>{b.title}</span>
            </label>
          ))}
        </fieldset>
      </details>
      <p className="next__acts">
        <button type="submit" className="btn btn--primary">
          {asked(s) ? "Ask me anew" : "Begin"}
        </button>
        <button type="button" className="drill__link" onClick={() => start(said, false)}>
          Propose something without questions
        </button>
      </p>
    </form>
  );
}
