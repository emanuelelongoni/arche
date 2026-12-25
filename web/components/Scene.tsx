"use client";

import { useEffect, useRef, type ReactNode } from "react";
import { start } from "../scenes";

/** A treatise: its text, and beside it the one picture that the text moves. Without scripts the text stands alone. */
export function Scene({ name, children }: { name: string; children: ReactNode }) {
  const box = useRef<HTMLElement>(null);
  useEffect(() => {
    let stop: (() => void) | undefined;
    let gone = false;
    start(name, box.current!).then((s) => (gone ? s() : (stop = s)));
    return () => {
      gone = true;
      stop?.();
    };
  }, [name]);
  return (
    <article ref={box} className="scene">
      <div className="pin">
        <canvas aria-hidden="true" />
      </div>
      <div className="flow">{children}</div>
    </article>
  );
}

/** The small signs after sentences: pressing one opens a note that says what Lean has checked. */
export function Signs({ children }: { children: ReactNode }) {
  const press = (e: React.MouseEvent) => {
    const b = (e.target as HTMLElement).closest<HTMLButtonElement>("button.cert");
    if (!b) return;
    const note = document.getElementById(b.getAttribute("aria-controls")!);
    if (!note) return;
    note.hidden = !note.hidden;
    b.setAttribute("aria-expanded", String(!note.hidden));
  };
  return <div onClick={press}>{children}</div>;
}
