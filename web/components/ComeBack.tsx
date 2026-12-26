"use client";

import { createContext, useContext, useEffect, useState, type ReactNode } from "react";
import { Html } from "./Html";
import { Choose } from "./study/hands/kit";

const Back = createContext(false);

/** A reading that knows a question for its parts: read it, or come back to it and find only the questions. */
export function ComeBack({ children }: { children: ReactNode }) {
  const [back, set] = useState(false);
  // An address that ends in #again opens it folded.
  useEffect(() => {
    if (location.hash === "#again") set(true);
  }, []);
  return (
    <Back value={back}>
      <div className="comeback" data-study="">
        <Choose names={["Read it", "Come back to it"]} at={back ? 1 : 0} on={(i) => set(i === 1)} label="How to meet this page" />
        {back && <p>Each part has folded to one question. Answer it from memory, then compare, and open only what is gone.</p>}
      </div>
      {children}
    </Back>
  );
}

/** One part under its heading. For somebody who comes back it is its question, until they ask for the text. */
export function Part({ heading, ask, say, children }: { heading: string; ask: string; say: string; children: ReactNode }) {
  const back = useContext(Back);
  const [open, set] = useState(false);
  useEffect(() => set(false), [back]);
  const folded = back && !open;
  return (
    <section className="part" data-back={back || undefined}>
      <Html className="prose" html={heading} />
      {back && (
        <div className="part__again">
          <Html className="part__ask" html={ask} />
          <details>
            <summary>Compare</summary>
            <Html html={say} />
          </details>
          <button type="button" className="drill__link" aria-expanded={open} onClick={() => set(!open)}>
            {open ? "Fold it again" : "Read this part again"}
          </button>
        </div>
      )}
      <div hidden={folded}>{children}</div>
    </section>
  );
}
