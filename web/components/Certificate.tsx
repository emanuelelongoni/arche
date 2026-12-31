"use client";

import { useEffect, useRef, useState, type ReactNode } from "react";

/** What Lean has checked, folded: in words, and as Lean was given it. The formal statement comes when somebody opens this. */
export function Certificate({ name, path, at, children }: { name: string; path?: string; /** The file, for whoever wants all of it. */ at?: string; children: ReactNode }) {
  const [formal, setFormal] = useState<{ statement: string; line: number; proved: boolean; given: string } | null>();
  const fold = useRef<HTMLDetailsElement>(null);
  const load = () => {
    if (formal !== undefined || !path || !fold.current?.open) return;
    fetch(`/api/lean?${new URLSearchParams({ name, path })}`)
      .then((r) => (r.ok ? r.json() : null))
      .then(setFormal, () => {});
  };
  // Somebody may have opened it before the page was ready to notice.
  useEffect(load, []); // eslint-disable-line react-hooks/exhaustive-deps
  return (
    <details ref={fold} className="lean" onToggle={load}>
      <summary>Lean certificate</summary>
      {children}
      {formal && (
        <pre tabIndex={0}>
          <code>{(formal.given && formal.given + "\n\n") + formal.statement}</code>
        </pre>
      )}
      <p>
        Lean, a program that checks proofs, {!formal ? "has accepted the formal text behind this" : formal.proved ? "has checked a proof of this statement" : "has accepted this definition, with every proof that it contains"}. Whether it says the same as the text here is for a reader to compare.{" "}
        {formal?.given && "The lines above it stand in the file for several theorems: of the assumptions with a name in them, it has only those that it mentions or that include lists. "}
        {formal && "Names that Mathlib does not know are defined in the file, or in one that it imports."}
      </p>
      <p>
        {!formal && (
          <>
            <code>{name}</code>{" "}
          </>
        )}
        {at && (
          <a href={formal ? `${at}#L${formal.line}` : at} target="_blank" rel="noreferrer">
            The whole file
          </a>
        )}
      </p>
    </details>
  );
}
