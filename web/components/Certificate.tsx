"use client";

import { useEffect, useRef, useState, type ReactNode } from "react";

/** What Lean takes from the lines on variables: not all of it. */
const counting = ({ given, proved }: { given: string; proved: boolean }) =>
  !/^variable\b/m.test(given)
    ? ""
    : proved
      ? "The lines above the statement come from the file and may serve other theorems too. An assumption in round or curly brackets counts here only if the statement mentions its name, or if an “include” line names it and no later “omit” line takes it back. One in square brackets counts whenever everything it speaks of occurs here, unless an “omit” line names it. "
      : "The lines above the definition come from the file and may serve others too. Of what they name or assume, the definition has only what it uses. ";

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
        {formal && counting(formal)}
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
