"use client";

import { useEffect, useRef, useState, type ReactNode } from "react";

/** What Lean has checked, folded: in words, and as Lean was given it. The formal statement comes when somebody opens this. */
export function Certificate({ name, path, at, children }: { name: string; path?: string; /** The file, for whoever wants all of it. */ at?: string; children: ReactNode }) {
  const [formal, setFormal] = useState<{ statement: string; line: number } | null>();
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
          <code>{formal.statement}</code>
        </pre>
      )}
      <p>Lean, a program that checks proofs, has checked a proof of the formal statement. Whether that statement says the same as the text here is for a reader to compare.</p>
      <p>
        {at ? (
          <a href={formal ? `${at}#L${formal.line}` : at} target="_blank" rel="noreferrer">
            The whole file, with the proof
          </a>
        ) : (
          <code>{name}</code>
        )}
      </p>
    </details>
  );
}
