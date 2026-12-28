"use client";

import { useEffect, useState, type ReactNode } from "react";
import { VIEWS, type ViewName } from "../../lib/views/types";

/** What the server has for a view: null while it is on its way, "lost" if it did not come. */
export function useData<T>(view: ViewName): T | null | "lost" {
  const [data, setData] = useState<T | null | "lost">(null);
  useEffect(() => {
    let here = true;
    fetch(`/views/data/${view}`)
      .then((r) => (r.ok ? (r.json() as Promise<T>) : Promise.reject(new Error(String(r.status)))))
      .then((d) => here && setData(d), () => here && setData("lost"));
    return () => void (here = false);
  }, [view]);
  return data;
}

/** What the view is, above everything else in its panel. */
export const Head = ({ view }: { view: ViewName }) => (
  <>
    <h1>{VIEWS[view].title}</h1>
    <p>
      {VIEWS[view].about} <span className="quiet">The texts are drafts.</span>
    </p>
  </>
);

export const Waiting = ({ lost }: { lost: boolean }) => <p className="view__wait">{lost ? "The library could not be fetched. Load the page again." : "Fetching the library…"}</p>;

interface RowsProps {
  of: number[];
  title(i: number): string;
  note?(i: number, k: number): string | undefined;
  onPick(i: number): void;
  most?: number;
}
/** Things to choose, one beneath the other; a long list keeps its end folded. */
export function Rows({ of, title, note, onPick, most = 40 }: RowsProps) {
  const row = (i: number, k: number) => {
    const small = note?.(i, k);
    return (
      <li key={i}>
        <button type="button" onClick={() => onPick(i)}>
          {title(i)}
        </button>
        {small && <small>{small}</small>}
      </li>
    );
  };
  return (
    <>
      <ul>{of.slice(0, most).map(row)}</ul>
      {of.length > most && (
        <details>
          <summary>The other {of.length - most}</summary>
          <ul>{of.slice(most).map((i, k) => row(i, k + most))}</ul>
        </details>
      )}
    </>
  );
}

/** A field that looks through titles, and beneath it what it found, or else the children. */
export function Finder({ label, titles, typed, setTyped, onPick, children }: { label: string; titles: string[]; typed: string; setTyped(s: string): void; onPick(i: number): void; children: ReactNode }) {
  const words = plain(typed).split(/\s+/).filter(Boolean);
  const looking = words.join("").length > 1;
  const found = looking ? titles.flatMap((t, i) => (words.every((w) => plain(t).includes(w)) ? [i] : [])) : [];
  return (
    <>
      <input type="search" value={typed} placeholder={label} aria-label={`Find: ${label.toLowerCase()}`} onChange={(e) => setTyped(e.target.value)} onKeyDown={(e) => e.key === "Enter" && found.length && onPick(found[0])} />
      {!looking ? children : found.length ? <Rows of={found.slice(0, 30)} title={(i) => titles[i]} onPick={onPick} /> : <p className="quiet">Nothing here has these words in its title.</p>}
    </>
  );
}
/** Without accents and in small letters. */
const plain = (s: string) => s.normalize("NFD").replace(/\p{M}/gu, "").replace(/[’']/g, "'").toLowerCase();

export function Close({ onClick }: { onClick(): void }) {
  return (
    <button type="button" className="view__close" aria-label="Close" onClick={onClick}>
      <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
        <path d="M6 6l12 12M18 6L6 18" />
      </svg>
    </button>
  );
}
