"use client";

import Link from "next/link";
import { useEffect, useRef, useState } from "react";
import type { Entry } from "../../lib/faces/data";

const known = new Map<string, Promise<unknown>>();
/** A file of public/faces. One that did not come is asked for again the next time. */
export function data<T>(file: string): Promise<T> {
  let got = known.get(file);
  if (!got) {
    got = fetch(`/faces/${file}.json`).then((r) => (r.ok ? r.json() : Promise.reject(new Error(`${file}: ${r.status}`))));
    known.set(file, got);
    got.catch(() => known.delete(file));
  }
  return got as Promise<T>;
}
/** What a face shows, or null until it is there. Without it the links under the face still lead to the catalogue. */
export function useData<T>(file: string): T | null {
  const [got, set] = useState<T | null>(null);
  useEffect(() => {
    let here = true;
    data<T>(file).then((d) => here && set(d), () => {});
    return () => void (here = false);
  }, [file]);
  return got;
}

/** Calls `f` when the width of an element changes; a phone's bars come and go without that. */
export function onWidth(of: HTMLElement, f: () => void) {
  let was = of.clientWidth;
  const eye = new ResizeObserver(() => {
    if (of.clientWidth === was) return;
    was = of.clientWidth;
    f();
  });
  eye.observe(of);
  return () => eye.disconnect();
}

/** The same for a face that is laid out by its height too. */
export function onSize(of: HTMLElement, f: () => void) {
  let was = "";
  const eye = new ResizeObserver(() => {
    const now = `${of.clientWidth} ${of.clientHeight}`;
    if (was && now !== was) f();
    was = now;
  });
  eye.observe(of);
  return () => eye.disconnect();
}

/** What an entry says in a sentence, and the way to it. `on`: what it rests on directly. `keys`: it was opened from the keyboard, so the keyboard goes there and comes back. */
export function Card({ entry, on, keys, close }: { entry: Entry | null; on?: string[]; keys: boolean; close: () => void }) {
  const link = useRef<HTMLAnchorElement>(null);
  const from = useRef<HTMLElement | null>(null);
  const id = entry?.id;
  useEffect(() => {
    if (!id || !keys) return;
    from.current = document.activeElement as HTMLElement;
    link.current?.focus({ preventScroll: true });
  }, [id, keys]);
  const end = () => {
    close();
    from.current?.focus({ preventScroll: true });
    from.current = null;
  };
  useEffect(() => {
    if (!id) return;
    const key = (e: KeyboardEvent) => e.key === "Escape" && end();
    addEventListener("keydown", key);
    return () => removeEventListener("keydown", key);
  });
  return (
    <div className="face__say" aria-live="polite">
      {entry && (
        <div className="face__card">
          <small>{entry.kind}</small>
          <b>{entry.title}</b>
          {entry.gist && <p>{entry.gist}</p>}
          {on && on.length > 0 && <p className="face__on">Rests on: {on.join(", ")}.</p>}
          <Link ref={link} href={`/atom/${entry.id}`} prefetch={false}>
            Open
          </Link>
          <button type="button" onClick={end} aria-label="Close">
            ×
          </button>
        </div>
      )}
    </div>
  );
}
