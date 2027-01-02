"use client";

import Link from "next/link";
import { useEffect, useRef, useState } from "react";
import { FIRST, inWords, plus, shownOn } from "../../lib/days/days";

export const dayHref = (date: string, today: string) => (date === today ? "/day" : `/day/${date}`);
const month = (date: string) => date.slice(0, 7);
const step = (m: string, by: number) => {
  const [y, n] = m.split("-").map(Number);
  return new Date(Date.UTC(y, n - 1 + by, 1)).toISOString().slice(0, 7);
};

/** A month with the picture of each day on it. */
export function Month({ of, at, today }: { of: string; at?: string; today: string }) {
  const first = `${of}-01`;
  const lead = (new Date(first).getUTCDay() + 6) % 7;
  const days = Array.from({ length: 31 }, (_, i) => plus(first, i)).filter((d) => month(d) === of);
  return (
    <ol className="month" aria-label={new Date(first).toLocaleDateString("en-GB", { timeZone: "UTC", month: "long", year: "numeric" })}>
      {days.map((d, i) => {
        const shown = d <= today ? shownOn(d) : null;
        return (
          <li key={d} style={i ? undefined : { gridColumnStart: lead + 1 }}>
            {shown ? (
              <Link href={dayHref(d, today)} prefetch={false} aria-current={d === at ? "date" : undefined} aria-label={`${inWords(d)}: ${shown.post.title}`} title={shown.post.title}>
                <img src={`/days/${shown.post.id}.jpg`} alt="" loading="lazy" width={480} height={320} />
                <span>{i + 1}</span>
              </Link>
            ) : (
              <span>{i + 1}</span>
            )}
          </li>
        );
      })}
    </ol>
  );
}

/** The date, which opens the calendar of the days that have been. */
export function Days({ at, today }: { at: string; today: string }) {
  const [open, setOpen] = useState(false);
  const [of, setOf] = useState(month(at));
  const box = useRef<HTMLDivElement>(null);
  useEffect(() => (setOf(month(at)), setOpen(false)), [at]);
  useEffect(() => {
    if (!open) return;
    const out = (e: Event) => {
      if (e instanceof KeyboardEvent ? e.key === "Escape" : !box.current?.contains(e.target as Node)) setOpen(false);
    };
    document.addEventListener("pointerdown", out);
    document.addEventListener("keydown", out);
    return () => (document.removeEventListener("pointerdown", out), document.removeEventListener("keydown", out));
  }, [open]);
  return (
    <div ref={box} className="days">
      <button type="button" aria-expanded={open} onClick={() => setOpen(!open)}>
        {inWords(at)}
        <svg viewBox="0 0 24 24" width="17" height="17" aria-hidden="true">
          <path d="M4 7h16v13H4zM4 11h16M8 4v5M16 4v5" />
        </svg>
      </button>
      {open && (
        <div className="days__sheet" role="dialog" aria-label="Choose a day">
          <p>
            <button type="button" disabled={of <= month(FIRST)} onClick={() => setOf(step(of, -1))} aria-label="The month before">
              ‹
            </button>
            <b>{new Date(`${of}-01`).toLocaleDateString("en-GB", { timeZone: "UTC", month: "long", year: "numeric" })}</b>
            <button type="button" disabled={of >= month(today)} onClick={() => setOf(step(of, 1))} aria-label="The month after">
              ›
            </button>
          </p>
          <Month of={of} at={at} today={today} />
        </div>
      )}
    </div>
  );
}
