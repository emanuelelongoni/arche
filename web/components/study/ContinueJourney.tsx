"use client";

import { useEffect, useState, type ReactNode } from "react";
import type { SavedPlan } from "../../app/way/resume";
import { onDone } from "../../lib/study/drilled";
import { said } from "../../lib/study/next";
import { WhereYouWere } from "../days/Mine";
import styles from "./ContinueJourney.module.css";

export function ContinueJourney({ children, home = false, were = false }: { children: ReactNode; home?: boolean; were?: boolean }) {
  const [value, set] = useState<SavedPlan | "loading" | "unavailable" | null>("loading");
  useEffect(() => {
    let version = 0;
    const refresh = async () => {
      const run = ++version;
      const s = said();
      if (!s.goal || s.journey !== s.goal) return set(null);
      try {
        const { resume } = await import("../../app/way/resume");
        const saved = await resume();
        if (run === version) set(saved ?? "unavailable");
      } catch {
        if (run === version) set("unavailable");
      }
    };
    void refresh();
    const off = onDone(refresh);
    window.addEventListener("pageshow", refresh);
    window.addEventListener("arche-done-kept", refresh);
    return () => {
      version++;
      off();
      window.removeEventListener("pageshow", refresh);
      window.removeEventListener("arche-done-kept", refresh);
    };
  }, []);
  if (!value) return children;
  if (value === "loading") return <p aria-busy="true">Finding your next step…</p>;
  if (value === "unavailable") return <p><a href="/way#journey">Open your saved journey</a></p>;
  const { goals, reading, entry, one } = value;
  const waiting = goals.every((g) => g.rest);
  return (
    <>
      {were && <WhereYouWere />}
      <section className={styles.plan} aria-label="Your saved journey" data-journey="">
        <div>
          <small>Your next step{reading && ` · ${reading.minutes} minutes`}</small>
          <h2>
            {reading ? <a href={reading.href} dangerouslySetInnerHTML={{ __html: reading.title }} /> :
             entry ? <a href={entry.href}>{entry.title}</a> : waiting ? "Your journeys are resting" : "You are there"}
          </h2>
          {reading ? <a href={reading.href}>Read it</a> : entry ? <a href={entry.href}>Open the entry</a> : null}
        </div>
        <div>
          <small>{goals.length === 1 ? "Your journey" : one ? "One after the other" : "By turns"}</small>
          <ul>{goals.map((g, i) => <li key={i}>
            <span dangerouslySetInnerHTML={{ __html: g.title }} />
            {g.total > 0 && <small>{g.done} of {g.total}</small>}
            {g.rest && <small>Resting</small>}
          </li>)}</ul>
          <a href="/way#journey">Continue your journey</a>
          {home && <> · <a href="/next">What next?</a></>}
        </div>
      </section>
      {!home && <details className={styles.more}><summary>Study settings and practice</summary>{children}</details>}
    </>
  );
}
