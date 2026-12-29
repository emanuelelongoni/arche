"use client";

import type { ReactNode } from "react";
import { useJourney } from "./useJourney";
import { WhereYouWere } from "../days/Mine";
import styles from "./ContinueJourney.module.css";

export function ContinueJourney({ children, home = false, were = false }: { children: ReactNode; home?: boolean; were?: boolean }) {
  const value = useJourney(undefined, true);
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
          <small>Your next step{reading && ` · ${reading.kind}${reading.minutes ? ` · ${reading.minutes} minutes` : ""}`}</small>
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
