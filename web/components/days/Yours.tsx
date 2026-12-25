"use client";

import Link from "next/link";
import { useCallback, useEffect, useState } from "react";
import { onDone } from "../../lib/study/drilled";
import type { Item, NextData, NextReading } from "../../lib/study/next";
import { drawer, reader } from "../../lib/study/reader";
import type { Way } from "../../lib/study/stations";
import { begun } from "../../lib/study/trail";
import { WhereYouWere } from "./Mine";

/** Whether somebody studies here. False until this browser has been asked, and then again whenever something arrives. */
export function useBegun() {
  const [is, set] = useState(false);
  useEffect(() => {
    const look = () => {
      try {
        set(begun(localStorage, drawer("", reader)));
      } catch {
        // A private window: everybody in it is a visitor.
      }
    };
    look();
    return onDone(look);
  }, []);
  return is;
}

interface Day {
  data: NextData;
  asked: boolean;
  items: Item[];
  minutes: number;
  way: Way | null;
}
/** The proposal of `/next` for half an hour. Its code and data are fetched only for somebody who studies here. */
async function work(): Promise<Day> {
  const [n, { wayOf }, data] = await Promise.all([import("../../lib/study/next"), import("../../lib/study/stations"), fetch("/next/data").then((x) => (x.ok ? (x.json() as Promise<NextData>) : Promise.reject(new Error(`${x.status}`))))]);
  const [s, log, now] = [n.said(), n.answers(), Date.now()];
  if (!n.asked(s)) return { data, asked: false, items: [], minutes: 0, way: null };
  const b = n.beliefOf(data, log, s, now);
  const items = n.today(data, b, log, s, now, 30);
  const read = items.find((i) => i.kind === "read");
  return { data, asked: true, items, minutes: items.reduce((sum, i) => sum + (i.kind === "read" ? 0 : n.TAKES[i.kind]), 0), way: wayOf(data, b, s, read?.of) };
}
const Name = ({ r }: { r: NextReading }) => <span dangerouslySetInnerHTML={{ __html: r.title }} />;
const COUNT = ["", "a question", "two questions", "three questions", "four questions", "five questions", "six questions"];

/** A reader's own day: where they were, what is next and why, and the way that it is a part of. */
export function Yours({ were = true }: { were?: boolean }) {
  const [day, set] = useState<Day | null>(null);
  const [failed, fail] = useState(false);
  const look = useCallback(() => void work().then(set, () => fail(true)), []);
  useEffect(() => {
    look();
    return onDone(look);
  }, [look]);
  const back = day?.items.filter((i) => i.kind === "back").length ?? 0;
  const asks = day?.items.some((i) => i.kind === "assess");
  const read = day?.items.find((i) => i.kind === "read");
  const r = read && day!.data.readings[read.of];
  // Without a goal: what can be read after the next step, first that on which most stands.
  const opens = read
    ? day!.data.readings
        .filter((x) => x.needs.includes(read.of))
        .sort((x, y) => y.opens - x.opens)
        .slice(0, 3)
    : [];
  return (
    <section className="yours" aria-label="Your day">
      {were && <WhereYouWere />}
      {!failed && (
        <div className="yours__day" aria-busy={!day}>
          {day && !day.asked && (
            <div className="yours__next yours__next--new">
              <h2>
                <small>Your next step</small>
                What do you want to understand?
              </h2>
              <p>Say how far you have come and where you want to go, and answer some questions. Then your way there will stand here, with what to do today.</p>
              <Link href="/next" className="yours__go">
                Begin
              </Link>
            </div>
          )}
          {day?.asked && (
            <div className="yours__next">
              <h2>
                <small>Your next step</small>
                {r ? (
                  <Link href={r.href} prefetch={false}>
                    <Name r={r} />
                  </Link>
                ) : (
                  "Nothing new is open"
                )}
              </h2>
              {r && (
                <p>
                  {day.data.subjects[r.tree].title}, about {r.minutes} minutes.{r.opens > 1 && ` ${r.opens} later readings stand on it.`}
                </p>
              )}
              {(back > 0 || asks) && (
                <p>
                  Before it, {[back > 0 && `${COUNT[back] ?? `${back} questions`} about what you learned earlier`, asks && "a short look at where you stand"].filter(Boolean).join(" and ")}: about {day.minutes} minutes.
                </p>
              )}
              <Link href="/next" className="yours__go">
                {back > 0 || asks ? "Begin today’s work" : "All of today"}
              </Link>
            </div>
          )}
          {day?.asked && (
            <nav className="yours__way" aria-label="Your way">
              {day.way ? (
                <>
                  <p>
                    <small>Your way to</small> {day.way.goal.title}
                  </p>
                  <ol>
                    {day.way.stations.map((s) => (
                      <li key={s.id} data-state={s.state} data-goal={s.title === day.way!.goal.title || undefined} aria-current={s.state === "now" ? "step" : undefined}>
                        <Link href={s.href} prefetch={false}>
                          {s.title}
                        </Link>
                        {s.why && <small>{s.why}</small>}
                      </li>
                    ))}
                  </ol>
                </>
              ) : (
                <>
                  {opens.length > 0 && (
                    <>
                      <p>
                        <small>What it leads to</small>
                      </p>
                      <ul>
                        {opens.map((o) => (
                          <li key={o.id}>
                            <Link href={o.href} prefetch={false}>
                              <Name r={o} />
                            </Link>
                          </li>
                        ))}
                      </ul>
                    </>
                  )}
                  <p>
                    You have not said yet what you want to reach. <Link href="/next">Choose something</Link>, and the way there will stand here.
                  </p>
                </>
              )}
            </nav>
          )}
        </div>
      )}
    </section>
  );
}
