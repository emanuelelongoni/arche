"use client";

import Link from "next/link";
import { useCallback, useEffect, useState } from "react";
import { onDone } from "../../lib/study/drilled";
import type { Item, NextData, NextReading, Said } from "../../lib/study/next";
import { data as fetched } from "../study/readings";
import type { Progress } from "../../lib/study/stretch";
import { drawer, reader } from "../../lib/study/reader";
import { begun } from "../../lib/study/trail";
import { hrefOf, whyOf } from "../../lib/study/works";
import { Weeks } from "../study/Weeks";
import { ContinueJourney } from "../study/ContinueJourney";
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
  said: Said;
  /** The goal of the next weeks. */
  weeks: Progress | null;
}
/** The proposal of `/next` for half an hour. Its code and data are fetched only for somebody who studies here. */
async function work(): Promise<Day> {
  const [n, { progress, settled }] = await Promise.all([import("../../lib/study/next"), import("../../lib/study/stretch")]);
  const data = await fetched(n.said().goal, ...(n.said().also ?? []));
  const [told, log, now] = [n.said(), n.answers(), Date.now()];
  const b = n.beliefOf(data, log, told, now);
  const s = settled(data, b, log, told, now);
  const asked = n.asked(s);
  const items = asked ? n.today(data, b, log, s, now, 30) : [];
  return { data, asked, items, minutes: items.reduce((sum, i) => sum + (i.kind === "read" || i.kind === "work" ? 0 : n.TAKES[i.kind]), 0), said: s, weeks: asked ? progress(data, b, log, s, now) : null };
}
const Html = ({ of }: { of: string }) => <span dangerouslySetInnerHTML={{ __html: of }} />;
const Name = ({ r }: { r: NextReading }) => <Html of={r.title} />;
const COUNT = ["", "a question", "two questions", "three questions", "four questions", "five questions", "six questions"];

/** A reader's own day: where they were, what is next and why, and the way that it is a part of. */
export function Yours({ were = true }: { were?: boolean }) {
  return <ContinueJourney home were={were}><OrdinaryDay were={were} /></ContinueJourney>;
}

function OrdinaryDay({ were }: { were: boolean }) {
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
  const larger = day?.items.find((i) => i.kind === "work")?.place;
  return (
    <section className="yours" aria-label="Your day">
      {were && <WhereYouWere />}
      {!failed && (
        <div className="yours__day" aria-busy={!day}>
          {day && !day.asked && (
            <div className="yours__next" data-alone>
              <h2>
                <small>Your next step</small>
                What do you want to understand?
              </h2>
              <p>Say how far you have come and where you want to go, and answer some questions. Then your way there will stand here, with what to do today.</p>
              <Link href="/way#journey" prefetch={false}>Your journey</Link>
              <Link href="/next" className="yours__go">
                Begin
              </Link>
            </div>
          )}
          {day?.asked && (
            <div className="yours__next">
              <h2>
                <small>Your next step</small>
                {larger ? (
                  <Link href={hrefOf(larger)} prefetch={false} dangerouslySetInnerHTML={{ __html: larger.work.title }} />
                ) : r ? (
                  <Link href={r.href} prefetch={false}>
                    <Name r={r} />
                  </Link>
                ) : (
                  "Nothing new is open"
                )}
              </h2>
              {larger && (
                <p>{whyOf(larger)}</p>
              )}
              {!larger && r && (
                <p>
                  {day.data.subjects[r.tree].title}, about {r.minutes} minutes.{r.opens > 1 && ` ${r.opens} later readings stand on it.`}
                </p>
              )}
              {(back > 0 || asks) && (
                <p>
                  Before it, {[back > 0 && `${COUNT[back] ?? `${back} questions`} about what you learned earlier`, asks && "a short look at where you stand"].filter(Boolean).join(" and ")}: about {day.minutes} minutes.
                </p>
              )}
              <Link href="/way#journey" prefetch={false}>Your journey</Link>
              <Link href="/next" className="yours__go">
                {back > 0 || asks ? "Begin today’s work" : "All of today"}
              </Link>
            </div>
          )}
          {day?.weeks && <Weeks data={day.data} progress={day.weeks} said={day.said} short />}
        </div>
      )}
    </section>
  );
}
