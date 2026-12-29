"use client";

import Link from "next/link";
import { useCallback, useEffect, useState } from "react";
import { onDone } from "../../lib/study/drilled";
import type { Item, NextData, NextReading } from "../../lib/study/next";
import { near } from "../../lib/study/near";
import type { Offer, Path } from "../../lib/study/path";
import { drawer, reader } from "../../lib/study/reader";
import { begun } from "../../lib/study/trail";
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
  path: Path | null;
  /** How long the rest of the path is, in words. */
  long: string;
  /** Without a goal: some that may suit. */
  offers: Offer[];
}
/** The proposal of `/next` for half an hour. Its code and data are fetched only for somebody who studies here. */
async function work(): Promise<Day> {
  const [n, { long, pathOf, suggest }, data] = await Promise.all([import("../../lib/study/next"), import("../../lib/study/path"), fetch("/next/data").then((x) => (x.ok ? (x.json() as Promise<NextData>) : Promise.reject(new Error(`${x.status}`))))]);
  const [s, log, now] = [n.said(), n.answers(), Date.now()];
  const b = n.beliefOf(data, log, s, now);
  const path = pathOf(data, b, log, s, now);
  const asked = n.asked(s);
  const items = !asked ? [] : (path?.now ?? n.today(data, b, log, s, now, 30));
  return { data, asked, items, minutes: items.reduce((sum, i) => sum + (i.kind === "read" ? 0 : n.TAKES[i.kind]), 0), path, long: path ? long(path.minutes) : "", offers: path || !asked ? [] : suggest(data, b, log, s).slice(0, 3) };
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
  const path = day?.path;
  const { shown, between } = path ? near(path.stations) : { shown: [], between: 0 };
  // The choice is kept like every other answer of `/next`, and can be changed on the page of the path.
  const choose = (goal: string) => void import("../../lib/study/next").then((n) => (n.say((x) => void (x.goal = goal)), look()));
  return (
    <section className="yours" aria-label="Your day">
      {were && <WhereYouWere />}
      {!failed && (
        <div className="yours__day" aria-busy={!day}>
          {day && !day.asked && (
            <div className="yours__next" data-alone={!path || undefined}>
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
              <Link href="/way#journey" prefetch={false}>Your journey</Link>
              <Link href="/next" className="yours__go">
                {back > 0 || asks ? "Begin today’s work" : "All of today"}
              </Link>
            </div>
          )}
          {path && (
            <nav className="yours__way" aria-label="Your way">
              <h3>
                <small>{path.reached ? "You have come to" : "Your way to"}</small> <Html of={path.goal.title} />
              </h3>
              <ol>
                {shown.map((x, k) => (
                  <li key={x.id} data-state={x.state} data-goal={k === shown.length - 1 || undefined} data-gap={(between > 0 && k === shown.length - 2) || undefined} aria-current={x.state === "now" ? "step" : undefined}>
                    <Link href={x.href} prefetch={false}>
                      <Html of={x.title} />
                    </Link>
                    {x.state === "now" && x.why && (
                      <p>
                        <Html of={x.why} />
                      </p>
                    )}
                    {between > 0 && k === shown.length - 2 && <small>then {between} more stations</small>}
                  </li>
                ))}
              </ol>
              <p>
                {path.reached ? (
                  <Link href="/next/path">Choose where to go now</Link>
                ) : (
                  <>
                    {path.had > 0 && `You seem to have ${path.had} of ${path.all} readings. `}What is left takes {day!.long}. <Link href="/next/path">The whole path, or another goal</Link>
                  </>
                )}
              </p>
            </nav>
          )}
          {day?.asked && !path && (
            <nav className="yours__way" aria-label="Your way">
              <h3>
                <small>Where do you want to go?</small> Choose a goal, and the way there will stand here.
              </h3>
              <ul>
                {day.offers.map((o) => (
                  <li key={o.id}>
                    <button type="button" onClick={() => choose(o.id)}>
                      <Html of={o.question} />
                    </button>
                    <small>
                      <Html of={o.title !== o.question ? o.title : day.data.subjects[o.trees.at(-1)!].title} />
                    </small>
                  </li>
                ))}
              </ul>
              <p>
                <Link href="/next/path">Something else, in your own words</Link>
              </p>
            </nav>
          )}
        </div>
      )}
    </section>
  );
}
