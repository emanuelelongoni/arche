"use client";

import dynamic from "next/dynamic";
import Link from "next/link";
import { useEffect, useRef, useState, type ComponentType } from "react";
import { dateAt, FAMILIES, FIRST, inWords, plus, short, shownOn, type PostId } from "../../lib/days/days";
import { DOORS, useDoor, type Door } from "../../lib/study/door";
import { Days } from "./Days";
import { Mine, WhereYouWere } from "./Mine";
import type { PostProps } from "./Stage";

/** Only the post that is shown is fetched. */
const SHOWS: Record<PostId, ComponentType<PostProps>> = {
  isle: dynamic(() => import("./Isle")),
  lamps: dynamic(() => import("./Lamps")),
  seventh: dynamic(() => import("./Seventh")),
  wager: dynamic(() => import("./Wager")),
  pair: dynamic(() => import("./Pair")),
  solid: dynamic(() => import("./Solid")),
  midnight: dynamic(() => import("./Midnight")),
  names: dynamic(() => import("./Names")),
};
const hrefOf = (date: string, today: string) => (date === today ? "/" : `/day/${date}`);

/**
 * What stands at the front, or the page of an earlier day. `date` is what the server took for the reader's date; the browser knows better.
 */
export function DayPage({ date, home = false }: { date: string; home?: boolean }) {
  const [today, setToday] = useState(date);
  const [turned, setTurned] = useState<string | null>(null);
  const [door, choose] = useDoor();
  const touched = useRef(false);
  const stage = useRef<HTMLDivElement>(null);

  // The date where the reader is. At midnight the page turns, but not under the hands of somebody who is busy with it.
  useEffect(() => {
    let first = true;
    let wait = 0;
    const look = () => {
      clearTimeout(wait);
      const now = new Date();
      const local = dateAt(now.getTime());
      if (first || !touched.current || !home) setToday(local);
      else setTurned(local);
      first = false;
      const midnight = new Date(now.getFullYear(), now.getMonth(), now.getDate() + 1).getTime();
      wait = window.setTimeout(look, Math.min(midnight - now.getTime() + 50, 3_600_000));
    };
    const back = () => document.visibilityState === "visible" && look();
    look();
    document.addEventListener("visibilitychange", back);
    return () => (clearTimeout(wait), document.removeEventListener("visibilitychange", back));
  }, [home]);

  const at = home ? today : date;
  const shown = shownOn(at);
  const mine = home && door !== null && door !== "day";
  if (!shown || (!home && date > today))
    return (
      <main className="page">
        <h1 className="t-h1">This day has not come yet</h1>
        <p>
          <Link href="/">See today’s page</Link>
        </p>
      </main>
    );
  const Show = SHOWS[shown.post.id];
  const earlier = [1, 2, 3].map((n) => plus(at, -n)).filter((d) => d >= FIRST);
  const [before, after] = [plus(at, -1), plus(at, 1)];
  return (
    <main className="front">
      {home && (
        <div className="front__mine">
          {(door === null || mine) && <Mine />}
          {mine && door === "work" && (
            <Link href={`/day/${at}`} className="today">
              <img src={`/days/${shown.post.id}.jpg`} alt="" width={480} height={320} />
              <span>
                <small>
                  {inWords(at)}. {FAMILIES[shown.post.family]}
                </small>
                {shown.post.title}
              </span>
            </Link>
          )}
          {mine && door === "only" && (
            <p className="front__quiet">
              <Link href={`/day/${at}`}>The page of the day</Link>
            </p>
          )}
        </div>
      )}
      {!mine && (
        <div className="front__day">
          <div ref={stage} onPointerDown={() => (touched.current = true)} onKeyDown={() => (touched.current = true)}>
            <Show key={at} post={shown.post} />
          </div>
          <div className="dateline">
            <nav aria-label="Days">
              {before >= FIRST ? (
                <Link href={hrefOf(before, today)} aria-label={`The day before, ${short(before)}`} prefetch={false}>
                  ‹
                </Link>
              ) : (
                <span aria-hidden="true">‹</span>
              )}
              <Days at={at} today={today} />
              {after <= today ? (
                <Link href={hrefOf(after, today)} aria-label={`The day after, ${short(after)}`} prefetch={false}>
                  ›
                </Link>
              ) : (
                <span aria-hidden="true">›</span>
              )}
            </nav>
            <p>
              {FAMILIES[shown.post.family]}
              {shown.first && <>, first shown on {short(shown.first)}</>}
            </p>
            <details>
              <summary>Why it looks like this</summary>
              <p>{shown.post.look}</p>
            </details>
          </div>
          {turned && turned !== at && (
            <p className="front__turned" role="status">
              A new day has begun.{" "}
              <button
                type="button"
                onClick={() => {
                  touched.current = false;
                  setTurned(null);
                  setToday(turned);
                  scrollTo(0, 0);
                }}
              >
                Turn the page
              </button>
            </p>
          )}
          {home && <WhereYouWere />}
          <section className="ways">
            <h2>From here</h2>
            <ul>
              {shown.post.ways.map((w) => (
                <li key={w.href}>
                  <h3>{w.step}</h3>
                  <Link href={w.href} prefetch={false}>
                    {w.title}
                  </Link>
                  <p>{w.why}</p>
                </li>
              ))}
            </ul>
          </section>
          {earlier.length > 0 && (
            <section className="earlier">
              <h2>The days before</h2>
              <ul>
                {earlier.map((d) => {
                  const { post } = shownOn(d)!;
                  return (
                    <li key={d}>
                      <Link href={hrefOf(d, today)} prefetch={false} data-style={post.id}>
                        <img src={`/days/${post.id}.jpg`} alt="" width={480} height={320} loading="lazy" />
                        <span>{post.title}</span>
                        <small>{inWords(d)}</small>
                      </Link>
                    </li>
                  );
                })}
              </ul>
            </section>
          )}
        </div>
      )}
      <section className="whole">
        <Link href="/map" prefetch={false} aria-label="Open the map of the library">
          <img src="/map/small" alt="" loading="lazy" width={1040} height={600} />
        </Link>
        <div>
          <h2>The whole library</h2>
          <p>All of it as one plant, seen from above. Open it when you want to see how things lie. The texts are drafts.</p>
          <p>
            <Link href="/map" prefetch={false}>
              Open the map
            </Link>
          </p>
        </div>
      </section>
      {home && door && (
        <form className="door">
          <fieldset>
            <legend>When I open Archē, show me</legend>
            {(Object.keys(DOORS) as Door[]).map((d) => (
              <label key={d}>
                <input type="radio" name="door" value={d} checked={door === d} onChange={() => choose(d)} />
                {DOORS[d]}
              </label>
            ))}
          </fieldset>
        </form>
      )}
    </main>
  );
}
