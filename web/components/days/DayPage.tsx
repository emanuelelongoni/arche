"use client";

import dynamic from "next/dynamic";
import Link from "next/link";
import { usePathname } from "next/navigation";
import { useEffect, useRef, useState, type ComponentType } from "react";
import { sheet } from "../../lib/sheets";
import { dateAt, FAMILIES, FIRST, inWords, plus, short, shownOn, type PostId } from "../../lib/days/days";
import { FIRST_FACE } from "../../lib/faces/faces";
import { DOORS, useDoor, type Door } from "../../lib/study/door";
import { trail } from "../../lib/study/trail";
import { Face } from "../faces/Face";
import { dayHref, Days } from "./Days";
import { Mine, WhereYouWere } from "./Mine";
import type { PostProps } from "./Stage";
import { useBegun, Yours } from "./Yours";

/** Only the post that is shown is fetched. */
const SHOWS: Record<PostId, ComponentType<PostProps>> = {
  whole: dynamic(() => import("./Whole")),
  isle: dynamic(() => import("./Isle")),
  lamps: dynamic(() => import("./Lamps")),
  seventh: dynamic(() => import("./Seventh")),
  wager: dynamic(() => import("./Wager")),
  pair: dynamic(() => import("./Pair")),
  solid: dynamic(() => import("./Solid")),
  midnight: dynamic(() => import("./Midnight")),
  names: dynamic(() => import("./Names")),
  chomp: dynamic(() => import("./Chomp")),
  boxes: dynamic(() => import("./Boxes")),
  fifths: dynamic(() => import("./Fifths")),
  nails: dynamic(() => import("./Nails")),
};
const STORY = "#story";
/** Goes to the place of the story as soon as it is there. The text is fetched only then. */
const goTo = (story: HTMLElement | null) => {
  story?.scrollIntoView({ block: "start" });
  story?.focus({ preventScroll: true });
};
/** The special readings. A day may do without one, and then its page leads to a reading. One line for each: tools/release_tree.py takes out the line of a story that waits. */
const STORIES: Partial<Record<PostId, ComponentType>> = {
  whole: dynamic(() => import("./stories/Whole")),
  isle: dynamic(() => import("./stories/Isle")),
  lamps: dynamic(() => import("./stories/Lamps")),
  seventh: dynamic(() => import("./stories/Seventh")),
  wager: dynamic(() => import("./stories/Wager")),
  pair: dynamic(() => import("./stories/Pair")),
  solid: dynamic(() => import("./stories/Solid")),
  midnight: dynamic(() => import("./stories/Midnight")),
  names: dynamic(() => import("./stories/Names")),
  chomp: dynamic(() => import("./stories/Chomp")),
  boxes: dynamic(() => import("./stories/Boxes")),
  fifths: dynamic(() => import("./stories/Fifths")),
  nails: dynamic(() => import("./stories/Nails")),
};

/**
 * What stands at the front, or the page of an earlier day. `date` is what the server took for the reader's date; the browser knows better.
 * Under it stands Reference with the face of that day. At the front that is for visitors: somebody who studies here has their own day in its place.
 */
export function DayPage({ date, home = false }: { date: string; home?: boolean }) {
  // Both the guest home and /day follow local midnight. A dated bookmark stays on its date.
  const live = usePathname() === "/day" || home;
  const begun = useBegun();
  // Whoever has read one page has something to go back to, and may choose what the front page opens with.
  const [been, setBeen] = useState(false);
  useEffect(() => setBeen(trail().length > 0), []);
  const [today, setToday] = useState(date);
  const [turned, setTurned] = useState<string | null>(null);
  const [door, choose] = useDoor();
  // The story is closed until somebody asks for it: by the button, or by an address that ends in #story. The way back closes it.
  const [told, tell] = useState(false);
  // Somebody may press the button before the page has woken up. Then the address says so now, and the router is about to tidy it.
  const early = useRef(typeof location !== "undefined" && location.hash === STORY);
  const shows = useRef(date);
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
      if (first || !touched.current || !live) {
        setToday(local);
        // A page that turns closes its story. The first look only corrects the server's date.
        if (!first && live && local !== shows.current) tell(false);
        shows.current = local;
      }
      else setTurned(local);
      first = false;
      const midnight = new Date(now.getFullYear(), now.getMonth(), now.getDate() + 1).getTime();
      wait = window.setTimeout(look, Math.min(midnight - now.getTime() + 50, 3_600_000));
    };
    const back = () => document.visibilityState === "visible" && look();
    look();
    document.addEventListener("visibilitychange", back);
    return () => (clearTimeout(wait), document.removeEventListener("visibilitychange", back));
  }, [live]);

  const at = live ? today : date;
  useEffect(() => {
    const look = () => tell(location.hash === STORY);
    if (early.current || location.hash === STORY) tell(true);
    window.addEventListener("popstate", look);
    return () => window.removeEventListener("popstate", look);
  }, []);
  // From one day to another without a new page.
  const from = useRef(date);
  useEffect(() => {
    if (from.current !== date) tell(location.hash === STORY);
    from.current = date;
  }, [date]);
  const close = () => {
    tell(false);
    history.replaceState(history.state, "", location.pathname);
    document.querySelector<HTMLElement>(".stage__read")?.focus();
    scrollTo({ top: 0 });
  };
  const shown = shownOn(at);
  const mine = home && door !== null && door !== "day";
  if (!shown || (!live && date > today))
    return (
      <main className="page">
        <h1 className="t-h1">This day has not come yet</h1>
        <p>
          <Link href="/day">See today’s page</Link>
        </p>
      </main>
    );
  const Show = SHOWS[shown.post.id];
  const Tells = STORIES[shown.post.id];
  const post = Tells || shown.post.read.href !== STORY ? shown.post : { ...shown.post, read: { href: shown.post.ways[0].href, text: "Go one step further" } };
  // A visitor finds the page of the day and Reference, and nothing that speaks about them. A day before the first face stays as it was.
  const visits = home && !begun;
  const faced = visits || (!home && at >= FIRST_FACE);
  const [before, after] = [plus(at, -1), plus(at, 1)];
  return (
    <main className="front">
      {home && (
        <div className="front__mine">
          {mine && <Yours were={false} />}
          {(door === null || mine) && <Mine />}
          {mine && door === "work" && (
            <Link href="/day" className="today">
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
              <Link href="/day">The page of the day</Link>
            </p>
          )}
        </div>
      )}
      {!mine && (
        <div className="front__day">
          <div
            ref={stage}
            onPointerDown={() => (touched.current = true)}
            onKeyDown={() => (touched.current = true)}
            onClick={(e) => {
              if ((e.target as HTMLElement).closest("a")?.hash !== STORY) return;
              if (told) goTo(e.currentTarget.parentElement!.querySelector(".told"));
              tell(true);
            }}
          >
            <Show key={at} post={post} />
          </div>
          <div className="dateline">
            <nav aria-label="Days">
              {before >= FIRST ? (
                <Link href={dayHref(before, today)} aria-label={`The day before, ${short(before)}`} prefetch={false}>
                  ‹
                </Link>
              ) : (
                <span aria-hidden="true">‹</span>
              )}
              <Days at={at} today={today} />
              {after <= today ? (
                <Link href={dayHref(after, today)} aria-label={`The day after, ${short(after)}`} prefetch={false}>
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
                  shows.current = turned;
                  tell(false);
                  scrollTo(0, 0);
                }}
              >
                Turn the page
              </button>
            </p>
          )}
          {home &&
            (begun ? (
              <Yours />
            ) : (
              <WhereYouWere />
            ))}
          {Tells && told && (
            <div className="told" ref={goTo} tabIndex={-1}>
              <Tells />
              <p className={sheet("story", shown.post.id)} data-style={shown.post.id}>
                <button type="button" onClick={close}>
                  Close the story
                </button>
              </p>
            </div>
          )}
          {!visits && (
            <section className="day-ways">
              <h2>From here into the library</h2>
              <ul>
                {shown.post.ways.map((w, n) => (
                  <li key={w.href}>
                    <Link href={w.href} prefetch={false} data-style={shown.post.id}>
                      <img src={`/days/cards/${shown.post.id}-${n}.svg`} alt="" width={600} height={400} loading="lazy" />
                      <small>{w.step}</small>
                      <h3>{w.title}</h3>
                      <p>{w.why}</p>
                    </Link>
                  </li>
                ))}
              </ul>
            </section>
          )}
        </div>
      )}
      {faced ? (
        <Face date={at} touch={() => void (touched.current ||= !mine)} />
      ) : (
        <section className="library">
          <Link href="/map" prefetch={false} aria-label="Open the map of the library">
            <img src="/map/small" alt="" loading="lazy" width={1040} height={600} />
          </Link>
          <div>
            <h2>The whole library</h2>
            <p>All of it as one plant, seen from above. Open it when you want to see how things lie. The texts are drafts written by AI.</p>
            <p>
              <Link href="/map" prefetch={false}>
                Open the map
              </Link>
              {begun && (
                <Link href="/about" prefetch={false}>
                  What Archē is
                </Link>
              )}
            </p>
          </div>
        </section>
      )}
      {home && door && (begun || been) && (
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
