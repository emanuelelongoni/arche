"use client";

import Link from "next/link";
import { useCallback, useEffect, useMemo, useRef, useState } from "react";
import { onDone } from "../../lib/study/drilled";
import { answers, asked, beliefOf, readingOf, said, say, type NextData, type Said } from "../../lib/study/next";
import { aims, long, offer, pathOf, suggest, type Offer, type Path as Walk, type Station } from "../../lib/study/path";
import { EVERYTHING, wayOf, WAYS, type Way } from "../../lib/study/way";
import { useFound } from "./find";
import { data } from "./readings";

const Html = ({ of }: { of: string }) => <span dangerouslySetInnerHTML={{ __html: of }} />;
const WAY: Record<Way, { name: string; about: string }> = {
  straight: { name: "Straight there", about: "Only what the goal needs and you seem to lack." },
  views: { name: "With views", about: "The same, with readings beside the way, and things to look at from each station." },
  ground: { name: "From the ground up", about: "Every question on the way in full, also what you may have already." },
};
const readings = (n: number) => (n === 1 ? "one reading" : `${n} readings`);

function Stations({ data: d, path: p, known }: { data: NextData; path: Walk; known?: (id: string) => void }) {
  const lacks = (x: Station) => x.read.filter((r) => !r.has).length;
  return (
    <ol className="path">
      {p.stations.map((x) => (
        <li key={x.id} data-state={x.state}>
          <h3>
            {x.state === "now" ? (
              <Link href={x.href}>
                <Html of={x.title} />
              </Link>
            ) : (
              <Html of={x.title} />
            )}
            {x.state !== "ahead" && <span className="sr">, {x.state === "now" ? "you are here" : "behind you"}</span>}
          </h3>
          <p>
            <Html of={x.why} />
          </p>
              {x.able && x.state !== "behind" && (
                <p className="quiet">
                  Then you can <Html of={x.able} />.
                </p>
              )}
              {x.view && (
                <p>
                  A view from here:{" "}
                  <Link href={x.view.href}>
                    <Html of={x.view.title} />
                  </Link>
                </p>
              )}
              <details>
                <summary>{x.state === "behind" ? readings(x.read.length) : `${readings(lacks(x))}, ${long(x.minutes)}`}</summary>
                <ul className="rows">
                  {x.read.map(({ of, has }) => (
                    <li key={of} data-state={has ? "have" : "open"}>
                      <Link href={d.readings[of].href}>
                        <Html of={d.readings[of].title} />
                      </Link>
                      {has ? (
                        <span className="tag">you seem to have it</span>
                      ) : (
                        <>
                          {" "}
                          <button type="button" className="rows__let" onClick={() => known?.(d.readings[of].id)}>
                            I know this
                          </button>
                        </>
                      )}
                    </li>
                  ))}
                </ul>
              </details>
        </li>
      ))}
    </ol>
  );
}

/** The page on which one chooses a goal and compares the ways to it. */
export function Paths() {
  const [d, setData] = useState<NextData | null>(null);
  const [failed, fail] = useState(false);
  const fetchIt = useCallback(() => {
    fail(false);
    data(said().goal, ...(said().also ?? [])).then(setData, () => fail(true));
  }, []);
  useEffect(fetchIt, [fetchIt]);
  if (d) return <Chosen data={d} />;
  if (!failed) return <div className="drill--wait" aria-busy="true" />;
  return (
    <p>
      This page could not be fetched.{" "}
      <button type="button" className="drill__link" onClick={fetchIt}>
        Try again
      </button>
    </p>
  );
}

function Chosen({ data: d }: { data: NextData }) {
  const look = useCallback(() => {
    const s = said();
    const log = answers();
    const now = Date.now();
    return { s, log, now, belief: beliefOf(d, log, s, now) };
  }, [d]);
  const [v, set] = useState(look);
  useEffect(() => onDone(() => set(look())), [look]);
  const change = (g: (s: Said) => void) => {
    say(g);
    set(look());
  };
  const { s, log, now, belief } = v;
  const top = useRef<HTMLElement>(null);
  const paths = useMemo(() => Object.fromEntries(WAYS.map((way) => [way, pathOf(d, belief, log, { ...s, way }, now)])) as Record<Way, Walk | null>, [d, belief, log, s, now]);
  const p = paths[wayOf(s.way)];
  const offers = useMemo(() => suggest(d, belief, log, s), [d, belief, log, s]);
  const subject = s.goal?.startsWith("subject:") ? s.goal.slice(8) : null;
  const go = (goal: string) => {
    change((x) => void (x.goal = goal));
    requestAnimationFrame(() => {
      top.current?.focus({ preventScroll: true });
      top.current?.scrollIntoView();
    });
  };
  return (
    <div className="desk next aims">
      {p && (
        <section ref={top} tabIndex={-1} aria-label="Your path">
          <h2 className="t-h2">
            <Html of={p.reached ? `You have come to “${p.goal.title}”` : `To “${p.goal.title}”`} />
          </h2>
          <p>
            <em>
              <Html of={offer(d, belief, log, s, p.goal.id)!.question} />
            </em>{" "}
            <Html of={p.goal.why} />
          </p>
          {!p.reached && (
            <div className="ways" role="group" aria-label="How do you want to go?">
              {WAYS.map((w) => {
                const x = paths[w]!;
                return (
                  <button key={w} type="button" aria-pressed={w === p.way} onClick={() => change((y) => void (y.way = w))}>
                    <b>{WAY[w].name}</b>
                    {WAY[w].about} {readings(x.all - x.had).replace(/^o/, "O")}, {long(x.minutes)}.
                  </button>
                );
              })}
            </div>
          )}
          <Stations data={d} path={p} known={(id) => change((x) => void (x.says[id] = { has: true, at: Date.now() }))} />
          <p className="next__acts">
            {!p.reached && (
              <Link className="btn btn--primary" href="/next">
                What to do now
              </Link>
            )}
            {subject && (
              <button type="button" className="rows__let" onClick={() => change((x) => void (x.fresh = s.fresh?.[subject] ? {} : { ...x.fresh, [subject]: Date.now() }))}>
                {s.fresh?.[subject] ? "Count what I knew before" : "Study it from scratch"}
              </button>
            )}
            <button type="button" className="rows__let" onClick={() => change((x) => void (x.goal = null))}>
              Go without a goal
            </button>
          </p>
          {!asked(s) && (
            <p className="quiet">
              Nothing is known about you yet, so this path begins at the beginning. <Link href="/next">Say how far you have come</Link>, and it begins where you are.
            </p>
          )}
        </section>
      )}

      {s.goal === EVERYTHING ? (
        <section ref={top} tabIndex={-1} aria-label="Your path">
          <h2 className="t-h2">You study everything</h2>
          <p>Every few weeks you get a new goal: mostly one thing and what goes on from it, with something close to it and something far away. What comes near is chosen by how many readings of the two need or help one another.</p>
          <p className="next__acts">
            <Link className="btn btn--primary" href="/next">
              Your goal for the next weeks
            </Link>
            <button type="button" className="rows__let" onClick={() => change((x) => void (x.goal = null))}>
              Only the subjects I chose
            </button>
          </p>
        </section>
      ) : (
        <section>
          <h2 className="t-h2">Study everything</h2>
          <p>No single goal, but a mix of all of Archē that changes every few weeks: mostly one thing and what goes on from it, with something close to it and something far away.</p>
          <p className="next__acts">
            <button type="button" className="btn" onClick={() => go(EVERYTHING)}>
              Study everything
            </button>
          </p>
        </section>
      )}

      <section>
        <h2 className="t-h2">{p ? "Other goals" : "Where do you want to go?"}</h2>
        <Offers data={d} list={offers} go={go} />
        <Words data={d} go={go} offer={(id) => offer(d, belief, log, s, id)} />
        <All data={d} go={go} offer={(id) => offer(d, belief, log, s, id)} />
      </section>

      <section>
        <h2 className="t-h2">What do you know from elsewhere?</h2>
        <p className="quiet">It changes which goals are proposed, and why. How far you have come in each subject of mathematics you say on {<Link href="/next">the page before this one</Link>}.</p>
        <p className="next__acts">
          {d.grounds.map((g) => (
            <label key={g.id} className="opt">
              <input type="checkbox" checked={s.grounds.includes(g.id)} onChange={() => change((x) => void (x.grounds = x.grounds.includes(g.id) ? x.grounds.filter((y) => y !== g.id) : [...x.grounds, g.id]))} />
              <span>{g.title}</span>
            </label>
          ))}
        </p>
      </section>
      <p className="quiet next__foot">The path is laid anew when you learn something or change your mind. Every page stays open to you, whether it lies on the path or not.</p>
    </div>
  );
}

const half = (o: Offer) => {
  if (!o.minutes) return "You seem to have all of it. ";
  const share = o.had / o.all;
  return share >= 0.7 ? "You seem to have most of what it needs. " : share >= 0.4 ? "You seem to have about half of what it needs. " : "";
};
function Offers({ data: d, list, go }: { data: NextData; list: Offer[]; go: (id: string) => void }) {
  return (
    <ul className="rows next__offers">
      {list.map((o) => (
        <li key={o.id}>
          <button type="button" className="next__title" onClick={() => go(o.id)}>
            <Html of={o.question} />
          </button>
          <p className="why">
            {o.title !== o.question && (
              <>
                <Html of={o.title} />,{" "}
              </>
            )}
            {(o.trees.length > 1 ? "through " : "in ").replace(/^./, (c) => (o.title === o.question ? c.toUpperCase() : c))}
            {o.trees.map((k) => d.subjects[k].title.toLowerCase()).join(", ")}. {half(o)}
            {o.minutes > 0 && `It takes ${long(o.minutes)}. `}
            {o.because && <Html of={o.because} />}
          </p>
        </li>
      ))}
    </ul>
  );
}

/** A goal in the reader's own words, found with the search of the library. */
function Words({ data: d, go, offer }: { data: NextData; go: (id: string) => void; offer: (id: string) => Offer | null }) {
  const [q, set] = useState("");
  const { found, failed } = useFound(q.trim().length > 2 ? q : null, { n: 12, kind: "" });
  const places = q.trim().length > 2 ? (found?.places ?? []) : [];
  const goalOf = (href: string) => {
    if (href.startsWith("/inquiry/")) return d.inquiries.find((x) => href === `/inquiry/${x.id}`)?.id;
    const i = href.startsWith("/atom/") ? readingOf(d, href.slice(6)) : d.readings.findIndex((r) => r.href === href);
    return i < 0 ? undefined : `read:${d.readings[i].id}`;
  };
  const lone = places[0] && !goalOf(places[0].href) ? places[0] : null;
  // Where no path leads yet, its subject is offered as far as there are readings.
  const near = lone && d.subjects.find((t) => lone.where.endsWith(t.title));
  const goals = [...new Set([...(near ? [`subject:${near.id}`] : []), ...places.flatMap((x) => goalOf(x.href) ?? [])])].slice(0, 4).flatMap((id) => offer(id) ?? []);
  return (
    <div className="aims__words">
      <p>
        <label>
          Or say in your own words what you want to understand
          <input type="search" value={q} onChange={(e) => set(e.target.value)} />
        </label>
      </p>
      <div aria-live="polite">
        {failed && <p>The search does not answer now.</p>}
        {lone && (
          <p className="why">
            Closest to it is{" "}
            <Link href={lone.href}>
              <Html of={lone.name} />
            </Link>
            . No path leads there yet.{goals.length > 0 && " This is what the search finds among the goals:"}
          </p>
        )}
        {goals.length > 0 && <Offers data={d} list={goals} go={go} />}
      </div>
    </div>
  );
}

function All({ data: d, go, offer }: { data: NextData; go: (id: string) => void; offer: (id: string) => Offer | null }) {
  const [open, set] = useState(false);
  const list = (ids: string[]) => (
    <ul className="rows">
      {ids
        .flatMap((id) => offer(id) ?? [])
        .map((o) => (
          <li key={o.id}>
            <button type="button" className="rows__let" onClick={() => go(o.id)}>
              <Html of={o.id.startsWith("subject:") ? "The whole subject" : o.title} />
            </button>{" "}
            {!o.id.startsWith("subject:") && <Html of={o.question} />} <span className="tag">{o.minutes ? long(o.minutes) : "you seem to have it"}</span>
          </li>
        ))}
    </ul>
  );
  const all = aims(d);
  return (
    <details className="next__all" onToggle={(e) => set(e.currentTarget.open)}>
      <summary>All goals: ideas, questions and whole subjects</summary>
      {open && (
        <>
          <h3>Ideas that run through several subjects</h3>
          {list(all.filter((x) => x.startsWith("idea:")))}
          {d.subjects.map((t, k) => (
            <div key={t.id}>
              <h3>{t.title}</h3>
              {list([...d.inquiries.filter((q) => d.readings.find((r) => r.inquiry === q.id)?.tree === k).map((q) => q.id), `subject:${t.id}`])}
            </div>
          ))}
        </>
      )}
    </details>
  );
}
