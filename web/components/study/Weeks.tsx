"use client";

import Link from "next/link";
import type { Kind, NextData, Said } from "../../lib/study/next";
import { aim, long } from "../../lib/study/path";
import type { Part, Progress } from "../../lib/study/stretch";
import { EVERYTHING } from "../../lib/study/way";

const Html = ({ of }: { of: string }) => <span dangerouslySetInnerHTML={{ __html: of }} />;
const STATE = { done: "done", now: "next", again: "read, and worth another look", off: "put off", open: "still to come" };
const role = (kind: Kind, subject: string, first: boolean): string =>
  ({ way: first ? "First" : "Then", main: `Mainly, in ${subject}`, deeper: `Further on from there, in ${subject}`, near: `Close to it, in ${subject}`, far: `Far from it, in ${subject}` })[kind];
const count = (p: Part) => p.read.filter((r) => r.state === "done").length;

/** What the next weeks are for, part by part, with what is done and what is left; and how far one is in the whole. */
export function Weeks({ data: d, progress: p, said: s, short, check, known, swap, next, whole }: { data: NextData; progress: Progress; said: Said; /** Without the lists, on the front page. */ short?: boolean; check?: { readings: number; at: number } | null; known?: (id: string) => void; swap?: (ids: string[]) => void; /** Lays out the next weeks. */ next?: () => void; whole?: () => void }) {
  const to = aim(d, s.goal);
  const subject = (part: Part) => d.subjects[d.readings[part.read[0].of].tree].title.toLowerCase();
  const fresh = d.subjects.filter((t) => s.fresh?.[t.id]);
  // Whatever one has begun, or works at in these weeks.
  const here = (w: Progress["whole"][number]) => w.had > 0 || p.parts.some((x) => x.read.some((r) => d.readings[r.of].tree === w.tree));
  const Title = short ? "h3" : "h2";
  const Name = short ? "h4" : "h3";
  const [had, all] = p.whole.reduce(([x, y], w) => [x + w.had, y + w.all], [0, 0]);
  return (
    <section className="weeks" aria-label="Your goal for the next weeks">
      <Title className={short ? undefined : "t-h2"}>{p.reached ? "You have done what these weeks were for" : "Your goal for the next weeks"}</Title>
      <p>
        {p.done} of {p.all} readings done.{!p.reached && p.minutes > 0 && ` What is left takes ${long(p.minutes)}.`}
      </p>
      {p.reached && next && (
        <p className="next__acts">
          <button type="button" className="btn" onClick={next}>
            What comes now?
          </button>
        </p>
      )}
      <ol className="weeks__parts">
        {p.parts.map((x, k) => {
          const q = d.inquiries.find((q) => q.id === x.inquiry);
          return (
            <li key={`${x.inquiry} ${k}`} data-kind={x.kind} data-done={count(x) === x.read.length || undefined}>
              <small>{role(x.kind, subject(x), k === 0)}</small>
              <Name>
                <Html of={q?.title ?? d.readings[x.read[0].of].title} />
              </Name>
              {!short && q && q.question !== q.title && (
                <p>
                  <Html of={q.question} />
                </p>
              )}
              <ol className="weeks__steps" aria-label={`${count(x)} of ${x.read.length} readings done`}>
                {x.read.map((r) => (
                  <li key={r.of} data-state={r.state}>
                    <Link href={d.readings[r.of].href} prefetch={false} title={d.readings[r.of].plain}>
                      <span className="sr">
                        {d.readings[r.of].plain}, {STATE[r.state]}
                      </span>
                    </Link>
                  </li>
                ))}
              </ol>
              {!short && (
                <details>
                  <summary>
                    {count(x)} of {x.read.length} done
                  </summary>
                  <ul className="rows">
                    {x.read.map((r) => (
                      <li key={r.of} data-state={r.state === "done" ? "have" : "open"}>
                        <Link href={d.readings[r.of].href}>
                          <Html of={d.readings[r.of].title} />
                        </Link>{" "}
                        <span className="tag">{STATE[r.state]}</span>{" "}
                        {r.state !== "done" && (
                          <button type="button" className="rows__let" onClick={() => known?.(d.readings[r.of].id)}>
                            I know this
                          </button>
                        )}
                      </li>
                    ))}
                  </ul>
                  {x.kind !== "way" && count(x) < x.read.length && (
                    <p className="next__acts">
                      <button type="button" className="rows__let" onClick={() => swap?.(x.read.filter((r) => r.state !== "done").map((r) => d.readings[r.of].id))}>
                        Something else in its place
                      </button>
                    </p>
                  )}
                </details>
              )}
            </li>
          );
        })}
      </ol>
      <div className="weeks__whole">
        <p>
          {to && s.goal !== EVERYTHING ? (
            <>
              On the way to “<Html of={to.title} />”
            </>
          ) : s.focus.length ? (
            "In the subjects you chose"
          ) : (
            "Of all of Archē"
          )}{" "}
          you seem to have {had} of {all} readings.
        </p>
        {!short && <Bars data={d} of={p.whole.filter(here)} />}
        {!short && !p.whole.every(here) && (
          <details>
            <summary>The other subjects</summary>
            <Bars data={d} of={p.whole.filter((w) => !here(w))} />
          </details>
        )}
        {!short && check && !p.reached && (
          <p className="quiet">
            Some questions about where you stand come {check.readings ? `after ${check.readings === 1 ? "one more reading" : `${check.readings} more readings`}, or on ${new Date(check.at).toLocaleDateString("en-GB", { day: "numeric", month: "long" })} if that is sooner, and` : "now, and"} when this goal is reached.
          </p>
        )}
        {!short && fresh.length > 0 && whole && (
          <p>
            You study {fresh.length === d.subjects.length ? "everything" : fresh.map((t) => t.title.toLowerCase()).join(", ")} from scratch.{" "}
            <button type="button" className="rows__let" onClick={whole}>
              Count what I knew before
            </button>
          </p>
        )}
        <p>
          <Link href="/next/path">{s.goal && s.goal !== EVERYTHING ? "The whole path, and other goals" : "Choose another goal"}</Link>
        </p>
      </div>
    </section>
  );
}

const Bars = ({ data: d, of }: { data: NextData; of: Progress["whole"] }) => (
  <ul>
    {of.map((w) => (
      <li key={w.tree}>
        <span>{d.subjects[w.tree].title}</span>
        <span className="weeks__bar" aria-hidden="true">
          <i style={{ width: `${(100 * w.had) / w.all}%` }} />
        </span>
        <span>
          {w.had} of {w.all}
        </span>
      </li>
    ))}
  </ul>
);
