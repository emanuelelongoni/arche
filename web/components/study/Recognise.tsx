"use client";

import Link from "next/link";
import { useCallback, useEffect, useRef, useState } from "react";
import type { Exercise } from "../../lib/techniques";
import { Html } from "../Html";

/** The set after the one that was finished last, kept in this browser. */
const KEY = "arche.techniques.set";
const last = () => {
  try {
    return Number(localStorage.getItem(KEY)) || 0;
  } catch {
    return 0;
  }
};
const keep = (n: number) => {
  try {
    localStorage.setItem(KEY, String(n));
  } catch {
    // Without a place to keep it, the next visit begins with the first set again.
  }
};
const Words = ({ html }: { html: string }) => <span dangerouslySetInnerHTML={{ __html: html }} />;

function One({ x, onNext, end }: { x: Exercise; onNext: () => void; end: boolean }) {
  const [picked, pick] = useState<string | null>(null);
  const after = useRef<HTMLParagraphElement>(null);
  useEffect(() => {
    if (picked) after.current?.focus({ preventScroll: true });
  }, [picked]);
  const mine = x.options.find((o) => o.technique === picked);
  return (
    <article className="recognise" data-over={picked ? "" : undefined}>
      <section className="atom" data-kind="statement">
        <p className="atom__head">
          <span className="atom__kind">{x.subject}</span> <span className="atom__title">{x.title}</span>
        </p>
        <Html className="atom__body" html={x.html} />
      </section>
      {!picked && <p className="recognise__ask">What do you see?</p>}
      {picked && (
        <p className="recognise__said" ref={after} tabIndex={-1} role="status">
          {!mine ? "Here is what the proofs in the library do. Perhaps yours is another." : mine.used.length ? "A proof in the library goes this way." : "No proof in the library goes this way. That does not mean that none can."}
        </p>
      )}
      <ul className="recognise__opts">
        {x.options.map((o) =>
          picked ? (
            <li key={o.technique} data-used={o.used.length > 0} data-mine={o.technique === picked || undefined}>
              <Words html={o.cue} />
              <Link href={`/atom/${o.technique}`} prefetch={false} dangerouslySetInnerHTML={{ __html: o.name }} />
              {o.used.map((u) => (
                <p key={u.proof}>
                  {u.title && (
                    <>
                      <em>
                        <Words html={u.title} />.
                      </em>{" "}
                    </>
                  )}
                  <Words html={u.how} />
                </p>
              ))}
              {o.unlike && (
                <p>
                  Seen from “<Words html={x.options.find((y) => y.technique === x.technique)!.name} />”: <Words html={o.unlike} />
                </p>
              )}
              {o.technique === picked && <span className="sr"> (your choice)</span>}
            </li>
          ) : (
            <li key={o.technique}>
              <button type="button" onClick={() => pick(o.technique)}>
                <Words html={o.cue} />
              </button>
            </li>
          ),
        )}
        {!picked && (
          <li>
            <button type="button" onClick={() => pick("other")}>
              Something else, or nothing yet
            </button>
          </li>
        )}
      </ul>
      {picked && (
        <p className="recognise__next">
          <button type="button" onClick={onNext}>
            {end ? "Six more" : "Next theorem"}
          </button>
          <Link href={`/atom/${x.about}`} prefetch={false}>
            Read the proof
          </Link>
        </p>
      )}
    </article>
  );
}

/** Theorems before their proofs, one at a time: what would one try? Nothing is counted. */
export function Recognise({ sets }: { sets: number }) {
  const [set, setSet] = useState(0);
  const [list, setList] = useState<Exercise[] | null>(null);
  const [at, go] = useState(0);
  const [lost, setLost] = useState(false);
  const top = useRef<HTMLDivElement>(null);
  const load = useCallback((n: number) => {
    setSet(n);
    setLost(false);
    fetch(`/techniques/practice/${n}`)
      .then((r) => (r.ok ? (r.json() as Promise<Exercise[]>) : Promise.reject(new Error(String(r.status)))))
      .then((l) => {
        setList(l);
        go(0);
      })
      .catch(() => setLost(true));
  }, []);
  useEffect(() => load((last() % sets) + 1), [load, sets]);
  const next = () => {
    if (list && at + 1 < list.length) go(at + 1);
    else {
      keep(set);
      load((set % sets) + 1);
    }
    top.current?.scrollIntoView({ block: "start" });
  };
  return (
    <div ref={top} className="recognise__all">
      {lost && (
        <p className="recognise__next">
          The theorems could not be fetched.
          <button type="button" onClick={() => load(set)}>
            Try again
          </button>
        </p>
      )}
      {list && !lost && <One key={list[at].about} x={list[at]} onNext={next} end={at + 1 === list.length} />}
    </div>
  );
}
