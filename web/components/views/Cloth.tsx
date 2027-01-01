"use client";

import Link from "next/link";
import { useEffect, useLayoutEffect, useMemo, useRef, useState, type CSSProperties } from "react";
import { VIEWS, type ClothIn } from "../../lib/views/types";
import { Close, Finder, Head, useData, Waiting } from "./parts";

const DYES = 5;
/** The width of a knot, by how many theorems it ties. */
const knot = (n: number) => Math.min(26, Math.round(5 + 4.2 * Math.log2(n + 1)));

/** Ideas of proof as threads across the subjects. */
export function Cloth() {
  const data = useData<ClothIn>("is-proved-by");
  if (!data || data === "lost")
    return (
      <aside className="view__side">
        <Head view="is-proved-by" />
        <Waiting lost={data === "lost"} />
      </aside>
    );
  return <Woven data={data} />;
}

function Woven({ data }: { data: ClothIn }) {
  const { subjects, statements, ideas } = data;
  const [at, setAt] = useState<number | null>(null);
  const [only, setOnly] = useState<number | null>(null);
  const [typed, setTyped] = useState("");
  const loom = useRef<HTMLDivElement>(null);
  const side = useRef<HTMLElement>(null);
  /** The subjects that the most ideas reach come first. */
  const columns = useMemo(() => {
    const reached = subjects.map((_, s) => ideas.filter((x) => x.by.some(([k]) => k === s)).length);
    return subjects.map((_, s) => s).filter((s) => reached[s]).sort((a, b) => reached[b] - reached[a]);
  }, [subjects, ideas]);

  useEffect(() => {
    const q = new URLSearchParams(window.location.search);
    const i = ideas.findIndex((x) => x.id === q.get("at"));
    const s = subjects.findIndex((x) => x.id === q.get("in"));
    if (i >= 0) setAt(i);
    if (s >= 0) setOnly(s);
  }, [ideas, subjects]);
  const keep = (i: number | null, s: number | null) => {
    setAt(i);
    setOnly(s);
    const q = new URLSearchParams({ ...(i !== null && { at: ideas[i].id }), ...(s !== null && { in: subjects[s].id }) }).toString();
    window.history.replaceState(window.history.state, "", window.location.pathname + (q && `?${q}`));
  };
  const pick = (i: number | null) => {
    setTyped("");
    // A thread that the chosen subject hides comes back.
    keep(i, i !== null && only !== null && !ideas[i].by.some(([s]) => s === only) ? null : only);
  };
  useEffect(() => {
    side.current?.scrollTo(0, 0);
    if (at !== null) loom.current?.querySelector(`[data-idea="${at}"]`)?.scrollIntoView({ block: "nearest" });
  }, [at]);
  // Before the page is painted, so that Escape works from the first moment that there is something to let go of.
  useLayoutEffect(() => {
    const key = (e: KeyboardEvent) => {
      if (e.key !== "Escape" || document.querySelector("dialog[open], .going-veil, .sheet-veil")) return;
      if (typed) setTyped("");
      else keep(null, only);
    };
    window.addEventListener("keydown", key);
    return () => window.removeEventListener("keydown", key);
  });

  const x = at === null ? null : ideas[at];
  return (
    <>
      <div ref={loom} className="loom">
        <table>
          <caption className="sr">Ideas of proof, and how many theorems each proves in each subject</caption>
          <thead>
            <tr>
              <td />
              {columns.map((s) => (
                <th key={s} scope="col">
                  <button type="button" aria-pressed={s === only} onClick={() => keep(at, s === only ? null : s)}>
                    {subjects[s].title}
                  </button>
                </th>
              ))}
            </tr>
          </thead>
          <tbody>
            {ideas.map((idea, i) => {
              const by = new Map(idea.by.map(([s, l]) => [s, l.length]));
              if (only !== null && !by.has(only)) return null;
              const reached = columns.flatMap((s, k) => (by.has(s) ? [k] : []));
              return (
                <tr key={idea.id} data-idea={i} data-dye={i % DYES} data-on={i === at || undefined}>
                  <th scope="row">
                    <button type="button" onClick={() => pick(i === at ? null : i)}>
                      {idea.title}
                    </button>
                  </th>
                  {columns.map((s, k) => {
                    const n = by.get(s);
                    return (
                      <td key={s} data-thread={(k >= reached[0] && k <= reached[reached.length - 1]) || undefined} title={n ? `${subjects[s].title}: ${n}` : undefined}>
                        {n && (
                          <i style={{ "--knot": `${knot(n)}px` } as CSSProperties}>
                            <span className="sr">{n}</span>
                          </i>
                        )}
                      </td>
                    );
                  })}
                </tr>
              );
            })}
          </tbody>
        </table>
      </div>
      <aside ref={side} className="view__side" aria-label="What is chosen">
        <Head view="is-proved-by" />
        <Finder label={VIEWS["is-proved-by"].find} titles={ideas.map((i) => i.title)} typed={typed} setTyped={setTyped} onPick={pick}>
          {x && (
            <div className="view__said" key={at}>
              <Close onClick={() => pick(null)} />
              <h2>{x.title}</h2>
              <p>{x.gist}</p>
              <p className="view__row">
                <Link href={x.href} prefetch={false}>
                  Read it
                </Link>
              </p>
              {x.by.map(([s, all]) => (
                <section key={s}>
                  <h3>{subjects[s].title}</h3>
                  <Proved of={all.slice(0, 6)} statements={statements} />
                  {all.length > 6 && (
                    <details>
                      <summary>The other {all.length - 6}</summary>
                      <Proved of={all.slice(6)} statements={statements} />
                    </details>
                  )}
                </section>
              ))}
            </div>
          )}
        </Finder>
      </aside>
    </>
  );
}

const Proved = ({ of, statements }: { of: number[]; statements: ClothIn["statements"] }) => (
  <ul>
    {of.map((i) => (
      <li key={i}>
        <Link href={`/atom/${statements[i].id}`} prefetch={false}>
          {statements[i].title}
        </Link>
      </li>
    ))}
  </ul>
);
