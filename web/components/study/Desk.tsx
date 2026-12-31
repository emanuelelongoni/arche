"use client";

import Link from "next/link";
import { useRouter } from "next/navigation";
import { useState, type ReactNode } from "react";
import { Before, Standing } from "../account/Standing";
import { Copy } from "./Copy";
import { blank, isEmpty, newId, remove, save, useAll, type Mark, type Paper } from "../../lib/study/store";
import { wordsToHtml } from "../../lib/study/words";
import { isWritten } from "../../lib/study/backup";
import { hrefOf, placesOf } from "./Board";
import { Thumb } from "./Card";
import { HandView } from "./Pad";

const when = (t: number) => new Date(t).toLocaleDateString("en-GB", { day: "numeric", month: "long" });

function Boards({ of, papers }: { of: Paper[]; papers: Paper[] }) {
  const [asked, setAsked] = useState<string | null>(null);
  return (
    <ul className="boards">
      {of.map((b) => {
        const from = placesOf(b.id, papers).filter((f) => f.paper.id !== b.parent);
        const inside = papers.filter((p) => p.parent === b.id);
        return (
          <li key={b.id}>
            <Link href={hrefOf(b.id)} className="boards__face">
              <Thumb paper={b} />
              <span>{b.title || "Whiteboard"}</span>
            </Link>
            {from.map((f, i) => (
              <p key={i} className="boards__from">
                Beside <Link href={hrefOf(f.paper.id)}>{f.paper.title}</Link>
                {f.quote && <q>{f.quote}</q>}
              </p>
            ))}
            <p className="boards__acts">
              <time>{when(b.changed)}</time>
              {asked === b.id ? (
                <>
                  <button type="button" onClick={() => void remove(b.id)}>
                    Throw away for good
                  </button>
                  <button type="button" onClick={() => setAsked(null)}>
                    Keep
                  </button>
                </>
              ) : (
                <button type="button" onClick={() => setAsked(b.id)}>
                  Throw away
                </button>
              )}
            </p>
            {inside.length > 0 && <Boards of={inside} papers={papers} />}
          </li>
        );
      })}
    </ul>
  );
}

/** The highlights and comments on one page, also those whose words are no longer there. */
function Remarks({ of, onRemove }: { of: Mark[]; onRemove: (id: string) => void }) {
  const [every, setEvery] = useState(false);
  const [asked, setAsked] = useState<string | null>(null);
  const shown = every ? of : of.slice(0, 4);
  return (
    <ul className="remarks">
      {shown.map((m) => (
        <li key={m.id}>
          {m.anchor && <blockquote dangerouslySetInnerHTML={{ __html: wordsToHtml(m.anchor.quote) }} />}
          {m.source.trim() && <div dangerouslySetInnerHTML={{ __html: wordsToHtml(m.source) }} />}
          {m.hand && <HandView hand={m.hand} />}
          <p className="remarks__acts">
            {asked === m.id ? (
              <>
                <button type="button" className="rows__let" onClick={() => onRemove(m.id)}>
                  Remove for good
                </button>
                <button type="button" className="rows__let" onClick={() => setAsked(null)}>
                  Keep
                </button>
              </>
            ) : (
              <button type="button" className="rows__let" aria-label={`Remove the ${isWritten(m) ? "comment" : "highlight"}${m.anchor ? ` on “${m.anchor.quote.slice(0, 60)}”` : ""}`} onClick={() => setAsked(m.id)}>
                Remove
              </button>
            )}
          </p>
        </li>
      ))}
      {of.length > shown.length && (
        <li>
          <button type="button" className="rows__let" onClick={() => setEvery(true)}>
            {of.length - shown.length} more
          </button>
        </li>
      )}
    </ul>
  );
}

/** Everything the reader has made or kept. */
export function Desk({ children }: { children?: ReactNode }) {
  const papers = useAll();
  const router = useRouter();
  if (!papers) return null;
  const known = new Set(papers.map((p) => p.id));
  const boards = papers.filter((p) => p.id.startsWith("board:") && (!p.parent || !known.has(p.parent)));
  const pages = papers.filter((p) => p.id.startsWith("page:") && !isEmpty(p));
  const kept = papers.filter((p) => p.id.startsWith("kept:"));
  const answers = papers.filter((p) => p.id.startsWith("answer:") && !isEmpty(p));
  const make = async () => {
    const id = newId();
    await save(blank(`board:${id}`, "Whiteboard"));
    router.push(`/board/${id}`);
  };
  return (
    <div className="desk">
      <Standing link />
      <Before />
      {children}
      <section>
        <h2 className="t-h2">Whiteboards</h2>
        <button type="button" className="btn" onClick={() => void make()}>
          New whiteboard
        </button>
        {boards.length > 0 && <Boards of={boards} papers={papers} />}
      </section>
      {kept.length > 0 && (
        <section>
          <h2 className="t-h2">Kept</h2>
          <ul className="rows">
            {kept.map((p) => (
              <li key={p.id}>
                <Link href={hrefOf(p.id)}>{p.title}</Link>
                <span className="tag">{p.kind}</span>
                <button type="button" className="rows__let" onClick={() => void remove(p.id)}>
                  Let go
                </button>
              </li>
            ))}
          </ul>
        </section>
      )}
      {pages.length > 0 && (
        <section>
          <h2 className="t-h2">Pages you have written on</h2>
          <ul className="rows">
            {pages.map((p) => {
              const quotes = [...new Set([...p.strokes, ...p.things.filter((t) => t.type !== "mark")].map((x) => x.quote).filter(Boolean))].slice(0, 3);
              const marks = p.things.filter((t): t is Mark => t.type === "mark");
              return (
                <li key={p.id}>
                  <Link href={hrefOf(p.id)}>{p.title}</Link>
                  <time>{when(p.changed)}</time>
                  {quotes.length > 0 && p.id !== "page:/" && (
                    <small>
                      Beside{" "}
                      {quotes.map((q, i) => (
                        <q key={i}>{q}</q>
                      ))}
                    </small>
                  )}
                  {marks.length > 0 && <Remarks of={marks} onRemove={(id) => void save({ ...p, things: p.things.filter((t) => t.id !== id) })} />}
                </li>
              );
            })}
          </ul>
        </section>
      )}
      {answers.length > 0 && (
        <section>
          <h2 className="t-h2">Your solutions and answers</h2>
          <ul className="solutions">
            {answers.map((p) => (
              <li key={p.id}>
                <Link href={p.ask?.page ?? `/atom/${p.id.slice(7)}`}>{p.title}</Link>
                {p.ask?.question && <div dangerouslySetInnerHTML={{ __html: wordsToHtml(p.ask.question) }} />}
                {p.answer?.source.trim() && <div dangerouslySetInnerHTML={{ __html: wordsToHtml(p.answer.source) }} />}
                {p.answer?.hand && <HandView hand={p.answer.hand} />}
              </li>
            ))}
          </ul>
        </section>
      )}
      {!boards.length && !kept.length && !pages.length && !answers.length && <p className="quiet">Whatever you write on a page, and every whiteboard and reading you keep, will be here.</p>}
      <Copy papers={papers} />
      <p className="quiet">
        Pages you have opened stay on this device: <Link href="/offline">what can be read without a connection</Link>.
      </p>
    </div>
  );
}
