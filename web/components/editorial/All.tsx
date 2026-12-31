"use client";

import { useCallback, useEffect, useState, type FormEvent } from "react";
import { handing, type Comment } from "../../lib/editorial";
import { Closed, handed, load, settle } from "../../lib/editorialClient";
import { Words } from "./Words";
import css from "./all.module.css";

const day = (at: string) => new Date(at).toLocaleDateString("en-GB", { day: "numeric", month: "long" });

/** Every comment of every editor, page by page, and the way to Claude. */
export function All() {
  const [got, set] = useState<{ keeper: boolean; comments: Comment[] } | null>(null);
  const [told, tell] = useState("");
  const [settled, show] = useState(false);
  const fetchAll = useCallback(async () => {
    try {
      const all = await load();
      if (all) set(all);
      else tell("Only editors can read this. Sign in first.");
    } catch {
      tell("The comments could not be fetched. Load the page again.");
    }
  }, []);
  useEffect(() => void fetchAll(), [fetchAll]);
  const act = async (f: () => Promise<void>, done = "") => {
    try {
      await f();
      tell(done);
      await fetchAll();
    } catch (e) {
      if (e instanceof Closed && e.stale) await fetchAll();
      tell(e instanceof Error ? e.message : "That did not work.");
    }
  };
  if (!got) return <p role="status">{told}</p>;
  const waiting = got.comments.filter((c) => !c.settled);
  const fresh = waiting.filter((c) => !c.handed);
  const shown = settled ? got.comments.filter((c) => c.settled) : waiting;
  const copy = (some: Comment[]) =>
    act(async () => {
      await navigator.clipboard.writeText(handing(some)).catch(() => Promise.reject(new Error("The browser did not allow copying.")));
      await handed(some);
    }, `Copied: ${some.length} ${some.length === 1 ? "comment" : "comments"}. Paste them to Claude.`);
  return (
    <>
      <p className="acts">
        <button type="button" className="btn btn--primary" disabled={!fresh.length} onClick={() => void copy(fresh)}>
          Copy {fresh.length || "nothing"} new for Claude
        </button>
        {waiting.length > fresh.length && (
          <button type="button" className="btn" onClick={() => void copy(waiting)}>
            Copy all {waiting.length} open
          </button>
        )}
        <button type="button" className="btn" aria-pressed={settled} onClick={() => show(!settled)}>
          {settled ? "Show the open ones" : `Show the settled ones (${got.comments.length - waiting.length})`}
        </button>
      </p>
      <p role="status">{told}</p>
      {!shown.length && <p>{settled ? "Nothing is settled yet." : "Nothing is open."}</p>}
      {[...Map.groupBy(shown, (c) => c.page)].map(([page, some]) => (
        <section key={page} className={css.page}>
          <h2>
            <a href={page}>{some[0].title || page}</a>
          </h2>
          {some.map((c) => (
            <article key={c.id}>
              {c.spot?.quote && (
                <blockquote>
                  <Words of={c.spot.quote} />
                </blockquote>
              )}
              <Words of={c.words} />
              {c.reply && (
                <div className={css.reply}>
                  {!c.replied && !c.settled && <p>Claude, before the last change:</p>}
                  <Words of={c.reply} />
                </div>
              )}
              <p className={css.foot}>
                <span>
                  {c.by || "An editor whose account is gone"}, {day(c.at)}
                  {c.handed && !c.settled && (c.replied ? ". Claude waits for an answer" : ". Claude has it")}
                </span>
                <button type="button" onClick={() => void act(() => settle(c, !c.settled))}>
                  {c.settled ? "Open again" : "Settled"}
                </button>
              </p>
            </article>
          ))}
        </section>
      ))}
      {got.keeper && <Editors />}
    </>
  );
}

/** Only for those named in the setting EDITORS. */
function Editors() {
  const [who, set] = useState<{ named: string[]; tagged: string[] } | null>(null);
  const [email, setEmail] = useState("");
  const [told, tell] = useState("");
  const look = useCallback(async () => {
    const r = await fetch("/api/editorial/editors").catch(() => null);
    if (r?.ok) set((await r.json()) as { named: string[]; tagged: string[] });
  }, []);
  useEffect(() => void look(), [look]);
  const act = async (r: Promise<Response>) => {
    const ok = (await r.catch(() => null))?.ok;
    tell(ok ? "" : "That did not work. Try again.");
    if (ok) setEmail("");
    await look();
  };
  const add = (e: FormEvent) => {
    e.preventDefault();
    void act(fetch("/api/editorial/editors", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ email }) }));
  };
  if (!who) return null;
  return (
    <section className={css.page}>
      <h2>Editors</h2>
      <ul>
        {who.named.map((e) => (
          <li key={e}>{e}, named in the settings of the site</li>
        ))}
        {who.tagged.map((e) => (
          <li key={e} className={css.foot}>
            <span>{e}</span>
            <button type="button" onClick={() => void act(fetch(`/api/editorial/editors?email=${encodeURIComponent(e)}`, { method: "DELETE" }))}>
              No longer an editor
            </button>
          </li>
        ))}
      </ul>
      <form onSubmit={add}>
        <label htmlFor="editor">Tag another editor by email address</label>
        <p className="acts">
          <input id="editor" className="input" type="email" required value={email} onChange={(e) => setEmail(e.target.value)} />
          <button className="btn">Tag</button>
        </p>
      </form>
      <p role="status">{told}</p>
    </section>
  );
}
