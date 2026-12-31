"use client";

import { usePathname } from "next/navigation";
import { useCallback, useEffect, useLayoutEffect, useRef, useState, type KeyboardEvent as Key } from "react";
import { anchorAt, anchorOf, find, part, type Anchor, type Flat } from "../../lib/anchor";
import type { Comment, Spot } from "../../lib/editorial";
import { Closed, drop, keep, load, settle } from "../../lib/editorialClient";
import { reader } from "../../lib/study/reader";
import { titleOf } from "../../lib/study/space";
import { tools } from "../../lib/study/tool";
import { Words } from "./Words";
import css from "./bar.module.css";

type Draft = { id: string; page: string; title: string; spot: Spot | null; words: string; old?: boolean; reply?: string | null };
type Box = { left: number; top: number; width: number; height: number };

const clip = (s: string, most: number) => (s.length > most ? `${s.slice(0, most).trimEnd()}…` : s);
const boxOf = (x: Range | Element): Box => {
  const { left, top, width, height } = x.getBoundingClientRect();
  return { left, top, width, height };
};
const elementOf = (x: Range | Element) => (x instanceof Range ? (x.startContainer instanceof Element ? x.startContainer : x.startContainer.parentElement) : x);
/** The part under a point, the smallest that one would speak of. */
const partAt = (x: number, y: number) => {
  const under = document.elementsFromPoint(x, y).find((e) => !e.closest("[data-study]"));
  return under ? part(under) : null;
};
function spotOf(a: Anchor, from: Element | null): Spot {
  // An atom may lie open beside the text. Then the comment is about the atom.
  const sheet = from?.closest(".sheet")?.querySelector<HTMLAnchorElement>('a[data-leave][href^="/atom/"]');
  return { kind: a.kind, quote: clip(a.quote, 7900), before: a.before, after: a.after, way: a.way.length > 1500 ? "" : a.way, heading: a.heading && clip(a.heading, 390), address: (location.pathname + location.search + location.hash).slice(0, 1000), within: sheet?.getAttribute("href")!.slice("/atom/".length) ?? null };
}

/** What was written and not kept yet, each comment under its own id, the last touched last. It goes with the window. */
const drafts = {
  key: (page: string) => `arche-editorial.${reader?.id}.${page}`,
  all(page: string): Draft[] {
    try {
      return JSON.parse(sessionStorage.getItem(this.key(page)) ?? "[]") as Draft[];
    } catch {
      return [];
    }
  },
  /** Keeps it, or with null takes it away. */
  set(page: string, id: string, d: Draft | null) {
    const rest = this.all(page).filter((x) => x.id !== id);
    if (d?.words.trim()) rest.push(d);
    try {
      if (rest.length) sessionStorage.setItem(this.key(page), JSON.stringify(rest));
      else sessionStorage.removeItem(this.key(page));
    } catch {}
  },
};

export function Bar({ off }: { off: () => void }) {
  const page = usePathname();
  const root = useRef<HTMLDivElement>(null);
  const [comments, setComments] = useState<Comment[]>([]);
  const [open, setOpen] = useState(false);
  const [draft, setDraft] = useState<Draft | null>(null);
  const [pointing, point] = useState(false);
  const [chosen, choose] = useState<{ spot: Spot; at: Box } | null>(null);
  const [told, tell] = useState("");
  const [, again] = useState(0);
  const [ring, setRing] = useState<Box | null>(null);

  const fetchAll = useCallback(
    async (signal?: AbortSignal) => {
      try {
        const got = await load(page, signal);
        if (signal?.aborted) return;
        if (got) setComments(got.comments);
        // Whoever still has words here keeps the field for them.
        else if (drafts.all(page).length) tell("You are not signed in as an editor any more. What you wrote is still here.");
        else off();
      } catch {
        if (!signal?.aborted) tell("The comments could not be fetched.");
      }
    },
    [page, off],
  );
  useEffect(() => {
    const gone = new AbortController();
    setComments([]);
    setOpen(false);
    point(false);
    choose(null);
    setDraft(drafts.all(page).at(-1) ?? null);
    void fetchAll(gone.signal);
    return () => gone.abort();
  }, [page, fetchAll]);

  useEffect(() => {
    if (!told) return;
    const t = setTimeout(() => tell(""), 5000);
    return () => clearTimeout(t);
  }, [told]);

  // Sheets lie in the browser's top layer. The bar goes above whichever was opened last, so that one can comment there too.
  useLayoutEffect(() => {
    const me = root.current;
    if (!me?.showPopover) return;
    me.showPopover();
    const raise = (e: Event) => {
      if (e.target === me || (e as ToggleEvent).newState !== "open") return;
      const at = document.activeElement;
      me.hidePopover();
      me.showPopover();
      if (at instanceof HTMLElement && at !== document.activeElement) at.focus({ preventScroll: true });
    };
    document.addEventListener("toggle", raise, true);
    return () => document.removeEventListener("toggle", raise, true);
  }, []);

  const begin = useCallback(
    (spot: Spot | null) => {
      point(false);
      setRing(null);
      choose(null);
      setOpen(false);
      setDraft({ id: crypto.randomUUID(), page, spot, words: "", title: clip(titleOf(document.querySelector("main h1")) || document.title, 490) });
    },
    [page],
  );

  // Words that are marked can be commented on at once, unless the reader's own tools are out: then the marking is theirs.
  useEffect(() => {
    let soon = 0;
    const offer = () => {
      const s = getSelection();
      if (!s || s.isCollapsed || !s.rangeCount || !s.toString().trim() || tools.get().on) return choose(null);
      const range = s.getRangeAt(0);
      const from = elementOf(range);
      if (!from || from.closest("[data-study], textarea, input, [contenteditable=true]")) return choose(null);
      const anchor = anchorOf(range);
      choose(anchor && { spot: spotOf(anchor, from), at: boxOf(range) });
    };
    const later = () => {
      clearTimeout(soon);
      soon = window.setTimeout(offer, 250);
    };
    // The offer stands beside the words; once they move it would stand beside others.
    const scrolled = () => choose((c) => (c ? (later(), null) : c));
    document.addEventListener("selectionchange", later);
    addEventListener("scroll", scrolled, { passive: true, capture: true });
    return () => {
      clearTimeout(soon);
      document.removeEventListener("selectionchange", later);
      removeEventListener("scroll", scrolled, true);
    };
  }, []);

  const comment = useCallback(() => (draft ? undefined : chosen ? begin(chosen.spot) : (setOpen(false), point((p) => !p))), [draft, chosen, begin]);
  useEffect(() => {
    const key = (e: KeyboardEvent) => {
      if (e.key === "Escape" && pointing) {
        e.preventDefault();
        e.stopPropagation();
        point(false);
        setRing(null);
      }
      if (e.code !== "KeyC" || !e.altKey || e.metaKey || e.ctrlKey || (document.activeElement as HTMLElement | null)?.matches("textarea, input, select, math-field, [contenteditable=true]")) return;
      e.preventDefault();
      comment();
    };
    addEventListener("keydown", key, true);
    return () => removeEventListener("keydown", key, true);
  }, [pointing, comment]);

  const act = async (f: () => Promise<void>) => {
    try {
      await f();
      await fetchAll();
      return true;
    } catch (e) {
      if (e instanceof Closed && e.stale) await fetchAll();
      tell(e instanceof Error ? e.message : "That did not work.");
      return false;
    }
  };
  const go = (spot: Spot) => {
    const at = find(spot);
    if (!at) return tell(spot.within ? "This is about an entry that was open beside the page. Open it from the text." : "That part is not on the page any more.");
    elementOf(at)?.scrollIntoView({ block: "center" });
    requestAnimationFrame(() => setRing(boxOf(at)));
    setTimeout(() => setRing(null), 1600);
  };

  // Written and not kept: shown in the list, so that nothing is lost by looking at something else.
  const unfinished = draft ? [] : drafts.all(page);
  const discard = (id: string) => {
    drafts.set(page, id, null);
    setDraft(null);
    again((n) => n + 1);
  };
  const waiting = comments.filter((c) => !c.settled).length;
  return (
    <>
      <Pins comments={comments} press={() => (setDraft(null), setOpen(true))} />
      <div ref={root} popover="manual" data-study="" className={css.over}>
        {pointing && <Pointer ring={setRing} pick={begin} />}
        {ring && <div className={css.ring} style={{ left: ring.left - 6, top: ring.top - 6, width: ring.width + 12, height: ring.height + 12 }} />}
        {chosen && !draft && !pointing && (
          <button
            type="button"
            className={css.chip}
            style={{ left: Math.min(Math.max(chosen.at.left + chosen.at.width / 2, 70), innerWidth - 70), top: Math.max(8, Math.min(chosen.at.top + chosen.at.height + 10, innerHeight - 120)) }}
            onPointerDown={(e) => (e.preventDefault(), begin(chosen.spot))}
            onClick={() => begin(chosen.spot)}
          >
            Comment
          </button>
        )}
        {draft ? (
          <Composer
            key={draft.id}
            draft={draft}
            leave={() => (setDraft(null), setOpen(drafts.all(page).length > 0))}
            discard={() => discard(draft.id)}
            kept={async (words) => {
              if (await act(() => keep({ id: draft.id, page: draft.page, title: draft.title, spot: draft.spot, words }))) {
                drafts.set(page, draft.id, null);
                setDraft(null);
                setOpen(true);
                return true;
              }
              return false;
            }}
          />
        ) : (
          open && (
            <section className={css.panel} aria-label="Editors' comments on this page">
              <header>
                <h2>Comments</h2>
                <button type="button" className={css.plain} onClick={() => setOpen(false)}>
                  Close
                </button>
              </header>
              <p className={css.small}>All editors see these.</p>
              {!comments.length && !unfinished.length && <p>There is none on this page yet.</p>}
              {unfinished.map((d) => (
                <article key={d.id} className={css.one}>
                  <Words of={clip(d.words, 300)} />
                  <p className={css.acts}>
                    <button type="button" className={css.plain} onClick={() => setDraft(d)}>
                      Go on writing
                    </button>
                    <button type="button" className={css.plain} onClick={() => discard(d.id)}>
                      Discard
                    </button>
                    <span className={css.small}>Not kept yet</span>
                  </p>
                </article>
              ))}
              {comments.map((c) => (
                <article key={c.id} className={c.settled ? css.settled : css.one}>
                  {c.spot && (
                    <button type="button" className={css.spot} title="Show it on the page" onClick={() => go(c.spot!)}>
                      <About spot={c.spot} />
                    </button>
                  )}
                  <Words of={c.words} />
                  {!c.mine && <p className={css.small}>{c.by || "An editor whose account is gone"}</p>}
                  {c.reply && (
                    <div className={css.reply}>
                      {!c.replied && !c.settled && <p className={css.small}>Claude, before the last change:</p>}
                      <Words of={c.reply} />
                    </div>
                  )}
                  <p className={css.acts}>
                    {c.mine && (
                      <>
                        <button type="button" className={css.plain} onClick={() => setDraft({ ...(drafts.all(page).find((d) => d.id === c.id) ?? c), reply: c.reply, old: true })}>
                          {c.replied && !c.settled ? "Answer" : "Edit"}
                        </button>
                        <button type="button" className={css.plain} onClick={() => void act(() => drop(c.id))}>
                          Delete
                        </button>
                      </>
                    )}
                    <button type="button" className={css.plain} onClick={() => void act(() => settle(c, !c.settled))}>
                      {c.settled ? "Open again" : "Settled"}
                    </button>
                    {c.handed && !c.settled && <span className={css.small}>{c.replied ? "Claude waits for your answer" : "Claude has it"}</span>}
                  </p>
                </article>
              ))}
              <p className={css.last}>
                <a href="/editorial">All comments</a>
              </p>
            </section>
          )
        )}
        <p role="status" className={told ? css.told : css.hidden}>
          {told}
        </p>
        <div className={css.bar} role="toolbar" aria-label="Comment as editor">
          <button type="button" aria-pressed={pointing} title="Comment as editor (⌥C)" aria-label="Comment as editor" onClick={comment}>
            <svg viewBox="0 0 24 24" width="21" height="21" aria-hidden="true">
              <path d="M5 5.5h14v10h-7.5L7.5 19v-3.5H5zM12 8v5M9.5 10.5h5" />
            </svg>
          </button>
          {comments.length + unfinished.length > 0 && (
            <button type="button" aria-expanded={open} title="Comments on this page" aria-label={`Comments, ${waiting} open`} onClick={() => (setDraft(null), setOpen(!open))}>
              <i>{waiting || (unfinished.length ? "…" : "✓")}</i>
            </button>
          )}
        </div>
      </div>
    </>
  );
}

const About = ({ spot }: { spot: Spot }) => (
  <>
    {spot.kind}
    {spot.quote && <>: “<Words of={clip(spot.quote, 160)} inline />”</>}
  </>
);

function Composer({ draft, leave, discard, kept }: { draft: Draft; leave: () => void; discard: () => void; kept: (words: string) => Promise<boolean> }) {
  const [words, set] = useState(draft.words);
  const [busy, setBusy] = useState(false);
  const field = useRef<HTMLTextAreaElement>(null);
  useEffect(() => field.current?.focus({ preventScroll: true }), []);
  const send = async () => {
    if (busy || !words.trim()) return;
    setBusy(true);
    if (!(await kept(words))) setBusy(false);
  };
  const key = (e: Key) => {
    // The page's own keys are not meant while somebody writes.
    e.stopPropagation();
    if (e.key === "Enter" && (e.metaKey || e.ctrlKey)) void send();
    if (e.key === "Escape") leave();
  };
  return (
    <section className={css.panel} aria-label="A comment">
      <header>
        <h2>{draft.old ? "Change the comment" : "A comment"}</h2>
      </header>
      <p className={css.spot}>{draft.spot ? <About spot={draft.spot} /> : "The whole page"}</p>
      {draft.reply && <div className={css.reply}><Words of={draft.reply} /></div>}
      <textarea ref={field} value={words} readOnly={busy} maxLength={10_000} placeholder="What should change?" aria-label="Your comment" onKeyDown={key} onChange={(e) => (set(e.target.value), drafts.set(draft.page, draft.id, { ...draft, words: e.target.value }))} />
      <p className={css.acts}>
        <button type="button" className={css.go} disabled={busy || !words.trim()} title="⌘ Enter" onClick={() => void send()}>
          Keep
        </button>
        <button type="button" className={css.plain} onClick={discard}>
          {draft.old ? "Leave as it was" : "Discard"}
        </button>
        <span className={css.small}>All editors see it.</span>
      </p>
    </section>
  );
}

/** The part under the pointer is ringed, and a press opens a comment on it. */
function Pointer({ ring, pick }: { ring: (b: Box | null) => void; pick: (spot: Spot | null) => void }) {
  const last = useRef<Element | null>(null);
  const frame = useRef(0);
  useEffect(() => () => cancelAnimationFrame(frame.current), []);
  const over = (x: number, y: number) => {
    const el = partAt(x, y);
    if (el === last.current) return;
    last.current = el;
    ring(el && boxOf(el));
  };
  return (
    <div
      className={css.cover}
      onPointerMove={(e) => {
        const { clientX, clientY } = e;
        cancelAnimationFrame(frame.current);
        frame.current = requestAnimationFrame(() => over(clientX, clientY));
      }}
      onClick={(e) => {
        const el = partAt(e.clientX, e.clientY);
        pick(el && spotOf(anchorAt(el), el));
      }}
    >
      <p>Press what you mean. Beside the text: the whole page.</p>
    </div>
  );
}

/** Where the comments are, in the margin. They lie on the page and move with it, so scrolling costs nothing. */
function Pins({ comments, press }: { comments: Comment[]; press: () => void }) {
  const box = useRef<HTMLDivElement>(null);
  useLayoutEffect(() => {
    const host = box.current;
    if (!host || !comments.some((c) => c.spot)) return;
    const found = new Map<Element, Range | Element | null>();
    let frame = 0;
    let read = new Map<Element, Flat>();
    const place = () => {
      frame = 0;
      const pins = [...host.children] as HTMLElement[];
      // On a long page many comments take a while to find, so a few at a time.
      const start = performance.now();
      let left = false;
      const spots = pins.map((pin) => {
        const spot = comments.find((c) => c.id === pin.dataset.of)!.spot!;
        let at = found.get(pin);
        const lost = at === undefined || (at && !elementOf(at)?.isConnected);
        if (lost && performance.now() - start > 8) return (left = true), null;
        if (lost) found.set(pin, (at = find(spot, document.body, read)));
        return at && boxOf(at);
      });
      if (left) soon();
      else read = new Map();
      const [from, wide] = [host.getBoundingClientRect(), document.documentElement.clientWidth];
      // Read first, then written, so that the page is placed once and not once for each pin.
      pins.forEach((pin, i) => {
        const b = spots[i];
        pin.hidden = !b || !b.height;
        if (b) pin.style.transform = `translate(${Math.max(2, Math.min(b.left - 34, wide - 30)) - from.left}px, ${b.top - from.top}px)`;
      });
    };
    const soon = () => (frame ||= requestAnimationFrame(place));
    // Only what scrolls within the page moves away from its pin.
    const within = (e: Event) => void (e.target !== document && soon());
    const sizes = new ResizeObserver(soon);
    sizes.observe(document.body);
    document.addEventListener("scroll", within, { passive: true, capture: true });
    return () => {
      cancelAnimationFrame(frame);
      sizes.disconnect();
      document.removeEventListener("scroll", within, true);
    };
  }, [comments]);
  return (
    <div ref={box} data-study="" className={css.pins}>
      {comments.map((c, i) =>
        c.spot ? (
          <button key={c.id} type="button" hidden data-of={c.id} data-settled={c.settled ? "" : undefined} aria-label={`Editors' comment ${i + 1}`} title={clip(c.words, 120)} onClick={press}>
            {i + 1}
          </button>
        ) : null,
      )}
    </div>
  );
}
