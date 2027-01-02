"use client";

import { KINDS, type FoundPlace } from "../../lib/search/kinds";
import type { SearchJourney } from "../../app/way/resume";
import { useReference } from "./Reference";
import { memo, startTransition, type KeyboardEvent, useCallback, useEffect, useMemo, useRef, useState } from "react";
import { fold, isSmall, stem } from "../../lib/search/words";
import { flushSync } from "react-dom";
import { useFound } from "./find";
import "./search.css";

const MOST = 30;
const PLAN_KINDS = KINDS.filter((k) => ["readings", "books", "statements", "techniques"].includes(k.key));

// Keep the normal search order. In the planner, also recognise the names
// on the landscape (e.g. Groups as well as Group theory). Different links
// to one course should present one choice.
function pathsFor(journey: SearchJourney, found: FoundPlace[], query: string, kind: string) {
  const name = fold(query.trim());
  const subjects: FoundPlace[] = name.length >= 2 && (!kind || kind === "books")
    ? journey.courses.filter((p) => fold(p.title).startsWith(name)).map((p) => ({ ...p, name: "", where: "", says: "" }))
    : [];
  const seen = new Set<string>();
  return [...subjects, ...found].flatMap((p) => {
    const path = journey.path(p.href);
    if (!path || seen.has(path.preview)) return [];
    seen.add(path.preview);
    return [{ ...p, ...path }];
  }).slice(0, MOST);
}

type Shown = FoundPlace & { preview?: string; steps?: number };
/** How many answers are shown while somebody types. The others follow when the typing rests: to draw thirty takes longer than the next key. */
const FIRST = 10;

/** One answer. It is drawn again only if it says something else, and not with every letter that is typed. */
const Row = memo(function Row({ place: p, can, is, mine, toggle }: { place: Shown; can: boolean; is: boolean; mine: boolean; toggle: (p: Shown) => Promise<void> }) {
  return (
    <li>
      <a className="hit" data-leave="" href={p.preview ?? p.href}>
        {p.name ? <span className="search__name">{p.lead && <><i>{p.lead}</i> </>}<span dangerouslySetInnerHTML={{ __html: p.name }} /></span> : <span className="search__name">{p.title}</span>}
        {p.claim && <span className="search__says"><i>{p.before}</i> <span dangerouslySetInnerHTML={{ __html: p.claim }} /></span>}
        {p.says && !p.claim && !p.preview && <span className="search__says" dangerouslySetInnerHTML={{ __html: p.says }} />}
        <small>{[p.kind, p.where, p.steps && `${p.steps} ${p.steps === 1 ? "step" : "steps"}`].filter(Boolean).join(" · ")}</small>
      </a>
      {can && <button type="button" className="search__add"
        aria-label={is ? (mine ? `Remove ${p.title} from your journey` : `${p.title} is in your journey`) : `Add ${p.title} to your journey`}
        disabled={is && !mine}
        onClick={() => void toggle(p)}>{is ? "✓" : "+"}</button>}
    </li>
  );
}, (a, b) => a.can === b.can && a.is === b.is && a.mine === b.mine && a.toggle === b.toggle && (a.place === b.place || JSON.stringify(a.place) === JSON.stringify(b.place)));

/** Marks the words that were asked for, without touching the page: a browser that cannot do it shows them plain. */
function mark(list: HTMLElement | null, asked: string) {
  if (!("highlights" in CSS)) return;
  const words = new Set((fold(asked).match(/[\p{L}\p{N}]{2,}/gu) ?? []).map((w) => stem(w)).filter((w) => !isSmall(w)));
  const ranges: Range[] = [];
  const texts = list && words.size ? document.createTreeWalker(list, NodeFilter.SHOW_TEXT, (n) => (n.parentElement?.closest(".katex, small") ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_ACCEPT)) : null;
  while (texts?.nextNode()) {
    const node = texts.currentNode as Text;
    for (const m of node.data.matchAll(/[\p{L}\p{N}]{2,}/gu)) {
      const s = stem(fold(m[0]));
      if (![...words].some((w) => s === w || (w.length > 2 && s.startsWith(w)))) continue;
      const r = new Range();
      r.setStart(node, m.index);
      r.setEnd(node, m.index + m[0].length);
      ranges.push(r);
    }
  }
  CSS.highlights.set("found", new Highlight(...ranges));
}

/**
 * The search of the whole library, for the page /find and for a dialog on any page. On /find the words are kept in the
 * address, so that Back returns to them. Arrows go through the answers, and Enter opens the first.
 */
export function Search({ route, browse, close, follow }: {
  route?: string;
  browse?: (route: string) => void;
  close?: () => void;
  follow?: (words: string, kind: string) => void;
} = {}) {
  const { reference, host, backTo, journey, added, toggle, planning, notice, tell, unavailable } = useReference({ route, browse });
  const kinds = planning ? PLAN_KINDS : KINDS;
  const [searching, waiting] = useState(false);
  const dismiss = useCallback(() => {
    if (close) close();
    else if (document.referrer && new URL(document.referrer).origin === location.origin && history.length > 1) history.back();
    else location.assign("/");
  }, [close]);
  useEffect(() => {
    if (route) return;
    const escape = (e: globalThis.KeyboardEvent) => { if (e.key === "Escape" && !e.defaultPrevented) dismiss(); };
    window.addEventListener("keydown", escape);
    return () => window.removeEventListener("keydown", escape);
  }, [dismiss, route]);
  const [q, setQ] = useState<string | null>(null);
  const [kind, setKind] = useState("");
  const box = useRef<HTMLInputElement>(null);
  const list = useRef<HTMLUListElement>(null);
  /** Enter was pressed before the answer to these words was there. */
  const hurry = useRef(false);
  /** Writes the words into the address at once. A page that is being opened is lost if the address changes after the click. */
  const keepNow = useRef<(() => void) | null>(null);
  const { found, failed } = useFound(q?.trim() ? q : null, { n: MOST, kind });
  const asked = q?.trim() ?? "";
  const answer = asked ? found : null;
  const places: Shown[] = useMemo(() => {
    if (!answer) return [];
    if (!planning) return answer.places;
    return journey ? pathsFor(journey, answer.places, answer.q, answer.kind) : [];
  }, [answer, journey, planning]);
  const [drawn, draw] = useState<Shown[] | null>(null);
  // Whoever comes back to a place in the list needs all of it at once.
  const whole = drawn === places || backTo.current !== null;
  useEffect(() => {
    const rest = setTimeout(() => startTransition(() => draw(places)), 250);
    return () => clearTimeout(rest);
  }, [places]);
  const current = answer?.q === q && answer?.kind === kind && (!planning || !!journey);

  useEffect(() => {
    const at = location.pathname === "/find" ? new URLSearchParams(location.search) : null;
    const saved = history.state?.archeSearch;
    const back = !at && saved?.page === location.href ? saved : null;
    // Somebody may have typed before the page was ready to listen.
    setQ(box.current?.value || at?.get("q") || back?.words || "");
    setKind(KINDS.find((k) => k.key === (at?.get("kind") ?? back?.kind))?.key ?? "");
    backTo.current = back?.top ?? null;
    box.current?.focus({ preventScroll: true });
  }, []);
  useEffect(() => {
    if (q === null || location.pathname !== "/find") return;
    const keep = () => {
      clearTimeout(wait);
      const url = asked ? `/find?${new URLSearchParams({ q: asked, ...(kind && { kind }) })}` : "/find";
      window.history.replaceState(history.state, "", url + location.hash);
    };
    const wait = setTimeout(keep, 250);
    keepNow.current = keep;
    return () => {
      clearTimeout(wait);
      keepNow.current = null;
    };
  }, [q, asked, kind]);
  useEffect(() => {
    if (!asked || current || failed) return waiting(false);
    const handle = setTimeout(() => waiting(true), 350);
    return () => clearTimeout(handle);
  }, [asked, current, failed]);
  useEffect(() => {
    if (!current || backTo.current === null) return;
    const dialog = box.current?.closest(".going");
    if (dialog) dialog.scrollTop = backTo.current;
    backTo.current = null;
    draw(places);
  }, [current]);
  const links = () => [...(list.current?.querySelectorAll<HTMLAnchorElement>("li > a") ?? [])];
  useEffect(() => {
    mark(list.current, answer ? [answer.q, ...answer.instead.map((x) => x.taken)].join(" ") : "");
    if (!hurry.current || !current) return;
    hurry.current = false;
    links()[0]?.click();
  }, [answer, current, places, whole]);
  useEffect(() => () => mark(null, ""), []);

  const keys = (e: KeyboardEvent) => {
    if (e.nativeEvent.isComposing || e.metaKey || e.ctrlKey || e.altKey) return;
    // The arrows go through all answers, also before typing has rested.
    if (e.key === "ArrowDown" && !whole) flushSync(() => draw(places));
    const all = links();
    const here = all.indexOf(document.activeElement as HTMLAnchorElement);
    const inBox = document.activeElement === box.current;
    if (e.key === "ArrowDown" && (inBox || here >= 0) && all.length) all[Math.min(here + 1, all.length - 1)].focus();
    else if (e.key === "ArrowUp" && here >= 0) (all[here - 1] ?? box.current)?.focus();
    else if (e.key === "Enter" && inBox && asked) current ? all[0]?.click() : (hurry.current = true);
    // Typing goes on in the field, wherever one is in the list.
    else if (here >= 0 && (e.key === "Backspace" || (e.key.length === 1 && e.key !== " "))) return box.current?.focus();
    else return;
    e.preventDefault();
  };

  function message() {
    if (planning && unavailable) return "The paths could not be loaded. Try again in a moment.";
    if (failed) return "The search could not be reached. Try again in a moment.";
    if (!asked) return "";
    if (current && !places.length) return planning
      ? "No journey found. Try a subject, a theorem or a question."
      : `Nothing in the library answers to this${kind ? " among these pages" : ""} yet.`;
    if (answer?.instead.length)
      return answer.instead.map((x) => `The library does not know “${x.typed}”. These are the answers for “${x.taken}”.`).join(" ");
    return searching && !current ? "Searching…" : "";
  }
  return (
    <div className="search" onKeyDown={keys} onClickCapture={(e) => {
      // The planner plus changes the hash immediately. Save the answers on
      // the entry we are leaving, before the button handles the click.
      if (planning && e.nativeEvent.composedPath().some((n) => n instanceof HTMLButtonElement && n.matches(".search__add, [data-page]")))
        follow?.(asked, kind);
    }} onClick={(e) => {
      if (e.defaultPrevented || e.metaKey || e.ctrlKey || e.altKey || e.shiftKey) return;
      const link = e.nativeEvent.composedPath().find((n) => n instanceof HTMLAnchorElement);
      if (link instanceof HTMLAnchorElement && link.href !== location.href) {
        keepNow.current?.();
        follow?.(asked, kind);
      }
    }}>
      <div className="search__top">
        <input id="q"
          ref={box}
          className="input"
          type="search"
          value={q ?? ""}
          placeholder={planning ? "Subject, theorem, question" : "Theorem, question, formula"}
          aria-label={planning ? "Find a journey" : "What are you looking for?"}
          autoComplete="off"
          autoCapitalize="off"
          spellCheck={false}
          enterKeyHint="go"
          onChange={(e) => {
            hurry.current = false;
            backTo.current = null;
            tell("");
            setQ(e.target.value);
            // The field stays on screen while reading the index. A new search
            // belongs at the top even if the previous one ended far below it.
            const sheet = e.target.closest(".going");
            if (sheet) sheet.scrollTop = 0;
            else {
              const search = e.target.closest(".search");
              if (search && search.getBoundingClientRect().top < 65) search.scrollIntoView({ block: "start" });
            }
          }}
        />
        <button type="button" className="search__close" aria-label={planning ? "Close journey search" : "Close Reference"} onClick={dismiss}>
          Close <svg aria-hidden="true" width="16" height="16" viewBox="0 0 18 18"><path d="M3 3l12 12M15 3L3 15" fill="none" stroke="currentColor" strokeWidth="1.7" strokeLinecap="round" /></svg>
        </button>
      </div>
      {planning && <p className="search__guide">Choose a result to see its tree. Use <b>+</b> to add the path to your journey.</p>}
      {asked && (
        <div className="search__kinds" role="group" aria-label="Kinds of pages">
          <button type="button" onClick={() => {
            host.current?.scrollIntoView({ block: "start" });
            host.current?.focus({ preventScroll: true });
          }}>Reference ↓</button>
          <select aria-label="Filter results" value={kind} onChange={(e) => setKind(e.target.value)}>
            <option value="">{planning ? "All paths" : "All pages"}</option>
            {kinds.map((k) => <option key={k.key} value={k.key}>{k.name}</option>)}
          </select>
          {[{ key: "", name: "All" }, ...kinds].map((k) => (
            <button key={k.key} type="button" aria-pressed={kind === k.key} onClick={() => setKind(k.key)}>
              {k.name}
            </button>
          ))}
        </div>
      )}
      <p className="quiet" role="status">
        {notice || message()}
      </p>
      {places.length > 0 && (
        <ul id="hits" className="search__list" ref={list} aria-label="Answers" aria-busy={!current}>
          {(whole ? places : places.slice(0, FIRST)).map((p) => {
            const can = !!journey?.canAdd(p);
            const is = can && !!journey?.included.has(p.href);
            return <Row key={p.href} place={p} can={can} is={is} mine={is && added.current.has(p.href)} toggle={toggle} />;
          })}
        </ul>
      )}
      {reference}
    </div>
  );
}
