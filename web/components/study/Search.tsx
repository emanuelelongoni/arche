"use client";

import { KINDS, referenceRoute, type Place } from "../../lib/search/kinds";
import type { SearchJourney } from "../../app/way/resume";
import { watchProgress } from "./useJourney";
import { type KeyboardEvent, useCallback, useEffect, useRef, useState } from "react";
import { fold, isSmall, stem } from "../../lib/search/words";
import { useFound } from "./find";
import "./search.css";

const MOST = 30;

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
  const [index, setIndex] = useState("reference");
  const [journey, update] = useState<SearchJourney>();
  const [notice, tell] = useState("");
  const [searching, waiting] = useState(false);
  const [unavailable, failedReference] = useState(false);
  const host = useRef<HTMLDivElement>(null);
  const added = useRef(new Set<string>());
  const refresh = useRef<(included: Set<string>, added: Set<string>) => void>(undefined);
  const currentJourney = useRef<SearchJourney>(undefined);
  const jump = useRef(false);
  const backTo = useRef<number | null>(null);
  const at = route ?? index;
  const dismiss = useCallback(() => {
    if (close) close();
    else if (document.referrer && new URL(document.referrer).origin === location.origin && history.length > 1) history.back();
    else location.assign("/");
  }, [close]);
  const move = useCallback((id: string) => {
    jump.current = true;
    if (browse) browse(id);
    else {
      history.replaceState(history.state, "", "#" + id);
      setIndex(id);
    }
  }, [browse]);
  const toggle = useCallback(async (place: Place) => {
    const { href, title } = place;
    try {
      const saved = currentJourney.current ?? await (await import("../../app/way/resume")).searchJourney();
      const remove = added.current.has(href);
      if (saved.included.has(href) && !remove) return;
      saved.toggle(place, remove);
      if (remove) added.current.delete(href);
      else added.current.add(href);
      tell(remove ? "Removed from your journey." : "Added to your journey.");
    } catch {
      tell(`Could not add “${title}”. Try again.`);
    }
  }, []);
  useEffect(() => {
    let run = 0;
    const load = async () => {
      const here = ++run;
      try {
        const { searchJourney } = await import("../../app/way/resume");
        const state = await searchJourney();
        if (here !== run) return;
        currentJourney.current = state;
        update(state);
        refresh.current?.(state.included, added.current);
      } catch {
        // Results still open if the journey catalogue cannot be reached.
      }
    };
    void load();
    const off = watchProgress(load);
    return () => { run++; off(); };
  }, []);
  useEffect(() => {
    if (route) return;
    setIndex(referenceRoute(location.hash) || "reference");
    const escape = (e: globalThis.KeyboardEvent) => { if (e.key === "Escape" && !e.defaultPrevented) dismiss(); };
    window.addEventListener("keydown", escape);
    return () => window.removeEventListener("keydown", escape);
  }, [dismiss, route]);
  useEffect(() => {
    const controller = new AbortController();
    const { signal } = controller;
    const node = host.current!;
    void (async () => {
      const { reference } = await import("../../app/way/reference.js");
      const sync = await reference(node, at, signal, move, toggle);
      if (signal.aborted) return;
      refresh.current = sync;
      sync?.(currentJourney.current?.included ?? new Set(), added.current);
      if (jump.current) {
        node.scrollIntoView({ block: "start" });
        node.focus({ preventScroll: true });
        jump.current = false;
      } else if (backTo.current !== null && !box.current?.value) {
        const dialog = box.current?.closest("dialog");
        if (dialog) dialog.scrollTop = backTo.current;
        backTo.current = null;
      }
    })().catch(() => { if (!signal.aborted) failedReference(true); });
    return () => { controller.abort(); refresh.current = undefined; };
  }, [at, move, toggle]);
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
  const places = answer?.places ?? [];
  const current = answer?.q === q && answer?.kind === kind;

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
    const dialog = box.current?.closest("dialog");
    if (dialog) dialog.scrollTop = backTo.current;
    backTo.current = null;
  }, [current]);
  const links = () => [...(list.current?.querySelectorAll<HTMLAnchorElement>("li > a") ?? [])];
  useEffect(() => {
    mark(list.current, answer ? [answer.q, ...answer.instead.map((x) => x.taken)].join(" ") : "");
    if (!hurry.current || !current) return;
    hurry.current = false;
    links()[0]?.click();
  }, [answer, current]);
  useEffect(() => () => mark(null, ""), []);

  const keys = (e: KeyboardEvent) => {
    if (e.nativeEvent.isComposing || e.metaKey || e.ctrlKey || e.altKey) return;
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

  const told = failed
    ? "The search could not be reached. Try again in a moment."
    : !asked
      ? ""
      : current && !places.length
        ? `Nothing in the library answers to this${kind ? " among these pages" : ""} yet.`
        : answer?.instead.length
          ? answer.instead.map((x) => `The library does not know “${x.typed}”. These are the answers for “${x.taken}”.`).join(" ")
          : "";
  return (
    <div className="search" onKeyDown={keys} onClick={(e) => {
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
          placeholder="Theorem, question, formula"
          aria-label="What are you looking for?"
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
            const sheet = e.target.closest("dialog");
            if (sheet) sheet.scrollTop = 0;
            else {
              const search = e.target.closest(".search");
              if (search && search.getBoundingClientRect().top < 65) search.scrollIntoView({ block: "start" });
            }
          }}
        />
        <button type="button" className="search__close" aria-label="Close Reference" onClick={dismiss}>
          Close <svg aria-hidden="true" width="16" height="16" viewBox="0 0 18 18"><path d="M3 3l12 12M15 3L3 15" fill="none" stroke="currentColor" strokeWidth="1.7" strokeLinecap="round" /></svg>
        </button>
      </div>
      {asked && (
        <div className="search__kinds" role="group" aria-label="Kinds of pages">
          <button type="button" onClick={() => {
            host.current?.scrollIntoView({ block: "start" });
            host.current?.focus({ preventScroll: true });
          }}>Reference ↓</button>
          <select aria-label="Filter results" value={kind} onChange={(e) => setKind(e.target.value)}>
            <option value="">All pages</option>
            {KINDS.map((k) => <option key={k.key} value={k.key}>{k.name}</option>)}
          </select>
          {[{ key: "", name: "All" }, ...KINDS].map((k) => (
            <button key={k.key} type="button" aria-pressed={kind === k.key} onClick={() => setKind(k.key)}>
              {k.name}
            </button>
          ))}
        </div>
      )}
      <p className="quiet" role="status">
        {notice || (searching && asked && !current && !failed ? "Searching…" : told)}
      </p>
      {places.length > 0 && (
        <ul id="hits" className="search__list" ref={list} aria-label="Answers" aria-busy={!current}>
          {places.map((p) => (
            <li key={p.href}>
              <a className="hit" data-leave="" href={p.href}>
                <span className="search__name" dangerouslySetInnerHTML={{ __html: p.name }} />
                {p.says && <span className="search__says" dangerouslySetInnerHTML={{ __html: p.says }} />}
                <small>{[p.kind, p.where].filter(Boolean).join(" · ")}</small>
              </a>
              <button type="button" className="search__add"
                aria-label={journey?.included.has(p.href) ? (added.current.has(p.href) ? `Remove ${p.title} from your journey` : `${p.title} is in your journey`) : `Add ${p.title} to your journey`}
                disabled={journey?.included.has(p.href) && !added.current.has(p.href)}
                onClick={() => void toggle(p)}>{journey?.included.has(p.href) ? "✓" : "+"}</button>
            </li>
          ))}
        </ul>
      )}
      <div ref={host} className="search__reference" tabIndex={-1}>
        {unavailable ? <p>Reference is unavailable. <a href="/library">Browse the library</a></p> : "Loading Reference…"}
      </div>
    </div>
  );
}
