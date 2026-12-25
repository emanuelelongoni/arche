"use client";

import Link from "next/link";
import { type KeyboardEvent, useEffect, useRef, useState } from "react";
import { KINDS } from "../../lib/search/kinds";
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
export function Search() {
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
    // Somebody may have typed before the page was ready to listen.
    setQ(box.current?.value || at?.get("q") || "");
    setKind(KINDS.find((k) => k.key === at?.get("kind"))?.key ?? "");
    box.current?.focus({ preventScroll: true });
  }, []);
  useEffect(() => {
    if (q === null || location.pathname !== "/find") return;
    const keep = () => {
      clearTimeout(wait);
      window.history.replaceState(null, "", asked ? `/find?${new URLSearchParams({ q: asked, ...(kind && { kind }) })}` : "/find");
    };
    const wait = setTimeout(keep, 250);
    keepNow.current = keep;
    return () => {
      clearTimeout(wait);
      keepNow.current = null;
    };
  }, [q, asked, kind]);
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
    <div className="search" onKeyDown={keys}>
      <input
        ref={box}
        className="input"
        type="search"
        value={q ?? ""}
        placeholder="A theorem, a question, a formula"
        aria-label="What are you looking for?"
        autoComplete="off"
        autoCapitalize="off"
        spellCheck={false}
        enterKeyHint="go"
        onChange={(e) => ((hurry.current = false), setQ(e.target.value))}
      />
      {asked && (
        <div className="search__kinds" role="group" aria-label="Kinds of pages">
          {[{ key: "", name: "All" }, ...KINDS].map((k) => (
            <button key={k.key} type="button" aria-pressed={kind === k.key} onClick={() => setKind(k.key)}>
              {k.name}
            </button>
          ))}
        </div>
      )}
      <p className="quiet" role="status">
        {told}
      </p>
      {places.length > 0 && (
        <ul className="search__list" ref={list} aria-label="Answers" onClickCapture={() => keepNow.current?.()}>
          {places.map((p) => (
            <li key={p.href}>
              <Link href={p.href} prefetch={false}>
                <span className="search__name" dangerouslySetInnerHTML={{ __html: p.name }} />
                {p.says && <span className="search__says" dangerouslySetInnerHTML={{ __html: p.says }} />}
                <small>{[p.kind, p.where].filter(Boolean).join(" · ")}</small>
              </Link>
            </li>
          ))}
        </ul>
      )}
    </div>
  );
}
