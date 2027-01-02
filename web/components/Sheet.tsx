"use client";

import { useCallback, useEffect, useRef, useState } from "react";
import { createPortal } from "react-dom";
import { useOver } from "./over";

/** Whether a link opens beside the text. */
export const besides = (a: Element) => a.matches('.page a[href^="/atom/"], .sheet a[href^="/atom/"]') && (a as HTMLElement).dataset.leave === undefined;

const asked = new Map<string, Promise<string>>();
/** What the page of an atom says, asked for once. */
function pageOf(at: string): Promise<string> {
  let page = asked.get(at);
  if (!page) {
    page = fetch(at).then((r) => (r.ok ? r.text() : Promise.reject(new Error(String(r.status)))));
    page.catch(() => asked.delete(at));
    asked.set(at, page);
    if (asked.size > 20) asked.delete(asked.keys().next().value!);
  }
  return page;
}

/**
 * Opens an atom beside the text instead of leaving the text. Every link to an atom keeps its
 * address, so a new tab, a middle click and a page without scripts still work.
 */
export function Sheet() {
  const box = useRef<HTMLDivElement>(null);
  const veil = useRef<HTMLDivElement>(null);
  const [trail, setTrail] = useState<string[]>([]);
  const [html, setHtml] = useState("");
  const at = trail.at(-1);

  useEffect(() => {
    const click = (e: MouseEvent) => {
      if (e.defaultPrevented || e.button || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
      const a = (e.target as Element).closest?.("a");
      if (!a || !besides(a)) return;
      e.preventDefault();
      e.stopPropagation();
      const href = a.getAttribute("href")!;
      setTrail((t) => (a.closest(".sheet") ? [...t, href] : [href]));
    };
    // Whoever rests on a link will probably press it.
    let wait = 0;
    const over = (e: PointerEvent) => {
      clearTimeout(wait);
      if (e.pointerType === "touch") return;
      const a = (e.target as Element).closest?.("a");
      if (a && besides(a)) wait = window.setTimeout(() => void pageOf(a.getAttribute("href")!), 70);
    };
    addEventListener("click", click, true);
    document.addEventListener("pointerover", over, { passive: true });
    return () => {
      clearTimeout(wait);
      removeEventListener("click", click, true);
      document.removeEventListener("pointerover", over);
    };
  }, []);

  useEffect(() => {
    if (!at) return;
    let live = true;
    box.current?.focus();
    pageOf(at)
      .then((text) => {
        if (!live) return;
        const main = new DOMParser().parseFromString(text, "text/html").querySelector("main");
        setHtml(main?.innerHTML ?? "");
        box.current?.querySelector(".sheet__body")?.scrollTo(0, 0);
      })
      .catch(() => live && location.assign(at));
    return () => void (live = false);
  }, [at]);

  const close = useCallback(() => (setTrail([]), setHtml("")), []);
  const round = useOver(!!at, veil, box, close);
  if (!at) return null;
  return createPortal(
    <div ref={veil} popover="manual" className="sheet-veil" onClick={(e) => e.target === e.currentTarget && close()}>
      <div ref={box} role="dialog" aria-modal="true" aria-label="The full statement" className="sheet" tabIndex={-1}>
      <span tabIndex={0} aria-hidden="true" onFocus={() => round(true)} />
      <div className="sheet__in">
        <p className="sheet__bar">
          {trail.length > 1 && (
            <button type="button" onClick={() => setTrail((t) => t.slice(0, -1))}>
              Back
            </button>
          )}
          <a href={at} data-leave="">
            Open as a page
          </a>
          <button type="button" onClick={close}>
            Close
          </button>
        </p>
        <div className="sheet__body page" dangerouslySetInnerHTML={{ __html: html }} />
      </div>
      <span tabIndex={0} aria-hidden="true" onFocus={() => round(false)} />
      </div>
    </div>,
    document.body,
  );
}
