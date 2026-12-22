"use client";

import { useEffect, useRef, useState } from "react";

/**
 * Opens an atom beside the text instead of leaving the text. Every link to an atom keeps its
 * address, so a new tab, a middle click and a page without scripts still work.
 */
export function Sheet() {
  const box = useRef<HTMLDialogElement>(null);
  const [trail, setTrail] = useState<string[]>([]);
  const [html, setHtml] = useState("");
  const at = trail.at(-1);

  useEffect(() => {
    const click = (e: MouseEvent) => {
      if (e.defaultPrevented || e.button || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey) return;
      const a = (e.target as Element).closest?.<HTMLAnchorElement>('.page a[href^="/atom/"], .sheet a[href^="/atom/"]');
      if (!a || a.dataset.leave !== undefined) return;
      e.preventDefault();
      e.stopPropagation();
      const href = a.getAttribute("href")!;
      setTrail((t) => (a.closest(".sheet") ? [...t, href] : [href]));
    };
    addEventListener("click", click, true);
    return () => removeEventListener("click", click, true);
  }, []);

  useEffect(() => {
    if (!at) return;
    let live = true;
    const d = box.current!;
    if (!d.open) d.showModal();
    d.querySelector<HTMLElement>(".sheet__in")?.focus();
    fetch(at)
      .then((r) => (r.ok ? r.text() : Promise.reject(new Error(String(r.status)))))
      .then((text) => {
        if (!live) return;
        const main = new DOMParser().parseFromString(text, "text/html").querySelector("main");
        setHtml(main?.innerHTML ?? "");
        d.querySelector(".sheet__body")?.scrollTo(0, 0);
      })
      .catch(() => live && location.assign(at));
    return () => void (live = false);
  }, [at]);

  const close = () => box.current?.close();
  return (
    <dialog
      ref={box}
      className="sheet"
      aria-label="The full statement"
      onClose={() => (setTrail([]), setHtml(""))}
      onClick={(e) => e.target === e.currentTarget && close()}
    >
      <div className="sheet__in" tabIndex={-1}>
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
    </dialog>
  );
}
