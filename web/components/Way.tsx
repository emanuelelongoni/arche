"use client";

import { useEffect, useRef, useState } from "react";

/**
 * The way through a reading: a stem at the left with a bud for each part. Its words show at the top
 * of the page, and afterwards when the pointer or the focus is on it. On a small screen it is a
 * button that opens the same list.
 */
export function Way({ title, parts }: { title: string; parts: { id: string; html: string }[] }) {
  const [at, setAt] = useState(-1);
  const [fresh, setFresh] = useState(true);
  const [open, setOpen] = useState(false);
  const nav = useRef<HTMLElement>(null);

  useEffect(() => {
    let frame = 0;
    const read = () => {
      frame = 0;
      const line = innerHeight * 0.35;
      let now = -1;
      parts.forEach((p, i) => {
        const h = document.getElementById(p.id);
        if (h && h.getBoundingClientRect().top < line) now = i;
      });
      setAt(now);
      setFresh(scrollY < 120);
    };
    const soon = () => (frame ||= requestAnimationFrame(read));
    read();
    addEventListener("scroll", soon, { passive: true });
    addEventListener("resize", soon);
    return () => {
      cancelAnimationFrame(frame);
      removeEventListener("scroll", soon);
      removeEventListener("resize", soon);
    };
  }, [parts]);

  useEffect(() => {
    if (!open) return;
    const away = (e: Event) => {
      if (e instanceof KeyboardEvent ? e.key === "Escape" : !nav.current?.contains(e.target as Node)) setOpen(false);
    };
    addEventListener("pointerdown", away);
    addEventListener("keydown", away);
    return () => {
      removeEventListener("pointerdown", away);
      removeEventListener("keydown", away);
    };
  }, [open]);

  if (!parts.length) return null;
  return (
    <nav className="way" ref={nav} aria-label="Parts of this reading" data-fresh={fresh} data-open={open}>
      <button type="button" className="way__button" aria-label="Contents" aria-expanded={open} onClick={() => setOpen(!open)}>
        <svg width="22" height="22" viewBox="0 0 24 24" fill="none" stroke="currentColor" strokeWidth="1.7" strokeLinecap="round" aria-hidden="true">
          <path d="M4 6h1m4 0h11M4 12h1m4 0h11M4 18h1m4 0h11" />
        </svg>
        <span>Contents</span>
      </button>
      <ol onClick={() => setOpen(false)}>
        <li aria-current={at === -1 ? "step" : undefined}>
          <a href="#top">
            <i aria-hidden="true" />
            <span dangerouslySetInnerHTML={{ __html: title }} />
          </a>
        </li>
        {parts.map((p, i) => (
          <li key={p.id} data-past={i < at || undefined} aria-current={i === at ? "step" : undefined}>
            <a href={`#${p.id}`}>
              <i aria-hidden="true" />
              <span dangerouslySetInnerHTML={{ __html: p.html }} />
            </a>
          </li>
        ))}
      </ol>
    </nav>
  );
}
