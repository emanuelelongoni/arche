"use client";

import Link from "next/link";
import { usePathname } from "next/navigation";
import { useEffect, useRef, useState } from "react";
import { Search } from "./study/Search";

const PLACES = [
  ["/day", "The page of the day"],
  ["/way", "Find your way"],
  ["/map", "The map"],
  ["/next", "What next?"],
  ["/desk", "Your desk"],
  ["/library", "All subjects"],
  ["/techniques", "Techniques"],
  ["/account", "Your account"],
];
/** Whether a key pressed here is a letter of something being written. */
const isWriting = (e: EventTarget | null) => e instanceof HTMLElement && (e.isContentEditable || !!e.closest("input, textarea, select, [contenteditable], .cm-editor"));

/** The way to anything by its name, from every page: a button, Command or Control with K, or a slash. */
export function GoTo({ map }: { map: string }) {
  const [open, setOpen] = useState(false);
  const [mac, setMac] = useState(true);
  const box = useRef<HTMLDialogElement>(null);
  const path = usePathname();
  useEffect(() => setMac(/Mac|iP(hone|ad|od)/.test(navigator.platform)), []);
  useEffect(() => setOpen(false), [path]);
  useEffect(() => {
    const key = (e: KeyboardEvent) => {
      const k = (e.metaKey || e.ctrlKey) && !e.altKey && !e.shiftKey && e.key.toLowerCase() === "k";
      if (!k && !(e.key === "/" && !e.metaKey && !e.ctrlKey && !e.altKey && !isWriting(e.target))) return;
      e.preventDefault();
      setOpen((o) => (k ? !o : true));
    };
    window.addEventListener("keydown", key);
    return () => window.removeEventListener("keydown", key);
  }, []);
  useEffect(() => {
    const d = box.current;
    if (open && d && !d.open) d.showModal();
  }, [open]);
  return (
    <>
      <button type="button" className="goto" aria-haspopup="dialog" aria-label="Go to a reading, a theorem or any other place" onClick={() => setOpen(true)}>
        <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
          <path d="M16.5 10.5a6 6 0 1 1-12 0a6 6 0 0 1 12 0M15 15l5 5" />
        </svg>
        <span>Go to…</span>
        <kbd aria-hidden="true">{mac ? "⌘K" : "Ctrl K"}</kbd>
      </button>
      {path !== "/map" && (
        <Link href={map} prefetch={false} className="top__map">
          Map
        </Link>
      )}
      {open && (
        <dialog ref={box} className="going" aria-label="Go to" onClose={() => setOpen(false)} onClick={(e) => (e.target === e.currentTarget || (e.target as HTMLElement).closest("a")) && e.currentTarget.close()} onKeyDown={(e) => e.key === "Escape" && e.stopPropagation()}>
          <div className="going__sheet">
            <Search />
            <nav aria-label="Places">
              {PLACES.filter(([href]) => href !== path).map(([href, name]) => (
                <Link key={href} href={href === "/map" ? map : href} prefetch={false}>
                  {name}
                </Link>
              ))}
            </nav>
          </div>
        </dialog>
      )}
    </>
  );
}
