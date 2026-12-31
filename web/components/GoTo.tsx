"use client";

import { planningRoute, referenceRoute } from "../lib/search/kinds";
import { usePathname } from "next/navigation";
import { useCallback, useEffect, useRef, useState } from "react";
import { Search } from "./study/Search";

const PLACES = [
  ["/day", "The page of the day"],
  ["/way", "Find your way"],
  ["/map", "The map"],
  ["/next", "What next?"],
  ["/desk", "Your desk"],
  ["/library", "Reference"],
  ["/techniques", "Techniques"],
  ["/false", "False claims"],
  ["/account", "Your account"],
];
/** Whether a key pressed here is a letter of something being written. */
const isWriting = (e: EventTarget | null) => e instanceof HTMLElement && (e.isContentEditable || !!e.closest("input, textarea, select, [contenteditable], .cm-editor"));

/** One search everywhere. The original /way index addresses still open the
 * sheet, without replacing the tree or disturbing its scroll position. */
export function GoTo({ way = false, map }: { way?: boolean; map: string }) {
  const [route, setRoute] = useState("");
  const box = useRef<HTMLDialogElement>(null);
  const from = useRef(false);
  const planning = planningRoute(route);
  const path = usePathname();
  const close = useCallback(() => {
    box.current?.close();
    setRoute("");
    if (history.state?.archeSearch) history.replaceState({ ...history.state, archeSearch: null }, "");
    if (way && referenceRoute(location.hash)) {
      if (from.current) history.back();
      else history.replaceState(history.state, "", location.pathname + location.search);
    }
    from.current = false;
  }, [way]);
  const browse = useCallback((at: string) => {
    if (way) history.replaceState(history.state, "", "#" + at);
    setRoute(at);
  }, [way]);
  const open = useCallback(() => {
    if (path === "/find") {
      document.querySelector<HTMLInputElement>(".search input")?.focus();
      return;
    }
    if (way) location.hash = "reference";
    else setRoute("reference");
  }, [way, path]);

  useEffect(() => {
    const change = (e?: HashChangeEvent) => {
      const saved = history.state?.archeSearch;
      const back = saved?.page === location.href ? saved : null;
      const current = (way && referenceRoute(location.hash)) || back?.route || "";
      if (back) from.current = back.from;
      if (current && e && !referenceRoute(new URL(e.oldURL).hash)) from.current = true;
      if (!current) box.current?.close();
      setRoute(current);
    };
    change();
    if (!way && path !== "/library") return;
    window.addEventListener("hashchange", change);
    return () => window.removeEventListener("hashchange", change);
  }, [way, path]);
  useEffect(() => {
    const key = (e: KeyboardEvent) => {
      if (e.defaultPrevented || e.isComposing) return;
      const k = (e.metaKey || e.ctrlKey) && !e.altKey && !e.shiftKey && e.key.toLowerCase() === "k";
      if (!k && !(e.key === "/" && !e.metaKey && !e.ctrlKey && !e.altKey && !isWriting(e.composedPath()[0]))) return;
      e.preventDefault();
      if (k && box.current?.open) close();
      else if (box.current?.open) box.current.querySelector("input")?.focus();
      else open();
    };
    window.addEventListener("keydown", key);
    return () => window.removeEventListener("keydown", key);
  }, [close, open]);
  useEffect(() => {
    const d = box.current;
    if (route && d && !d.open) {
      d.showModal();
      d.querySelector("input")?.focus({ preventScroll: true });
    }
  }, [route]);

  return (
    <>
      <a className="goto" href={way ? "#reference" : "/find"} aria-label="Find anything" aria-haspopup="dialog"
        onClick={(e) => {
          if (e.metaKey || e.ctrlKey || e.altKey || e.shiftKey) return;
          e.preventDefault();
          // WebKit can leave the document focused on a pointer click. The
          // dialog needs a concrete opener to return to without scrolling.
          e.currentTarget.focus({ preventScroll: true });
          open();
        }}>
        <svg viewBox="0 0 24 24" width="18" height="18" aria-hidden="true">
          <path d="M16.5 10.5a6 6 0 1 1-12 0a6 6 0 0 1 12 0M15 15l5 5" />
        </svg>
        <span>Find anything</span>
      </a>
      {route && (
        <dialog ref={box} className="going" aria-label={planning ? "Find a journey" : "Go to"} onCancel={(e) => { e.preventDefault(); close(); }}
          onClick={(e) => {
            if (e.target === e.currentTarget) close();
            const link = e.nativeEvent.composedPath().find((n) => n instanceof HTMLAnchorElement);
            // Returning to the same page must also dismiss the sheet.
            if (link instanceof HTMLAnchorElement && link.href === location.href && !e.defaultPrevented) close();
          }}
          onKeyDown={(e) => {
            if (e.key === "Escape") {
              e.preventDefault();
              e.stopPropagation();
              close();
            }
          }}>
          <div className="going__sheet">
            <Search route={route} browse={browse} close={close} follow={(words, kind) => {
              // Back from a result should reopen these answers, only for this history entry.
              const archeSearch = { page: location.href, route, words, kind, from: from.current, top: box.current?.scrollTop };
              history.replaceState({ ...history.state, archeSearch }, "");
            }} />
            {!planning && <nav aria-label="Places">
              {PLACES.filter(([href]) => href !== path).map(([href, name]) => (
                <a key={href} data-leave="" href={href === "/map" ? map : href}>{name}</a>
              ))}
            </nav>}
          </div>
        </dialog>
      )}
    </>
  );
}
