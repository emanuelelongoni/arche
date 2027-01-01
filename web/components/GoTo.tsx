"use client";

import { planningRoute, referenceRoute } from "../lib/search/kinds";
import { usePathname } from "next/navigation";
import { useCallback, useEffect, useRef, useState } from "react";
import { createPortal } from "react-dom";
import { useOver } from "./over";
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

const onMac = () => /Mac|iPhone|iPad/.test(navigator.platform);

/** What the sheet will need, fetched when somebody reaches for it, so that it is there when it opens. */
let ready = false;
function prepare() {
  if (ready) return;
  ready = true;
  const again = () => void (ready = false);
  // A server that has just started reads its index for a second or two. This has it do so before the first question.
  fetch("/api/find", { method: "POST" }).catch(again);
  Promise.all([import("../app/way/reference.js"), import("../app/way/resume").then((m) => m.library())]).catch(again);
}

/** One search everywhere. The original /way index addresses still open the
 * sheet, without replacing the tree or disturbing its scroll position. A page
 * without the bar (`bare`) still has the keys. */
export function GoTo({ way = false, map, bare = false }: { way?: boolean; map: string; bare?: boolean }) {
  const [route, setRoute] = useState("");
  const [keys, setKeys] = useState("");
  const veil = useRef<HTMLDivElement>(null);
  const box = useRef<HTMLDivElement>(null);
  const from = useRef(false);
  const planning = planningRoute(route);
  const path = usePathname();
  const close = useCallback(() => {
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
      setRoute(current);
    };
    change();
    if (!way && path !== "/library") return;
    window.addEventListener("hashchange", change);
    return () => window.removeEventListener("hashchange", change);
  }, [way, path]);
  useEffect(() => setKeys(onMac() ? "⌘ K" : "Ctrl K"), []);
  useEffect(() => {
    const key = (e: KeyboardEvent) => {
      if (e.defaultPrevented || e.isComposing) return;
      // On a Mac, Control with K cuts the rest of a line that is being written.
      const k = (e.metaKey || (e.ctrlKey && !(onMac() && isWriting(e.composedPath()[0])))) && !e.altKey && !e.shiftKey && e.key.toLowerCase() === "k";
      if (!k && !(e.key === "/" && !e.metaKey && !e.ctrlKey && !e.altKey && !isWriting(e.composedPath()[0]))) return;
      e.preventDefault();
      if (e.repeat) return;
      if (k && box.current) close();
      else if (box.current) box.current.querySelector("input")?.focus();
      else open();
    };
    window.addEventListener("keydown", key);
    return () => window.removeEventListener("keydown", key);
  }, [close, open]);
  const round = useOver(!!route, veil, box, close);
  useEffect(() => {
    if (route) prepare();
  }, [route]);

  return (
    <>
      {!bare && <a className="goto" href={way ? "#reference" : "/find"} aria-label="Find anything" aria-haspopup="dialog" aria-keyshortcuts="Meta+K Control+K"
        onPointerEnter={prepare} onPointerDown={prepare} onFocus={prepare}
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
        {keys && <kbd aria-hidden="true">{keys}</kbd>}
      </a>}
      {route && createPortal(
        <div ref={veil} popover="manual" className="going-veil"
          onClick={(e) => {
            if (e.target === e.currentTarget) close();
            const link = e.nativeEvent.composedPath().find((n) => n instanceof HTMLAnchorElement);
            // Returning to the same page must also dismiss the sheet.
            if (link instanceof HTMLAnchorElement && link.href === location.href && !e.defaultPrevented) close();
          }}>
        <div ref={box} role="dialog" aria-modal="true" tabIndex={-1} className="going" aria-label={planning ? "Find a journey" : "Go to"}>
          <span tabIndex={0} aria-hidden="true" onFocus={() => round(true)} />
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
          <span tabIndex={0} aria-hidden="true" onFocus={() => round(false)} />
        </div>
        </div>,
        document.body,
      )}
    </>
  );
}
