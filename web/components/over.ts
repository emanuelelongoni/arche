"use client";

import { useLayoutEffect, useRef, type RefObject } from "react";

/** The sheets that lie over the page, the topmost last. */
const open: symbol[] = [];

/**
 * A sheet over the page: `veil` is a `popover="manual"` in the body that covers the window, and `sheet` lies in it with
 * role="dialog" and aria-modal. It is not a modal <dialog>, because that makes the browser style the whole page behind
 * it again, once on opening and once on closing, and a reading has twenty thousand elements: a fifth of a second each on
 * a slow machine, in which nothing moves. So what a modal dialog does by itself is done here: Escape, Tab, the way back
 * of the focus, and holding the page still.
 */
export function useOver(shown: boolean, veil: RefObject<HTMLElement | null>, sheet: RefObject<HTMLElement | null>, close: () => void) {
  const closing = useRef(close);
  useLayoutEffect(() => void (closing.current = close));
  useLayoutEffect(() => {
    const [over, box] = [veil.current, sheet.current];
    if (!shown || !over || !box) return;
    const me = Symbol();
    open.push(me);
    let at = document.activeElement;
    while (at?.shadowRoot?.activeElement) at = at.shadowRoot.activeElement;
    const opener = at instanceof HTMLElement && at !== document.body ? at : null;
    // Where a browser knows no popovers, the sheet lies above the page by its style alone, as a child of the body.
    over.showPopover?.();
    (box.querySelector<HTMLElement>("input") ?? box).focus({ preventScroll: true });
    // Before the page hears of it: some pages close something of their own with Escape.
    const escape = (e: KeyboardEvent) => {
      if (e.key !== "Escape" || e.isComposing || open.at(-1) !== me) return;
      e.preventDefault();
      e.stopPropagation();
      closing.current();
    };
    /** Whether something between the pointer and the veil still moves that way. */
    const moves = (e: Event, x: number, y: number) => {
      const path = e.composedPath();
      return path.slice(0, path.indexOf(over)).some((n) => {
        if (!(n instanceof HTMLElement)) return false;
        const style = getComputedStyle(n);
        const free = (by: number, at: number, all: number, seen: number, how: string) => by !== 0 && /auto|scroll/.test(how) && (by < 0 ? at > 0 : at + seen < all - 1);
        return Math.abs(x) > Math.abs(y) ? free(x, n.scrollLeft, n.scrollWidth, n.clientWidth, style.overflowX) : free(y, n.scrollTop, n.scrollHeight, n.clientHeight, style.overflowY);
      });
    };
    const wheel = (e: WheelEvent) => {
      // With Control, the wheel zooms.
      if (e.cancelable && !e.ctrlKey && !(e.shiftKey && !e.deltaX ? moves(e, e.deltaY, 0) : moves(e, e.deltaX, e.deltaY))) e.preventDefault();
    };
    let from: Touch | undefined;
    const touch = (e: TouchEvent) => void (from = e.touches[0]);
    const drag = (e: TouchEvent) => {
      // Two fingers zoom.
      if (!e.cancelable || !from || e.touches.length > 1) return;
      if (!moves(e, from.clientX - e.touches[0].clientX, from.clientY - e.touches[0].clientY)) e.preventDefault();
    };
    /** The keys that would otherwise reach the page behind: those that scroll, and Tab backwards from the sheet itself. */
    const press = (e: KeyboardEvent) => {
      if (e.defaultPrevented || e.metaKey || e.ctrlKey || e.altKey || open.at(-1) !== me) return;
      const on = e.composedPath()[0];
      if (e.key === "Tab") {
        if (!e.shiftKey || (on !== box && on !== document.body)) return;
        e.preventDefault();
        return ends(box, true);
      }
      if (on instanceof HTMLElement && (on.isContentEditable || on.closest("input, textarea, select") || (e.key === " " && on.closest("button, a, summary")))) return;
      const tall = (n: Element) => n.scrollHeight > n.clientHeight && /auto|scroll/.test(getComputedStyle(n).overflowY);
      const all = [box, ...box.querySelectorAll(".sheet__body")];
      const list = all.find(tall);
      const page = (list?.clientHeight ?? 0) * 0.85;
      const by = { ArrowDown: 60, ArrowUp: -60, PageDown: page, PageUp: -page, " ": e.shiftKey ? -page : page, End: list?.scrollHeight ?? 0, Home: -(list?.scrollHeight ?? 0) }[e.key];
      if (by === undefined) return;
      e.preventDefault();
      list?.scrollBy({ top: by });
    };
    window.addEventListener("keydown", escape, true);
    window.addEventListener("keydown", press);
    over.addEventListener("wheel", wheel, { passive: false });
    over.addEventListener("touchstart", touch, { passive: true });
    over.addEventListener("touchmove", drag, { passive: false });
    return () => {
      open.splice(open.indexOf(me), 1);
      window.removeEventListener("keydown", escape, true);
      window.removeEventListener("keydown", press);
      over.removeEventListener("wheel", wheel);
      over.removeEventListener("touchstart", touch);
      over.removeEventListener("touchmove", drag);
      opener?.focus({ preventScroll: true });
    };
  }, [shown, veil, sheet]);
  /** For the two ends of the sheet: Tab goes round within it. */
  return (last: boolean) => ends(sheet.current, last);
}

/** Goes to the first or the last thing in the sheet that takes the focus. */
function ends(sheet: HTMLElement | null, last: boolean) {
  const all = [...(sheet?.querySelectorAll<HTMLElement>("input, button, a[href], select, summary") ?? [])].filter((x) => !x.matches(":disabled") && x.offsetParent);
  (all.at(last ? -1 : 0) ?? sheet)?.focus();
}
