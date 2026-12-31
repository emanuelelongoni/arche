"use client";

import { useLayoutEffect, useRef, type RefObject } from "react";

/** The sheets that lie over the page, the topmost last. */
const open: symbol[] = [];

/**
 * A sheet over the page: `veil` is a `popover="manual"` that covers the window, and `sheet` lies in it with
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
    // Where a browser knows no popovers, the sheet lies above the page by its style alone.
    over.showPopover?.();
    (box.querySelector<HTMLElement>("input") ?? box).focus({ preventScroll: true });
    // Before the page hears of it: some pages close something of their own with Escape.
    const escape = (e: KeyboardEvent) => {
      if (e.key !== "Escape" || e.isComposing || open.at(-1) !== me) return;
      e.preventDefault();
      e.stopPropagation();
      closing.current();
    };
    /** Whether something under the finger or the wheel can still move that way itself. */
    const still = (e: Event) => {
      if (!e.cancelable || (e instanceof WheelEvent && e.ctrlKey)) return;
      const path = e.composedPath();
      const within = path.slice(0, path.indexOf(over));
      if (!within.some((x) => x instanceof HTMLElement && x.scrollHeight > x.clientHeight && /auto|scroll/.test(getComputedStyle(x).overflowY))) e.preventDefault();
    };
    window.addEventListener("keydown", escape, true);
    over.addEventListener("wheel", still, { passive: false });
    over.addEventListener("touchmove", still, { passive: false });
    return () => {
      open.splice(open.indexOf(me), 1);
      window.removeEventListener("keydown", escape, true);
      over.removeEventListener("wheel", still);
      over.removeEventListener("touchmove", still);
      opener?.focus({ preventScroll: true });
    };
  }, [shown, veil, sheet]);
  /** For the two ends of the sheet: Tab goes round within it. */
  return (last: boolean) => {
    const all = [...(sheet.current?.querySelectorAll<HTMLElement>("input, button, a[href], select, summary") ?? [])].filter((x) => !x.matches(":disabled") && x.offsetParent);
    (all.at(last ? -1 : 0) ?? sheet.current)?.focus();
  };
}
