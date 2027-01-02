"use client";

/** Calls `f` once the page is there and the browser has nothing better to do. Returns how to call it off. */
export function whenQuiet(f: () => void): () => void {
  let off = false;
  let idle = 0;
  let wait = 0;
  const go = () => void (off || f());
  // Safari has no requestIdleCallback.
  const rest = () => {
    if (typeof requestIdleCallback === "function") idle = requestIdleCallback(go, { timeout: 2000 });
    else wait = window.setTimeout(go, 200);
  };
  if (document.readyState === "complete") rest();
  else addEventListener("load", rest, { once: true });
  return () => {
    off = true;
    removeEventListener("load", rest);
    if (idle) cancelIdleCallback(idle);
    clearTimeout(wait);
  };
}

let veiled = false;

/** Takes the veil off a reading (components/Veil.tsx), part by part once the page is there, or all of it now. */
export function unveil(now: boolean): () => void {
  const page = document.documentElement.dataset;
  if (page.veil === undefined) return () => {};
  veiled = true;
  const parts = [...document.querySelectorAll<HTMLElement>("article > *")];
  const all = () => {
    for (const part of parts.splice(0)) part.dataset.seen = "";
    if (veiled) dispatchEvent(new Event("unveiled"));
    veiled = false;
  };
  const step = () => {
    // As much as a weak phone can place without being felt.
    for (let boxes = 0; parts.length && boxes < 500; ) {
      const part = parts.shift()!;
      part.dataset.seen = "";
      boxes += part.getElementsByTagName("*").length;
    }
    // A frame for each step, and room for the reader's fingers in between.
    if (parts.length) requestAnimationFrame(() => setTimeout(step));
    else all();
  };
  // A link within the page leads to a place whose height must be right.
  addEventListener("hashchange", all);
  const callOff = whenQuiet(step);
  if (now) all();
  return () => {
    callOff();
    removeEventListener("hashchange", all);
    all();
    // Only with the page that has gone: to take it off a long one costs as much as styling it anew.
    delete page.veil;
  };
}

/** Like whenQuiet, but not before everything on the page has its true height. */
export function whenPlaced(f: () => void): () => void {
  if (!veiled) return whenQuiet(f);
  let callOff = () => {};
  const go = () => void (callOff = whenQuiet(f));
  addEventListener("unveiled", go, { once: true });
  return () => {
    removeEventListener("unveiled", go);
    callOff();
  };
}
