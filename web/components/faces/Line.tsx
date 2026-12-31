"use client";

import Link from "next/link";
import { useEffect, useMemo, useRef } from "react";
import type { Line as Proof } from "../../lib/faces/data";
import { onSize, useData } from "./parts";
import "./line.css";

/** The same proof twice, with each word and each formula in a span of its own: large with its links, and small without them. */
function inWords(html: string) {
  const doc = new DOMParser().parseFromString(html, "text/html");
  let n = 0;
  const span = () => {
    const s = doc.createElement("span");
    s.dataset.w = String(n++);
    return s;
  };
  const walk = (node: Node) => {
    for (const c of [...node.childNodes]) {
      if (c instanceof Element) {
        if (!c.classList.contains("katex")) walk(c);
        else {
          const s = span();
          c.replaceWith(s);
          s.append(c);
        }
      } else if (c.nodeType === Node.TEXT_NODE)
        (c as Text).replaceWith(
          ...c.textContent!.split(/(\s+)/).map((word) => {
            if (!word.trim()) return word;
            const s = span();
            s.textContent = word;
            return s;
          }),
        );
    }
  };
  walk(doc.body);
  const large = doc.body.innerHTML;
  for (const a of doc.querySelectorAll("a")) {
    const u = doc.createElement("u");
    u.append(...a.childNodes);
    a.replaceWith(u);
  }
  return { large, small: doc.body.innerHTML };
}

/** A whole proof in one line, and the same proof small under it, which shows where one is and leads there. */
export default function Line() {
  const got = useData<Proof | null>("line");
  const words = useMemo(() => got && inWords(got.html), [got]);
  const line = useRef<HTMLDivElement>(null);
  const small = useRef<HTMLDivElement>(null);
  useEffect(() => {
    if (!words) return;
    const [room, map] = [line.current!, small.current!];
    const [large, little] = [room, map].map((e) => [...e.querySelectorAll<HTMLElement>("[data-w]")]);
    let from: number[] = [];
    let was = room.scrollWidth;
    let asked = 0;
    let here = true;
    const show = () => {
      asked = 0;
      const [a, b] = [room.scrollLeft, room.scrollLeft + room.clientWidth];
      little.forEach((e, i) => e.classList.toggle("is-on", from[i] < b - 4 && (from[i + 1] ?? room.scrollWidth) > a + 4));
    };
    const measure = () => {
      if (!here) return;
      was = room.scrollWidth;
      const left = room.getBoundingClientRect().left - room.scrollLeft;
      from = large.map((e) => e.getBoundingClientRect().left - left);
      show();
    };
    measure();
    void document.fonts.ready.then(measure);
    const leave = onSize(room, () => {
      // The same place in the proof, though all letters are of another size.
      const at = room.scrollLeft / was;
      was = room.scrollWidth;
      room.scrollLeft = at * was;
      measure();
    });
    room.onscroll = () => (asked ||= requestAnimationFrame(show));
    room.onkeydown = (e) => {
      const by = { ArrowLeft: -0.5, ArrowRight: 0.5 }[e.key];
      if (!by || e.altKey || e.ctrlKey || e.metaKey) return;
      e.preventDefault();
      room.scrollLeft += by * room.clientWidth;
    };
    // A finger scrolls it anyway; a mouse takes hold of it.
    let held: { x: number; at: number; moved: boolean } | null = null;
    room.onpointerdown = (e) => {
      if (e.pointerType === "mouse" && e.button === 0) held = { x: e.clientX, at: room.scrollLeft, moved: false };
    };
    const move = (e: PointerEvent) => {
      if (!held) return;
      held.moved ||= Math.abs(e.clientX - held.x) > 5;
      if (held.moved) room.scrollLeft = held.at - (e.clientX - held.x);
    };
    const drop = () => setTimeout(() => (held = null));
    room.ondragstart = (e) => e.preventDefault();
    room.addEventListener("click", (e) => held?.moved && (e.preventDefault(), e.stopPropagation()), true);
    addEventListener("pointermove", move);
    addEventListener("pointerup", drop);
    addEventListener("pointercancel", drop);
    map.onclick = (e) => {
      const w = (e.target as Element).closest<HTMLElement>("[data-w]");
      if (w) room.scrollLeft = from[Number(w.dataset.w)] - 0.04 * room.clientWidth;
    };
    return () => {
      here = false;
      cancelAnimationFrame(asked);
      leave();
      removeEventListener("pointermove", move);
      removeEventListener("pointerup", drop);
      removeEventListener("pointercancel", drop);
    };
  }, [words]);
  if (!got || !words) return null;
  return (
    <div className="line">
      <p className="line__of">
        <Link href={`/atom/${got.theorem.id}`} prefetch={false}>
          {got.theorem.title}
        </Link>
        <Link href={`/atom/${got.proof.id}`} prefetch={false}>
          {got.proof.title}
        </Link>
      </p>
      <div ref={line} className="line__large" tabIndex={0} role="region" aria-label={got.proof.title} dangerouslySetInnerHTML={{ __html: words.large }} />
      <div ref={small} className="line__small" aria-hidden="true" dangerouslySetInnerHTML={{ __html: words.small }} />
    </div>
  );
}
