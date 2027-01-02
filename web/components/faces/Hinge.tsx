"use client";

import Link from "next/link";
import { useEffect, useLayoutEffect, useMemo, useRef, useState, type CSSProperties, type KeyboardEvent, type MouseEvent } from "react";
import type { Hinge as Titles } from "../../lib/faces/data";
import { onWidth, useData } from "./parts";
import "./hinge.css";

/** A word is a hinge if at least so many titles turn on it. */
const LEAST = 6;
/** Where the word stands, as a part of the width, if nothing moves it. */
const AXIS = 0.44;
const EDGE = 8;
/** No title is set smaller than this part of the others. */
const SMALLEST = 0.8;
const WORD = /[\p{L}\p{N}]+(?:[’'-][\p{L}\p{N}]+)*/gu;

interface Place {
  word: string;
  at: number;
}
interface Title {
  id: string;
  title: string;
  places: Place[];
}
/** A title and the place in it that stands on the axis. */
interface Row extends Title {
  place: Place;
}
/** What is shown: a word, and the title that somebody took it from. */
interface Turn {
  word: string;
  from?: { id: string; at: number };
}

/** All titles under each of their words. */
function indexed({ titles }: Titles) {
  const all = new Map<string, Row[]>();
  for (const [id, title] of titles) {
    const places = [...title.matchAll(WORD)].map((m) => ({ word: m[0].toLowerCase(), at: m.index }));
    const seen = new Set<string>();
    for (const place of places) {
      if (seen.has(place.word)) continue;
      seen.add(place.word);
      (all.get(place.word) ?? all.set(place.word, []).get(place.word)!).push({ id, title, places, place });
    }
  }
  return all;
}
const mixed = (s: string) => [...s].reduce((h, c) => Math.imul(h ^ c.charCodeAt(0), 16777619) >>> 0, 2166136261);
const after = (r: Row) => r.title.slice(r.place.at).toLowerCase();

/** Titles of the catalogue, one under the other, that all have one word in common, and it stands in the same place in each. A press on another word turns everything to that one. */
export default function Hinge() {
  const got = useData<Titles>("hinge");
  const all = useMemo(() => (got ? indexed(got) : null), [got]);
  const box = useRef<HTMLDivElement>(null);
  const probe = useRef<HTMLSpanElement>(null);
  const [turn, set] = useState<Turn | null>(null);
  /** The width of a letter, how many of them a row has room for, and how many rows there are. */
  const [room, measure] = useState<{ letter: number; wide: number; many: number } | null>(null);
  const focus = useRef<string | null>(null);

  // A layout effect, since only its clean-up comes before the elements leave the page.
  useLayoutEffect(() => {
    if (!all?.size || !got?.words.length) return;
    let here = true;
    const look = () => {
      if (!here) return;
      const sheet = box.current!;
      const letter = probe.current!.getBoundingClientRect().width / 10;
      measure({ letter, wide: (sheet.clientWidth - 2 * EDGE) / letter, many: innerWidth < 700 ? 17 : 19 });
    };
    look();
    void document.fonts.ready.then(look);
    const leave = onWidth(box.current!, look);
    return () => {
      here = false;
      leave();
    };
  }, [all, got]);

  const word = turn?.word ?? got?.words[0] ?? "";
  const from = turn?.from;
  const { rows, axis } = useMemo(() => {
    if (!all || !room) return { rows: [], axis: 0 };
    const { wide, many } = room;
    const own = from && all.get(word)?.find((r) => r.id === from.id);
    // The axis moves as far as the title needs it from which the word was taken.
    const axis = Math.max(SMALLEST * (from && own ? from.at : 0), Math.min(AXIS * wide, wide - SMALLEST * (from && own ? own.title.length - from.at : 0)));
    const size = (r: Row) => Math.min(1, axis / Math.max(1, r.place.at), (wide - axis) / (r.title.length - r.place.at));
    const others = (all.get(word) ?? []).filter((r) => r.id !== own?.id && size(r) >= SMALLEST);
    // First those that need no smaller letters.
    others.sort((a, b) => Number(size(b) === 1) - Number(size(a) === 1) || mixed(word + a.id) - mixed(word + b.id));
    const shown = others.slice(0, many - (own ? 1 : 0));
    // The one that it was taken from keeps the very word that was pressed, and is set smaller if it has no room.
    if (own) shown.push({ ...own, place: { word, at: from.at } });
    shown.sort((a, b) => after(a).localeCompare(after(b), "en"));
    return { rows: shown.map((r) => ({ ...r, size: size(r) })), axis };
  }, [all, room, word, from]);

  useEffect(() => {
    if (!focus.current) return;
    box.current!.querySelector<HTMLElement>(`[data-id="${CSS.escape(focus.current)}"] a`)?.focus({ preventScroll: true });
    focus.current = null;
  }, [rows]);

  if (!got?.words.length || !all) return null;
  const hinges = (w: string) => (all.get(w)?.length ?? 0) >= LEAST;
  const press = (e: MouseEvent) => {
    if (e.detail > 1) return;
    const w = (e.target as Element).closest<HTMLElement>("[data-at]");
    const id = w?.closest<HTMLElement>("[data-id]")?.dataset.id;
    if (w && id) set({ word: w.dataset.word!, from: { id, at: Number(w.dataset.at) } });
  };
  /** Up and down go from title to title; left and right turn it to the next word of the same title. */
  const key = (e: KeyboardEvent, i: number) => {
    if (e.altKey || e.ctrlKey || e.metaKey) return;
    const [down, along] = [{ ArrowDown: 1, ArrowUp: -1 }[e.key], { ArrowRight: 1, ArrowLeft: -1 }[e.key]];
    if (!down && !along) return;
    e.preventDefault();
    if (down) return box.current!.querySelectorAll<HTMLElement>("li a")[i + down]?.focus();
    const { id, places, place } = rows[i];
    const way = along === 1 ? places.filter((p) => p.at > place.at) : places.filter((p) => p.at < place.at).reverse();
    const next = way.find((p) => p.word !== word && hinges(p.word));
    if (!next) return;
    focus.current = id;
    set({ word: next.word, from: { id, at: next.at } });
  };
  const words = (r: Row, begin: number, end: number) => {
    const out = [];
    let at = begin;
    for (const p of r.places) {
      if (p.at < begin || p.at >= end || p.word === word || !hinges(p.word)) continue;
      const stop = p.at + p.word.length;
      out.push(
        r.title.slice(at, p.at),
        <span key={p.at} data-at={p.at} data-word={p.word}>
          {r.title.slice(p.at, stop)}
        </span>,
      );
      at = stop;
    }
    return [...out, r.title.slice(at, end)];
  };
  return (
    <div className="hinge" style={{ "--long": word.length } as CSSProperties}>
      <div ref={box} className="hinge__sheet" style={{ "--rows": room?.many ?? 1, "--axis": room ? `${EDGE + axis * room.letter}px` : undefined } as CSSProperties} onClick={press}>
        <i className="hinge__axis" aria-hidden="true" />
        <span ref={probe} className="hinge__probe" aria-hidden="true">
          0000000000
        </span>
        <ul aria-label={`Titles with the word ${word}`}>
          {rows.map((r, i) => {
            const { at } = r.place;
            const end = at + word.length;
            return (
              <li key={r.id} data-id={r.id} style={{ "--before": at, "--y": i, "--small": r.size } as CSSProperties}>
                <span aria-hidden="true">{words(r, 0, at)}</span>
                <Link href={`/atom/${r.id}`} prefetch={false} aria-label={r.title} onClick={(e) => e.detail > 1 && e.preventDefault()} onKeyDown={(e) => key(e, i)}>
                  {r.title.slice(at, end)}
                </Link>
                <span aria-hidden="true">{words(r, end, r.title.length)}</span>
              </li>
            );
          })}
        </ul>
      </div>
      <div className="hinge__words" role="group" aria-label="Words">
        {got.words.map((w) => (
          <button key={w} type="button" aria-pressed={w === word} onClick={() => set({ word: w })}>
            {w}
          </button>
        ))}
      </div>
      <p className="hinge__now" role="status">
        {turn && word}
      </p>
    </div>
  );
}
