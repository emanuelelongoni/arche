"use client";

import Link from "next/link";
import { useEffect, useMemo, useRef, useState, type CSSProperties, type KeyboardEvent, type MouseEvent } from "react";
import type { Hinge as Titles } from "../../lib/faces/data";
import { onWidth, useData } from "./parts";
import "./hinge.css";

/** A word is a hinge if at least so many titles turn on it. */
const LEAST = 6;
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
  /** Letters that have room before the axis and from it on, and how many rows there are. */
  const [room, measure] = useState<[number, number, number] | null>(null);
  const focus = useRef<string | null>(null);

  useEffect(() => {
    if (!all) return;
    let here = true;
    const look = () => {
      if (!here) return;
      const sheet = box.current!;
      const letter = probe.current!.getBoundingClientRect().width / 10;
      const axis = probe.current!.offsetLeft;
      const edge = 8;
      measure([Math.floor((axis - edge) / letter), Math.floor((sheet.clientWidth - axis - edge) / letter), innerWidth < 700 ? 17 : 19]);
    };
    look();
    void document.fonts.ready.then(look);
    const leave = onWidth(box.current!, look);
    return () => {
      here = false;
      leave();
    };
  }, [all]);

  const word = turn?.word ?? got?.words[0] ?? "";
  const from = turn?.from;
  const rows = useMemo(() => {
    if (!all || !room) return [];
    const [left, right, many] = room;
    const own = from && all.get(word)?.find((r) => r.id === from.id);
    const fits = (r: Row) => r.place.at <= left && r.title.length - r.place.at <= right;
    const others = (all.get(word) ?? []).filter((r) => r.id !== own?.id && fits(r));
    others.sort((a, b) => mixed(word + a.id) - mixed(word + b.id));
    const shown = others.slice(0, many - (own ? 1 : 0));
    // The one that it was taken from keeps the very word that was pressed, and is set smaller if it has no room.
    if (own) shown.push({ ...own, place: { word, at: from.at } });
    return shown.sort((a, b) => after(a).localeCompare(after(b), "en"));
  }, [all, room, word, from]);

  useEffect(() => {
    if (!focus.current) return;
    box.current!.querySelector<HTMLElement>(`[data-id="${CSS.escape(focus.current)}"] a`)?.focus({ preventScroll: true });
    focus.current = null;
  }, [rows]);

  if (!got?.words.length || !all) return null;
  const hinges = (w: string) => (all.get(w)?.length ?? 0) >= LEAST;
  const press = (e: MouseEvent) => {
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
      <div ref={box} className="hinge__sheet" style={{ "--rows": room?.[2] ?? 1 } as CSSProperties} onClick={press}>
        <i className="hinge__axis" aria-hidden="true" />
        <span ref={probe} className="hinge__probe" aria-hidden="true">
          0000000000
        </span>
        <ul aria-label={`Titles with the word ${word}. The left and right arrow keys turn them to another word.`}>
          {rows.map((r, i) => {
            const { at } = r.place;
            const end = at + word.length;
            const small = room ? Math.min(1, room[0] / Math.max(1, at), room[1] / (r.title.length - at)) : 1;
            return (
              <li key={r.id} data-id={r.id} style={{ "--before": at, "--y": i, "--small": small } as CSSProperties}>
                <span aria-hidden="true">{words(r, 0, at)}</span>
                <Link href={`/atom/${r.id}`} prefetch={false} aria-label={r.title} onKeyDown={(e) => key(e, i)}>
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
