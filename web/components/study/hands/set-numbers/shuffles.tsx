"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Layers } from "../set-maps/layers";
import { common, same, then, times, upTo, type Shuffle } from "./counting";

const PAIRS: { name: string; a: Shuffle; b: Shuffle }[] = [
  { name: "a, and twice a", a: [1, 2, 3, 0], b: [2, 3, 0, 1] },
  { name: "two that share a card", a: [1, 0, 2, 3], b: [0, 2, 3, 1] },
  { name: "two that share nothing", a: [1, 0, 2, 3], b: [0, 1, 3, 2] },
];
const CARDS = ["1", "2", "3", "4"];
const often = (n: number) => (n === 0 ? "not at all" : n === 1 ? "once" : n === 2 ? "twice" : `${n} times`);
const made = (name: string, i: number) => (i ? `done ${often(i)} it is ${name}` : `${name} moves nothing`);

/** Two shuffles of four cards, repeated and exchanged. */
export default function Shuffles() {
  const [{ a, b, m, n }, set] = useState({ a: PAIRS[1].a, b: PAIRS[1].b, m: 1, n: 1 });
  const put = (change: object) => set({ a, b, m, n, ...change });
  /** A shuffle stays a shuffle: the card that was at the new place goes to the old one. */
  const send = (p: Shuffle, i: number, y: number) => p.map((x) => (x === y ? p[i] : x === p[i] ? y : x));
  const [am, bn] = [times(a, m), times(b, n)];
  const [ab, ba] = [then(am, bn), then(bn, am)];
  const off = upTo(4).find((i) => ab[i] !== ba[i]);
  const always = same(then(a, b), then(b, a));
  const one = common(a, b);
  const row = (names: string[], says?: (i: number) => string) => ({ names, says });
  const picture = (p: Shuffle, name: string) => (
    <div>
      <p className="big">{name}</p>
      <Layers rows={[row(CARDS, (i) => `${name}: card ${i + 1}, goes to place ${p[i] + 1}`), row(CARDS)]} steps={[{ f: p }]} send={(i, y) => put({ [name]: send(p, i, y) })} pitch={136} drop={180} label={`The shuffle ${name}`} />
    </div>
  );
  return (
    <>
      <p>Two shuffles of four cards. Pull a card sideways to send it to another place.</p>
      <Choose names={PAIRS.map((p) => p.name)} at={PAIRS.findIndex((p) => same(p.a, a) && same(p.b, b))} on={(i) => put({ a: PAIRS[i].a, b: PAIRS[i].b })} label="Two shuffles" />
      <div className="duo duo--even">
        {picture(a, "a")}
        {picture(b, "b")}
      </div>
      <p>
        Do a <Scrub value={m} min={0} max={6} label="How often a" show={often} on={(v) => put({ m: v })} /> and b <Scrub value={n} min={0} max={6} label="How often b" show={often} on={(v) => put({ n: v })} />.
      </p>
      <div className="duo__say" style={{ "--say": "9.5em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{off === undefined ? "It does not matter which comes first." : `The order matters: card ${off + 1} goes to place ${ab[off] + 1} if a comes first, and to place ${ba[off] + 1} if b does.`}</p>
        <p>
          {off !== undefined
            ? "Your a and b are not repetitions of one thing. If they were, this could not happen."
            : !always
              ? same(am, upTo(4)) || same(bn, upTo(4))
                ? `But only because ${same(am, upTo(4)) ? "a" : "b"}, done like this, moves no card. Done once each, a and b do get into each other's way.`
                : "But only for these two numbers. Done once each, a and b do get into each other's way."
              : one
                ? `And it never can, however often you do each: both are repetitions of one shuffle, which sends the cards 1, 2, 3, 4 to the places ${one.c.map((x) => x + 1).join(", ")}. ${made("a", one.i).replace(/^d/, "D")}, and ${made("b", one.j)}.`
                : "Here the reason is another one, for there is no shuffle of which both are repetitions. Repetitions of one thing never get into each other's way, and some other things do not either."}
        </p>
      </div>
    </>
  );
}
