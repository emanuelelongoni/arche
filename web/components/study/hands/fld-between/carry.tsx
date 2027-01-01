"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { FIELDS, SYMMETRIES, after, carried, no, undo } from "./between";
import { Diagram } from "./diagram";
import "./between.css";

const MOVES = [1, 2, 4, 5];
const SHORT = ["identity", "quarter turn", "half turn", "three-quarter turn", "reflection fixing c", "reflection exchanging c and ic", "reflection fixing ic", "reflection exchanging c and −ic"];

/** The reader carries the ten fields with one symmetry and compares with the conjugation of the groups. */
export default function Carry() {
  const [i, setI] = useState(0);
  const [f, setF] = useState(1);
  const s = SYMMETRIES[MOVES[i]];
  const to = carried(s, f);
  const arrows = FIELDS.flatMap((_, k): [number, number][] => (carried(s, k) > k ? [[k, carried(s, k)]] : []));
  const group = FIELDS[f].group;
  const own = SYMMETRIES.filter((t) => carried(t, f) === f).length / group.length;
  const copies = new Set(SYMMETRIES.map((t) => carried(t, f))).size;
  const name = (k: number) => (k === 0 ? "L" : k === 9 ? "ℚ" : `ℚ(${FIELDS[k].name})`);
  const g = group.length === 2 ? group[1] : 0;
  return (
    <>
      <Choose names={MOVES.map((k) => SHORT[k])} at={i} on={setI} label="The symmetry" />
      <p>Tap a field to see where the symmetry carries it.</p>
      <Diagram on={[...new Set([f, to])]} arrows={arrows} tap={setF} says="The ten fields. Arrows join the fields that the symmetry exchanges" />
      <div aria-live="polite">
        <p className="big">
          {to === f ? `${name(f)} is carried to itself.` : `${name(f)} is carried to ${name(to)}.`}
        </p>
        <p>
          {g > 0 ? `The group of ${name(f)} consists of the identity and the ${SHORT[g]}. Conjugation turns this into the ${SHORT[no(after(after(s, SYMMETRIES[g]), undo(s)))]}, which with the identity forms the group of ${name(to)}. ` : ""}
          {name(f)} has the degree {8 / group.length} = {own} {own === 1 ? "symmetry" : "symmetries"} · {copies} {copies === 1 ? "copy" : "copies"}.
        </p>
      </div>
    </>
  );
}
