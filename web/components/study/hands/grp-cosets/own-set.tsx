"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { D4, S3, all, at, clock, generated, inverse, isSubgroup, meet, products, same, size, sorted, translates, type Group } from "./groups";
import { El, PickSet, Pieces } from "./parts";
import { count, list, tight } from "./said";
import "./own-set.css";

/** The reader's own subset S of a group, and an element a by which it is moved. */
interface Mine {
  which: number;
  s: number[];
  a: number;
}
const GROUPS: { g: Group; name: string; s: number[]; a: number }[] = [
  { g: clock(12), name: "clock with 12 hours", s: [0, 1, 4], a: 1 },
  { g: S3, name: "permutations of 1, 2, 3", s: [0, at(S3, "(1 2)")], a: at(S3, "(1 3)") },
  { g: D4, name: "symmetries of a square", s: [0, 4, 2], a: 1 },
];
const own = kept<Mine>({ which: 0, s: GROUPS[0].s, a: GROUPS[0].a });


function Moves({ g, s }: { g: Group; s: number[] }) {
  const t = translates(g, s);
  const [i, j] = t.flatMap((_, i) => t.slice(0, i).map((_, j) => [j, i])).find(([i, j]) => meet(t[i].set, t[j].set).length) ?? [-1, -1];
  const n = (x: number) => g.names[x];
  const move = (a: number) => (g.sum ? `${n(a)} + S` : n(a) === "e" ? "S" : `${n(a)}S`);
  const each = (t.length * s.length) / size(g);
  return (
    <>
      <p className="big">{s.length ? `${count(t.length, "translate")}, ${t.length === 1 ? "with" : "each with"} ${count(s.length, "element")}.` : "The empty set stays where it is."}</p>
      {s.length > 0 && (
        <p>
          {i < 0
            ? `${t.length === 1 ? "It is the whole group." : "No two of them overlap, and nothing is left over."} ${size(g)} = ${t.length} · ${s.length}.`
            : `They overlap: ${move(t[i].names[0])} and ${move(t[j].names[0])} are different, but both contain ${list(g, meet(t[i].set, t[j].set), 4)}.`}
        </p>
      )}
      {i >= 0 && <p>Still, each element of the group lies in the same number of translates, here in {each}.</p>}
    </>
  );
}

function Names({ g, s, a }: { g: Group; s: number[]; a: number }) {
  const n = (x: number) => g.names[x];
  const [set, h] = [products(g, [a], s), isSubgroup(g, s)];
  const names = all(g).filter((b) => same(products(g, [b], s), set));
  const move = (b: number) => (g.sum ? `${n(b)} + S` : `${n(b)} · S`);
  const [lost, idle] = [set.find((x) => !names.includes(x)), names.find((x) => !set.includes(x))];
  return (
    <>
      <p className="big">
        {s.length ? `${move(a)} has ${count(set.length, "element")} and ${count(names.length, "name")}.` : "The empty set has every name, and no element."}
      </p>
      {s.length > 0 && (
        <p>
          {lost === undefined && idle === undefined
            ? `Its names are exactly its elements, ${list(g, names)}. Take any of them and you get the same set.`
            : lost !== undefined
              ? `${n(lost)} is one of its elements, but ${move(lost)} is another set: it contains ${n(products(g, [lost], s).find((x) => !set.includes(x))!)}. So it is not named by each of its elements.`
              : `${n(idle!)} is a name of it, but does not lie in it.`}
        </p>
      )}
      <p>{h ? "S is a subgroup, and the criterion holds for each a." : s.length && isSubgroup(g, products(g, [inverse(g, s[0])], s)) ? "S is not a subgroup, but a coset of one, without the identity." : "S is not a subgroup."}</p>
    </>
  );
}

/** A subset of a group: all its translates (`moves`), or one translate and its names (`names`). */
export default function OwnSet({ show = "moves" }: { show?: "moves" | "names" }) {
  const { which, s, a } = own.use();
  const g = GROUPS[which].g;
  const [set, sub] = [products(g, [a], s), isSubgroup(g, s)];
  const names = all(g).filter((b) => same(products(g, [b], s), set));
  return (
    <>
      <Choose names={GROUPS.map((q) => q.name)} at={which} on={(i) => own.set({ which: i, s: GROUPS[i].s, a: GROUPS[i].a })} label="Which group" />
      <PickSet g={g} name="S" set={s} look="on" on={(y) => own.set({ s: s.includes(y) ? s.filter((z) => z !== y) : sorted([...s, y]) })} />
      <p className="cels__fill lab">
        {show === "moves" ? (
          "Put elements in and take them out. Each row below is S, multiplied by one element from the left."
        ) : sub ? (
          "Put elements in and take them out."
        ) : (
          <button type="button" className="btn" onClick={() => own.set({ s: generated(g, s) })}>
            Fill it up to a subgroup
          </button>
        )}
      </p>
      <div className="duo">
        {show === "moves" ? (
          <div className="moved" role="img" aria-label={`The translates: ${translates(g, s).map((t) => list(g, t.set, 12)).join("; ")}`} style={{ "--n": size(g) } as CSSProperties}>
            <i />
            {g.names.map((_, x) => (
              <i key={x}>{tight(g, x)}</i>
            ))}
            {translates(g, s).map((t) => [
              <i key={`n${t.names[0]}`}>{g.sum ? `${g.names[t.names[0]]} +` : tight(g, t.names[0])}</i>,
              ...g.names.map((_, x) => <b key={`${t.names[0]},${x}`} data-in={t.set.includes(x) || undefined} />),
            ])}
          </div>
        ) : (
          <Pieces all={[set, all(g).filter((x) => !set.includes(x))].filter((p) => p.length)} label="Touch the element by which S is multiplied" under={`Green: the elements of ${g.sum ? "a + S" : "aS"}. With a ring: its names. Touch an element to take it for a.`} off={(p) => !set.includes(p[0])}>
            {(x) => <El key={x} g={g} x={x} look={set.includes(x) ? "on" : undefined} ring={names.includes(x)} pressed={x === a} label={`Multiply by ${g.names[x]}`} on={() => own.set({ a: x })} />}
          </Pieces>
        )}
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "moves" ? "12em" : "14em" } as CSSProperties}>
          {show === "moves" ? <Moves g={g} s={s} /> : <Names g={g} s={s} a={a} />}
        </div>
      </div>
    </>
  );
}
