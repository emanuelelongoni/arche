"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { all, dihedral, even, solutions, type Perm } from "./groups";
import "./presentations.css";

const LISTS = [
  { name: "xyx = yxy", rule: "abaBAB" },
  { name: "a² = b³", rule: "aaBBB" },
  { name: "a² = b⁵", rule: "aaBBBBB" },
  { name: "a² = b⁹", rule: "aaBBBBBBBBB" },
];
const GROUPS: { name: string; make: () => Perm[] }[] = [
  { name: "D₃", make: () => dihedral(3) },
  { name: "D₅", make: () => dihedral(5) },
  { name: "D₉", make: () => dihedral(9) },
  { name: "A₄", make: () => even(4) },
  { name: "S₄", make: () => all(4) },
  { name: "A₅", make: () => even(5) },
];
const known = new Map<string, number>();
const onto = (l: number, g: number) => {
  const key = `${l},${g}`;
  if (!known.has(key)) {
    const group = GROUPS[g].make();
    known.set(key, solutions([LISTS[l].rule], group).filter((s) => s.size === group.length).length);
  }
  return known.get(key)!;
};

/** The reader has homomorphisms counted, and looks for a group that tells two lists apart. */
export default function Onto() {
  const [pair, setPair] = useState([0, 1]);
  const [asked, setAsked] = useState<number[]>([]);
  const pairs = useMemo(() => LISTS.flatMap((_, i) => LISTS.slice(i + 1).map((_, j) => [i, i + 1 + j])), []);
  const rows = asked.map((g) => ({ g, n: pair.map((l) => onto(l, g)) }));
  const apart = rows.find(({ n }) => n[0] !== n[1]);
  return (
    <>
      <p>Choose two lists. Then choose a finite group, and all homomorphisms onto it are counted. Do they tell the two lists apart?</p>
      <Choose
        names={pairs.map(([i, j]) => `${LISTS[i].name}  and  ${LISTS[j].name}`)}
        at={pairs.findIndex(([i, j]) => i === pair[0] && j === pair[1])}
        on={(k) => {
          setPair(pairs[k]);
          setAsked([]);
        }}
        label="The two lists"
      />
      <table className="rows rows--wide">
        <thead>
          <tr>
            <th scope="col">homomorphisms onto</th>
            {GROUPS.map((g) => <th key={g.name} scope="col">{g.name}</th>)}
          </tr>
        </thead>
        <tbody>
          {pair.map((l, r) => (
            <tr key={l}>
              <th scope="row"><i>{LISTS[l].name}</i></th>
              {GROUPS.map((g, i) => (
                <td key={g.name}>
                  {asked.includes(i) ? onto(l, i) : r === 0 ? <button type="button" aria-label={`Count the homomorphisms onto ${g.name}`} onClick={() => setAsked([...asked, i])}>?</button> : ""}
                </td>
              ))}
            </tr>
          ))}
        </tbody>
      </table>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        {apart ? (
          <>
            <p className="big">The two groups are not isomorphic.</p>
            <p>
              The numbers of homomorphisms onto {GROUPS[apart.g].name} are {apart.n[0]} and {apart.n[1]}. For isomorphic groups they would be equal.
            </p>
          </>
        ) : (
          <p>
            {!rows.length
              ? "D₃, D₅ and D₉ are the symmetries of the regular polygons with 3, 5 and 9 corners. A₄ and A₅ are the even permutations of four and five points, and S₄ consists of all permutations of four points."
              : rows.length < GROUPS.length
                ? "So far the numbers agree. This does not prove that the groups are isomorphic. Ask for another group."
                : "All six numbers agree. This alone does not prove that the groups are isomorphic. But there is a way from one list to the other, and it proves that they describe the same group."}
          </p>
        )}
      </div>
    </>
  );
}
