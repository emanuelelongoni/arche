"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { upTo } from "./groups";
import { Places } from "./rows";
import { count } from "./said";
import { allowed, begun, left } from "./squares";
import { bracketsMatter, type Table } from "./tables";

const NAMES = [..."eabcdf"];
const FIVE = ["eabcd", "aecdb", "bdeac", "cbdea", "dcabe"].map((r) => [...r].map((x) => NAMES.indexOf(x)));
const given = (n: number, ...places: [number, number, number][]) => begun(n).map((r, i) => r.map((v, j) => places.find(([a, b]) => a === i && b === j)?.[2] ?? v));
const GIVEN: { name: string; t: Table }[] = [
  { name: "five symbols", t: begun(5) },
  { name: "five, with aa = e", t: given(5, [1, 1, 0]) },
  { name: "the table above", t: FIVE },
  { name: "four symbols", t: begun(4) },
  { name: "six symbols", t: begun(6) },
];

function Full({ t }: { t: Table }) {
  const x = (i: number) => NAMES[i];
  const wrong = bracketsMatter(t);
  if (wrong) {
    const [a, b, c] = wrong;
    return (
      <p>
        It does not belong to a group: ({x(a)}{x(b)}){x(c)} = {x(t[t[a][b]][c])}, but {x(a)}({x(b)}{x(c)}) = {x(t[a][t[b][c]])}.
      </p>
    );
  }
  const own = upTo(t.length).filter((i) => i && t[i][i] === 0).length;
  const mirror = t.every((r, i) => r.every((v, j) => v === t[j][i]));
  return (
    <p>
      It belongs to a group, for the brackets never matter. Besides e, {own ? count(own, "element has", "elements have") : "no element has"} the square e. {mirror ? "The mirror changes nothing: the group is abelian." : "The mirror changes the table: the group is not abelian."}
    </p>
  );
}

/** A table that the reader fills in: how many tables are still possible, how many of them belong to groups, and what stands in all of them. */
export default function OwnSquare() {
  const [t, put] = useState(GIVEN[0].t);
  const n = t.length;
  const { all, groups, common } = left(t);
  const pale = common.flat().filter((v) => v >= 0).length;
  const full = t.every((r) => r.every((v) => v >= 0));
  // The next symbol that may stand there, and after the last one an empty place.
  const turn = (i: number, j: number) => {
    const may = allowed(t, i, j);
    const next = may.find((v) => v > t[i][j]) ?? -1;
    put(t.map((r, k) => r.map((v, l) => (k === i && l === j ? next : v))));
  };
  return (
    <>
      <p>
        A table with <Scrub value={n} min={1} max={6} px={30} label="Number of symbols" on={(v) => put(begun(v))} /> {n === 1 ? "symbol" : "symbols"}. Touch a place, again and again, to see what may stand there.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.t) === String(t))} on={(i) => put(GIVEN[i].t)} label="A table to begin with" />
      <div className="duo">
        <div style={{ minHeight: 330 }}>
          <Places
            cols={NAMES.slice(0, n)}
            rows={NAMES.slice(0, n)}
            corner=""
            look={(i, j) => (i && j ? (t[i][j] >= 0 ? "on" : common[i][j] >= 0 ? "soft" : undefined) : "none")}
            pick={(i, j) => i && j && turn(i, j)}
            label="The table"
          >
            {(i, j) => NAMES[t[i][j] >= 0 ? t[i][j] : common[i][j]] ?? ""}
          </Places>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{full ? "The table is full." : all.length ? `${all.length === 1 ? "One table is" : `${all.length} tables are`} possible from here.` : "From here no table can be completed."}</p>
          {all.length === 1 ? (
            <Full t={all[0]} />
          ) : all.length ? (
            <p>{groups === all.length ? "All of them belong to groups." : groups ? `Only ${groups} of them ${groups === 1 ? "belongs to a group" : "belong to groups"}.` : "None of them belongs to a group."}</p>
          ) : (
            <p>No symbol stands twice in a row or a column so far, and yet the rest does not fit. Empty a place again.</p>
          )}
          {!full && pale > 0 && <p>{all.length === 1 ? "The amber symbols are decided by the dark ones." : `${pale === 1 ? "The amber symbol stands" : "The amber symbols stand"} in every one of them.`}</p>}
        </div>
      </div>
    </>
  );
}
