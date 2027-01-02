"use client";

import Link from "next/link";
import { useLayoutEffect, useRef, useState } from "react";
import type { Formula } from "../../lib/faces/data";
import { onWidth, useData } from "./parts";
import "./formulas.css";

interface Row {
  size: number;
  of: { i: number; width: number }[];
}
/** How many stand in a row, in turn. A row whose print would be too small gives one up to the next. */
function setRows(widths: number[], room: number, phone: boolean): Row[] {
  const turns = phone ? [1, 1, 1, 2, 1] : [2, 3, 1, 3, 2, 4];
  const [gap, least, most] = phone ? [26, 21, 120] : [54, 34, 330];
  const left = widths.map((_, i) => i);
  const rows: Row[] = [];
  while (left.length) {
    const row = left.splice(0, turns[rows.length % turns.length]);
    const size = () => (room - gap * (row.length - 1)) / row.reduce((sum, i) => sum + widths[i], 0);
    while (row.length > 1 && size() < least) left.unshift(row.pop()!);
    const s = Math.min(size(), most);
    rows.push({ size: s, of: row.map((i) => ({ i, width: widths[i] * s })) });
  }
  return rows;
}

/** Nothing but formulas, each row as wide as the sheet. */
export default function Formulas() {
  const all = useData<Formula[]>("formulas");
  const box = useRef<HTMLDivElement>(null);
  const probe = useRef<HTMLDivElement>(null);
  const [rows, setAll] = useState<Row[]>([]);
  // A layout effect, since only its clean-up comes before the elements leave the page.
  useLayoutEffect(() => {
    if (!all) return;
    let here = true;
    const set = () => {
      if (!here) return;
      const widths = [...probe.current!.children].map((e) => e.getBoundingClientRect().width / 100);
      setAll(setRows(widths, box.current!.clientWidth, innerWidth < 700));
    };
    set();
    // The letters of the formulas are fetched when the first of them stands here, and then all widths are others.
    void document.fonts.ready.then(set);
    const leave = onWidth(box.current!, set);
    return () => {
      here = false;
      leave();
    };
  }, [all]);
  if (!all) return null;
  return (
    <div ref={box} className="formulas">
      <div ref={probe} className="formulas__probe" aria-hidden="true">
        {all.map((f) => (
          <span key={f.id} dangerouslySetInnerHTML={{ __html: f.html }} />
        ))}
      </div>
      {rows.map((row) => (
        <div key={row.of[0].i} className="formulas__row">
          {row.of.map(({ i, width }) => (
            <Link key={i} href={`/atom/${all[i].id}`} prefetch={false} style={{ width }}>
              <span style={{ fontSize: row.size * 0.995 }} dangerouslySetInnerHTML={{ __html: all[i].html }} />
              <small>{all[i].title}</small>
            </Link>
          ))}
        </div>
      ))}
    </div>
  );
}
