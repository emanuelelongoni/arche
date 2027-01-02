"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { A4, beads, C5, C6, D4, E8, E9, order, Q8, S3, V4 } from "./autos";
import "./aut.css";

const GROUPS = [V4, C5, C6, S3, D4, Q8, E8, E9, A4];

/** The parts of a group whose elements no symmetry can tell apart. */
export default function Beads() {
  const [i, go] = useState(0);
  const g = GROUPS[i];
  const parts = beads(g);
  return (
    <>
      <Choose names={GROUPS.map((x) => x.name)} at={i} on={go} label="Group" />
      <div className="beads">
        {parts.map((p) => (
          <span key={p[0]}>
            <b style={{ width: 26 + 11 * Math.sqrt(p.length), height: 26 + 11 * Math.sqrt(p.length) }}>{p.length}</b>
            <small>{p.map((x) => g.names[x]).join(", ")}</small>
            <small>order {order(g, p[0])}</small>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "4em" } as React.CSSProperties}>
        <p>
          {parts.map((p) => p.length).join(" + ")} = {g.names.length}. {parts.length === 2 ? "All elements except the identity are alike." : `There are ${parts.length} beads.`}
        </p>
      </div>
    </>
  );
}
