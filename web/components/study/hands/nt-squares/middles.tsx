"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { reach } from "./squares";
import "./squares.css";

const show = (v: number) => (v / 10).toFixed(1);

/** A point in a cell of one to four dimensions, and its distance to the corners and to the middle. */
export default function Middles() {
  const [x, setX] = useState([3, 4, 2, 5]);
  const [n, setN] = useState(4);
  const [both, setBoth] = useState(false);
  const { corner, middle } = reach(x.slice(0, n).map((v) => v / 10));
  const near = both ? Math.min(corner, middle) : corner;
  const bar = (name: string, v: number, off = false) => (
    <div className="sq__bar" data-off={off || undefined}>
      <span>{name}</span>
      <i>
        <u style={{ width: `${(100 * v) / 1.2}%` }} />
        <s />
      </i>
      <span>{v.toFixed(3)}</span>
    </div>
  );
  return (
    <>
      <Choose names={["1", "2", "3", "4"]} at={n - 1} on={(i) => setN(i + 1)} label="Dimensions" />
      <p>
        The point has the coordinates{" "}
        {x.slice(0, n).map((v, i) => (
          <span key={i}>
            {i > 0 && ", "}
            <Scrub value={v} min={0} max={10} label={`Coordinate ${i + 1}`} show={show} on={(w) => setX(x.map((o, j) => (j === i ? w : o)))} />
          </span>
        ))}
        . Drag them, and try to get as far away from the grid as you can.
      </p>
      {bar("nearest corner", corner)}
      {bar("middle", middle, !both)}
      <div className="choose">
        <button type="button" aria-pressed={both} onClick={() => setBoth(!both)}>
          Admit the middle
        </button>
      </div>
      <p aria-live="polite">
        The nearest point of the grid is {near.toFixed(3)} away. {near < 0.9995 ? "This is less than 1." : "This is exactly 1."}
        {n === 4 && (near < 0.9995 ? " If a quotient of quaternions lies here, the remainder is smaller than the divisor." : " If a quotient of quaternions lies here, the remainder is as large as the divisor.")}
      </p>
    </>
  );
}
