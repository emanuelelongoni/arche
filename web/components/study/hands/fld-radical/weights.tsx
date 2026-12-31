"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { mod } from "./radical";
import "./radical.css";

const W = ["", "ω", "ω²"];
const cell = (c: number, e: number) => (c === 0 ? "0" : `${Math.abs(c) === 1 && e ? (c < 0 ? "−" : "") : signed(c)}${W[e]}`);
const NAMES = ["1", "∛2", "∛4"];

/** A number of ℚ(ω, ∛2) with three parts, its images under σ, and a sum of them with weights that keeps one part. */
export default function Weights() {
  const [c, put] = useState([1, 2, -1]);
  const [k, choose] = useState(0);
  const rows = [0, 1, 2].map((j) => ({ weight: mod(-k * j, 3), cells: c.map((v, i) => ({ v, e: mod(i * j - k * j, 3) })) }));
  return (
    <>
      <p className="rad-eq">
        <i>b</i> ={" "}
        {c.map((v, i) => (
          <span key={i}>
            {i > 0 && " + "}
            <Scrub value={v} min={-5} max={5} label={`The part at ${NAMES[i]}`} on={(n) => put(c.map((w, j) => (j === i ? n : w)))} />
            {i > 0 && ` · ${NAMES[i]}`}
          </span>
        ))}
      </p>
      <p>The symmetry σ fixes ω and multiplies ∛2 by ω, and so ∛4 by ω². Choose the weights.</p>
      <Choose names={["1, 1, 1", "1, ω², ω", "1, ω, ω²"]} at={k} on={choose} label="The weights of b, σ(b) and σ²(b)" />
      <table className="rad-table" aria-live="polite">
        <thead>
          <tr><td />{NAMES.map((n) => <th key={n} scope="col">{n}</th>)}</tr>
        </thead>
        <tbody>
          {rows.map((r, j) => (
            <tr key={j}>
              <th scope="row">{W[r.weight]}{r.weight ? " " : ""}{["b", "σ(b)", "σ²(b)"][j]}</th>
              {r.cells.map((x, i) => <td key={i}>{cell(x.v, x.e)}</td>)}
            </tr>
          ))}
          <tr className="rad-table__sum">
            <th scope="row">sum</th>
            {c.map((v, i) => <td key={i} data-on={(i === k && v !== 0) || undefined}>{i === k ? signed(3 * v) : "0"}</td>)}
          </tr>
        </tbody>
      </table>
      <p className="big">{c[k] === 0 ? "The sum is 0. This number has no part here. Give it one." : k === 0 ? "The sum lies in the base. σ leaves it alone." : `The sum is ${signed(3 * c[k])} · ${NAMES[k]}. σ multiplies it by ${W[k]}.`}</p>
      <p>In each of the other two columns the weight of a row is multiplied by the factor that comes from the symmetry. This gives 1, ω, ω² in some order, and their sum is 0.</p>
    </>
  );
}
