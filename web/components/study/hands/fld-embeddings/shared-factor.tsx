"use client";

import { poly } from "../fld-shared/four";
import { Choose, Scrub, kept } from "../kit";
import { derivative, roots, shared } from "./common";
import { raised } from "../fld-shared/raised";
import "../fld-shared/tables.css";

/** The coefficients of the reader's own polynomial of degree 4, the constant one first. */
const own = kept({ f: [1, 0, 2, 0, 1], p: 0 });
const GIVEN = [
  { name: "X⁴ + 2X² + 1", f: [1, 0, 2, 0, 1] },
  { name: "X⁴ + X + 1", f: [1, 1, 0, 0, 1] },
  { name: "X⁴ − X³ − 8X² + 12X", f: [0, 12, -8, -1, 1] },
  { name: "X⁴ + X² + 1", f: [1, 0, 1, 0, 1] },
];
const FIELDS = [0, 2, 3, 5];

/** A polynomial of the reader's own, over ℚ or modulo a prime, and what it shares with its derivative. */
export default function SharedFactor() {
  const { f, p } = own.use();
  const g = f.map((c) => (p ? ((c % p) + p) % p : c));
  const d = derivative(f, p);
  const h = shared(f, p);
  const deg = h.length - 1;
  const { found, all } = roots(h, p);
  const flat = d.every((c) => !c);
  const where = p ? `the integers modulo ${p}` : "ℚ";
  return (
    <>
      <p>
        Your polynomial:{" "}
        <span className="four">
          <span>{raised("X⁴")}</span>
          {[3, 2, 1, 0].map((i) => (
            <span key={i}>
              {f[i] < 0 ? " − " : " + "}
              <Scrub value={f[i]} min={-12} max={12} label={i ? `Coefficient of X to the ${i}` : "Constant coefficient"} show={(v) => Math.abs(v)} on={(v) => own.set({ f: f.map((c, j) => (j === i ? v : c)) })} />
              {["", "X", "X²", "X³"][i]}
            </span>
          ))}
        </span>
      </p>
      <Choose names={GIVEN.map((x) => raised(x.name))} at={GIVEN.findIndex((x) => x.f.join() === f.join())} on={(i) => own.set({ f: GIVEN[i].f })} label="A polynomial to begin with" />
      <Choose names={FIELDS.map((q) => (q ? `modulo ${q}` : "rational numbers"))} at={FIELDS.indexOf(p)} on={(i) => own.set({ p: FIELDS[i] })} label="Where the coefficients lie" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "11.5em" } as React.CSSProperties}>
        <p>
          <i className="keep">f = {raised(poly(g))}</i> and <i className="keep">f′ = {raised(poly(d))}</i>. What they have in common:
        </p>
        <p className="big">{deg ? raised(poly(h)) : "Only constants."}</p>
        <p>
          {!deg
            ? `So f has no multiple root, not over ${where} and not in any larger field. We have not looked for a root.`
            : flat
              ? "The derivative is 0, although f is not constant. So every root of f is multiple, in every field where it has one."
              : found.length
                ? `This vanishes at ${found.join(" and at ").replaceAll("-", "−")}${!all ? ", and at other numbers of a larger field," : ""} and there f has a multiple root.`
                : `This has ${p ? `no root modulo ${p}` : "no rational root"}. But in some larger field it has one, and there f has a multiple root. We have found this out without leaving ${where}.`}
        </p>
      </div>
    </>
  );
}
