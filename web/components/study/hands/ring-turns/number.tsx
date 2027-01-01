"use client";

import { Scrub } from "../kit";
import { raised } from "../ring-shared/parts";
import { factorOf, type Direction, type G } from "./directions";

/** A Gaussian integer whose two parts can be pulled. */
export const Pulled = ({ z, name, on }: { z: G; name: string; on: (z: G) => void }) => (
  <span style={{ whiteSpace: "nowrap" }}>
    <Scrub value={z[0]} min={-9} max={9} px={18} label={`Steps forward, ${name}`} on={(v) => on([v, z[1]])} /> + <Scrub value={z[1]} min={-9} max={9} px={18} label={`Steps to the left, ${name}`} on={(v) => on([z[0], v])} /> <i>i</i>
  </span>
);
export const said = ([a, b]: G) => {
  const im = b ? `${Math.abs(b) === 1 ? "" : Math.abs(b)}i` : "";
  return `${a || !b ? `${a < 0 ? "−" : ""}${Math.abs(a)}` : ""}${im && (a ? (b < 0 ? " − " : " + ") : b < 0 ? "−" : "")}${im}`;
};
const up = (n: number) => (n === 1 ? "" : `${n < 0 ? "⁻" : ""}${raised(Math.abs(n))}`);
/** The direction as a product of powers, in plain text. */
export const product = ({ e, n }: Direction) => [...(e ? [`(1 + i)${up(e)}`] : []), ...[...n].map(([p, k]) => `(${said(factorOf(p))})${up(k)}`)].join(" · ") || "1";
