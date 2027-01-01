"use client";

import type { CSSProperties } from "react";
import { Choose, Mixed, Scrub, kept } from "../kit";
import "./stretch.css";
import { Raised } from "./raised";

/** The map x(t) = 2^k t + b, with b in quarters, and whether H consists of the shifts by integers or of all shifts of the group. */
const own = kept({ k: 1, b: 0, all: 0 });
const [W, R] = [560, 4];
const at = (t: number) => ((t + R) / (2 * R)) * W;

/** Marks at the points c + step·i of a ruler from −4 to 4. */
function Marks({ step, c = 0, y, kind, name, dense }: { step: number; c?: number; y: number; kind: string; name: string; dense?: boolean }) {
  const out: number[] = [];
  for (let i = Math.ceil((-R - c) / step); c + step * i <= R; i++) out.push(c + step * i);
  return (
    <g>
      <text x={-4} y={y - 32}>
        {name.replace("⁻¹", "")}
        {name.endsWith("⁻¹") && (
          <tspan dy={-7} fontSize="0.7em">
            −1
          </tspan>
        )}
      </text>
      <path d={`M0 ${y}H${W}`} className="stretch__line" />
      {dense ? <path d={`M0 ${y}H${W}`} className="stretch__dense" /> : out.map((t) => <circle key={t} cx={at(t)} cy={y} r={step < 0.25 ? 4 : 7.5} className={kind} data-zero={t === 0 || undefined} />)}
    </g>
  );
}

/** Conjugation by a map x that stretches or shrinks: what becomes of the shifts by integers (`pass`), and the two cosets xH and Hx (`sides`). */
export default function Stretch({ show = "pass" }: { show?: "pass" | "sides" }) {
  const { k, b, all } = own.use();
  const f = 2 ** k;
  const dense = all === 1;
  const many = (v: number) => (v === 1 ? "integers" : v > 1 ? `integer multiples of ${v}` : `integer multiples of 1/${1 / v}`);
  return (
    <Raised>
      <p>
        x(t) = 2<sup className="stretch__up"><Scrub value={k} min={-3} max={2} px={26} label="The exponent k" on={(k) => own.set({ k })} /></sup> t + <Scrub value={b} min={-8} max={8} px={16} label="The shift b" show={(v) => <Mixed v={v / 4} />} on={(b) => own.set({ b })} />
      </p>
      <Choose names={["H: the shifts by integers", "H: all shifts of G"]} at={all} on={(all) => own.set({ all })} label="The subgroup H" />
      <svg viewBox={`-14 0 ${W + 28} 176`} className="stretch" role="img" aria-label={show === "pass" ? "The shifts in H, and the shifts in x H x⁻¹, as marks on a ruler" : "The maps in the two cosets, by where they send 0"}>
        {show === "pass" ? (
          <>
            <Marks step={1} y={52} kind="stretch__a" name="H" dense={dense} />
            <Marks step={f} y={136} kind="stretch__b" name="x H x⁻¹" dense={dense} />
          </>
        ) : (
          <>
            <Marks step={1} c={b / 4} y={52} kind="stretch__a" name="Hx" dense={dense} />
            <Marks step={f} c={b / 4} y={136} kind="stretch__b" name="xH" dense={dense} />
          </>
        )}
        {[-4, -2, 0, 2, 4].map((t) => (
          <text key={t} x={at(t)} y={172} textAnchor="middle" className="stretch__n">
            {t < 0 ? `−${-t}` : t}
          </text>
        ))}
      </svg>
      {show === "sides" && <p className="lab">One mark for each map, at the number to which it sends 0.</p>}
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as CSSProperties}>
        {show === "pass" ? (
          <>
            <p className="big">{dense ? "x passes, and its inverse too." : k > 0 ? "x passes, but its inverse does not." : k < 0 ? "x does not pass, but its inverse does." : "x passes, and its inverse too."}</p>
            <p>
              {dense
                ? "If H consists of all shifts of G, every x carries H to itself. This subgroup is normal, although it is infinite."
                : `The shift by m becomes the shift by ${k === 0 ? "m" : k > 0 ? `${f}m` : `m/${1 / f}`}. So x H x⁻¹ consists of the shifts by ${many(f)}. ${k > 0 ? "They lie in H, but do not fill it." : k < 0 ? "They do not all lie in H, but they contain it." : "This is H itself, whatever b is."}`}
            </p>
            {!dense && b !== 0 && <p>The number b plays no part in this. It is lost when one shifts back.</p>}
          </>
        ) : (
          <>
            <p className="big">{dense || k === 0 ? "xH = Hx." : k > 0 ? "xH is a part of Hx, and smaller." : "Hx is a part of xH, and smaller."}</p>
            <p>
              Every map in the two cosets has the form t ↦ {k ? <Mixed v={f} /> : ""}t + c. {dense ? "In both of them c may be every fraction whose denominator is a power of two." : <>In Hx the numbers c are those that differ from <Mixed v={b / 4} /> by integers. In xH they differ from it by {many(f)}.</>}
            </p>
          </>
        )}
      </div>
    </Raised>
  );
}
