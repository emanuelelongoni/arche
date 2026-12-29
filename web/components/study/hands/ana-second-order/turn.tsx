"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Act, Said, graph, round } from "../ana-shared/plot";
import { along, width } from "./shapes";

const X = (t: number) => 480 + 400 * t;
const [CX, CY, ONE] = [235, 330, 150];
const far = (v: number) => (v === Infinity ? "as far as you like" : `${v.toFixed(v < 0.1 ? 3 : 2)} on one side`);

/** A straight line through a level place, the ground along it, and, if one asks for it, the map from above. */
export default function Turn() {
  const [angle, setAngle] = useState(60);
  const [map, setMap] = useState(false);
  const w = width(angle);
  // The picture is as wide as the hollow asks for; the scale is written below it.
  const half = Math.min(2, Math.max(0.02, w === Infinity ? 1 : w * 1.3));
  const top = Math.max(...Array.from({ length: 81 }, (_, i) => Math.abs(along(angle, half * (i / 40 - 1)))).slice(20, 61), 1e-12);
  const Y = (v: number) => 190 - (95 * v) / top;
  const [c, s] = [Math.cos((angle * Math.PI) / 180), Math.sin((angle * Math.PI) / 180)];
  const parabola = (k: number, back = false) => {
    const e = Math.sqrt(2 / k);
    const pts = Array.from({ length: 61 }, (_, i) => -e + (2 * e * i) / 60).map((x) => `${round(CX + ONE * x)} ${round(CY - ONE * k * x * x)}`);
    return (back ? pts.reverse() : pts).join("L");
  };
  return (
    <>
      <p>
        Lay the line at an angle of <Scrub value={angle} min={0} max={90} px={7} label="The angle of the line in degrees" show={(v) => `${v}°`} on={setAngle} /> to the first direction.
      </p>
      <svg viewBox="0 0 960 300" className="art" role="img" aria-label="The ground along the line, with the level place in the middle">
        <clipPath id="so-turn">
          <rect x={40} y={10} width={880} height={280} />
        </clipPath>
        <path className="axis" d="M40 190H920" />
        <g clipPath="url(#so-turn)">
          <path className="rl-a" d={graph((t) => along(angle, t * half), X, Y, -1.1, 1.1)} />
        </g>
        <circle className="rl-dot--b" cx={X(0)} cy={190} r={7} />
      </svg>
      <Said tall="5.6em">
        <p className="big">On this line the ground rises on both sides of you.</p>
        <p>{w === Infinity ? "Nowhere on it does the ground lie lower than where you stand." : `Until ${far(w)} the ground lies higher than where you stand. Just beyond that it lies lower. The picture shows ${(half * 2.2).toFixed(2)} of the line.`}</p>
      </Said>
      {map && (
        <svg viewBox="0 0 470 370" className="art art--square" role="img" aria-label="The land from above with two parabolas, the ground between them below zero, and the line">
          <clipPath id="so-map">
            <rect x={10} y={10} width={450} height={350} />
          </clipPath>
          <g clipPath="url(#so-map)">
            <path className="rl-wash" d={`M${parabola(1)}L${parabola(2, true)}Z`} />
            <path className="rl-thin" d={`M${parabola(1)}`} />
            <path className="rl-thin" d={`M${parabola(2)}`} />
            <path className="rl-b" d={`M${round(CX - 400 * c)} ${round(CY + 400 * s)}L${round(CX + 400 * c)} ${round(CY - 400 * s)}`} />
          </g>
          <circle className="rl-dot--b" cx={CX} cy={CY} r={6} />
        </svg>
      )}
      <p className="hands__acts">
        <Act on={() => setMap(!map)}>{map ? "Put the map away" : "I have answered. Show me the map"}</Act>
      </p>
      {map && <p className="lab">In the shaded region the ground is lower than where you stand.</p>}
    </>
  );
}
