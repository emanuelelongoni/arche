"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { type P, drive } from "./near";

/** Two drivers who turn at least at the rate 1. One looks at the compass, the rate of the other grows evenly, or stays 1. */
export default function Steer() {
  const [kind, setKind] = useState(0);
  const [e, setE] = useState(0);
  const [turns, setTurns] = useState(4);
  const E = e / 10;
  // The rate is 1 when heading east; the other driver has the rate √(1 + 2cθ) after turning by θ, so that it grows evenly with the time.
  const way = kind ? drive((th) => 1 / Math.sqrt(1 + E * th), turns) : drive((th) => (1 + E * Math.cos(th)) / (1 + E), turns);
  const end = way[way.length - 1];
  const all = Math.max(...way.map(([x, y]) => Math.hypot(x, y)));
  const [x0, x1] = [Math.min(...way.map((p) => p[0]), -1), Math.max(...way.map((p) => p[0]), 1)];
  const k = Math.min(100, 420 / (x1 - x0));
  const put = ([x, y]: P) => [round(230 + k * (x - (x0 + x1) / 2)), round(230 - k * (y - 0.9))];
  const [a, b] = [put([0, 0]), put(end)];
  return (
    <>
      <Choose names={["with an eye on the compass", "at a rate that never falls"]} at={kind} on={setKind} label="How the driver turns" />
      <p>
        {kind ? (
          <>
            The rate of turning begins at 1 and grows by <Scrub value={e} min={0} max={9} px={24} label="How much the rate of turning grows in each unit of time" show={(v) => dec(v / 20)} on={setE} /> in each unit of time.
          </>
        ) : (
          <>
            Heading east the rate of turning is 1, heading west it is about <Scrub value={e} min={0} max={9} px={24} label="The rate of turning when heading west, rounded" show={(v) => dec((10 + v) / (10 - v), 1)} on={setE} />.
          </>
        )}{" "}
        Full turns: <Scrub value={turns} min={1} max={30} px={14} label="The number of full turns" on={setTurns} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The drive after ${turns} turns. The end is about ${dec(Math.hypot(...end))} from the start.`}>
          <path className="rl-a" style={{ strokeWidth: 1.6 }} d={"M" + way.map((p) => put(p).join(" ")).join("L")} />
          <path className="rl-dash" d={`M${a.join(" ")}L${b.join(" ")}`} />
          <circle className="rl-dot" cx={a[0]} cy={a[1]} r="6" />
          <circle className="rl-dot--b" cx={b[0]} cy={b[1]} r="6" />
        </svg>
        <Said tall="13em">
          <p className="big">Now about {dec(Math.hypot(...end))} from the start. The largest distance on the way was about {dec(all)}.</p>
          <p>The rate of turning was at least 1 all the time. On a circle with the rate 1 one is never further than 2 from the start.</p>
          <p>{kind ? "Take many turns. Does the driver get further than 3?" : e ? "Every full turn brings the same step to the east. Is there a limit?" : "Turn faster when heading west."}</p>
        </Said>
      </div>
    </>
  );
}
