"use client";

import { Scrub, kept } from "../kit";
import { PLAYERS, goes, meets } from "./flats";
import { Arrow, Plane, X, Y, type View } from "./plane";
import type { Pt } from "./exact";
import "../nt-division/division.css";

const own = kept({ a: 0, b: 5, r: 3 });
const VIEW: View = { x0: -0.62, y0: -0.62, w: 3.24, h: 3.24, u: 142 };
const seat = (p: string): Pt => [PLAYERS.indexOf(p) % 3, 2 - Math.floor(PLAYERS.indexOf(p) / 3)];
/** An arrow between two seats that does not touch the letters. */
const short = (a: string, b: string): [Pt, Pt] => {
  const [p, r] = [seat(a), seat(b)];
  const l = Math.hypot(r[0] - p[0], r[1] - p[1]);
  const [x, y] = [((r[0] - p[0]) / l) * 0.21, ((r[1] - p[1]) / l) * 0.21];
  return [[p[0] + x, p[1] + y], [r[0] - x, r[1] - y]];
};

/** Nine players and their timetable: the shift that takes one player to another, found for a third one by tables only. */
export default function Friends() {
  const { a, b, r } = own.use();
  const [A, B, R] = [a, b, r].map((i) => PLAYERS[i]);
  const still = a === b;
  const way = still ? null : goes(A, B, R);
  const evening = still ? null : meets(A, B);
  const show = (i: number) => PLAYERS[i];
  return (
    <>
      <p>
        The shift that takes <Scrub value={a} min={0} max={8} px={20} label="The player who is moved" show={show} on={(a) => own.set({ a })} /> to <Scrub value={b} min={0} max={8} px={20} label="The place of this player" show={show} on={(b) => own.set({ b })} />. Where does it take the others? Touch a player.
      </p>
      <div className="duo">
        <Plane
          view={VIEW}
          grid={false}
          label={`Nine players, and where the shift takes ${R}`}
          over={() =>
            PLAYERS.map((p, i) => (
              <g key={p} className="nt-tap" role="button" tabIndex={0} aria-pressed={i === r} aria-label={`Player ${p}`} transform={`translate(${X(VIEW, seat(p)[0])} ${Y(VIEW, seat(p)[1])})`} onClick={() => own.set({ r: i })} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), own.set({ r: i }))}>
                <circle r={30} className="hit" />
                <circle r={25} className="geo-seat" data-is={i === r ? "asked" : way && p === way.to ? "found" : undefined} />
                <text y={7} className="cap">
                  {p}
                </text>
              </g>
            ))
          }
        >
          {!still && PLAYERS.map((p) => p !== R && p !== A && <Arrow key={p} view={VIEW} a={short(p, goes(A, B, p).to)[0]} b={short(p, goes(A, B, p).to)[1]} is="pale" />)}
          {!still && <Arrow view={VIEW} a={short(A, B)[0]} b={short(A, B)[1]} is="other" />}
          {way && r !== a && <Arrow view={VIEW} a={short(R, way.to)[0]} b={short(R, way.to)[1]} />}
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "19em" } as React.CSSProperties}>
          {!way || !evening ? (
            <>
              <p className="big">Nobody moves.</p>
              <p>A shift with a fixed point is the identity. It is called 0, and it has no direction.</p>
            </>
          ) : (
            <>
              <p className="big">
                {R} goes to {way.to}.
              </p>
              {r === a ? (
                <p>This was given. Touch another player.</p>
              ) : (
                <>
                  {way.by.length > 1 && (
                    <p>
                      {R} sits at the table of {A} and {B}, so there is no parallelogram. Begin with {way.by[0].via}, who goes to {way.by[0].to}.
                    </p>
                  )}
                  {way.by.slice(-1).map((s) => (
                    <p key={s.via}>
                      {s.from} and {s.via} meet on {meets(s.from, s.via).name}. On this evening {s.start} sits at {s.side}. And on {evening.name}, when {A} meets {B}, {s.via} sits at {s.along}. The two tables have {s.to} in common.
                    </p>
                  ))}
                </>
              )}
              <p>
                All of them move along their tables of {evening.name}:{" "}
                {evening.tables.map((t, i) => {
                  const x = t[0];
                  const y = goes(A, B, x).to;
                  return `${i ? ", " : ""}${x} → ${y} → ${goes(A, B, y).to} → ${x}`;
                })}
                .
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
