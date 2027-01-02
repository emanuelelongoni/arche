"use client";

import type { CSSProperties, ReactNode } from "react";
import { pluck } from "../../../days/tones";
import { Choose, kept } from "../kit";
import { A4, S3, all, at, clock, meet, same, size, sorted, type Group } from "./groups";
import { blocked, clashes, copy, covered, different, known, lay, named, open } from "./berths";
import { count, tight } from "./said";
import "./room.css";

const RING = clock(12);
const SQUARE = [0, 3, 6, 9];
const RECTANGLE = [0, 1, 6, 7];

interface Look {
  /** Which of the laid copies covers it. */
  look?: number;
  mark?: "blocked" | "fits" | "reached" | "shared";
  says?: string;
  shut?: boolean;
}
/** The elements of a group as places: in a ring if it is a clock, else in a row. */
function Places({ g, label, of, on }: { g: Group; label: string; of: (x: number) => Look; on: (x: number) => void }) {
  return (
    <div className={g.sum ? "berth-ring" : "berth-row"} role="group" aria-label={label}>
      {all(g).map((x) => {
        const { look, mark, says, shut } = of(x);
        const a = (2 * Math.PI * x) / size(g);
        const where = g.sum ? { left: `${(50 + 40 * Math.sin(a)).toFixed(2)}%`, top: `${(50 - 40 * Math.cos(a)).toFixed(2)}%` } : undefined;
        return (
          <button key={x} type="button" className="berth" style={where} data-look={look === undefined ? undefined : look % 4} data-mark={mark} disabled={shut} aria-label={`${g.names[x]}${says ? `, ${says}` : ""}`} onClick={() => on(x)}>
            {tight(g, x)}
          </button>
        );
      })}
    </div>
  );
}
const say = (tall: string) => ({ "--say": tall }) as CSSProperties;
const Act = ({ on, off, children }: { on: () => void; off?: boolean; children: ReactNode }) => (
  <button type="button" className="btn" disabled={off} onClick={on}>
    {children}
  </button>
);

// ── The game: point at a free place, and the piece is laid there ────────────────────────────

const game = kept<{ piece: number; laid: number[]; tried: number | null }>({ piece: 1, laid: [0], tried: null });
function Game() {
  const { piece, laid, tried } = game.use();
  const s = [SQUARE, RECTANGLE][piece];
  const full = covered(RING, laid, s);
  const wants = tried === null ? [] : copy(RING, tried, s);
  const shared = meet(wants, full);
  const free = all(RING).filter((x) => !full.includes(x));
  return (
    <>
      <Choose names={["the square", "the rectangle"]} at={piece} on={(i) => game.set({ piece: i, laid: [0], tried: null })} label="Which piece" />
      <div className="duo">
        <Places
          g={RING}
          label="Point at a free place"
          of={(x) => {
            const look = laid.findIndex((a) => copy(RING, a, s).includes(x));
            const mark = shared.includes(x) ? "shared" : wants.includes(x) ? "reached" : undefined;
            return { look: look < 0 ? undefined : look, mark, says: mark === "shared" ? "wanted twice" : look < 0 ? "free" : "taken", shut: look >= 0 || tried !== null };
          }}
          on={(x) => game.set("shared" in lay(RING, laid, s, x) ? { tried: x } : { laid: [...laid, x] })}
        />
        <div className="duo__say" aria-live="polite" style={say("13em")}>
          <p className="big">{tried !== null ? "A clash. You win." : free.length ? "Your move." : "The ring is full. I win."}</p>
          <p>
            {tried !== null
              ? `Laid at ${tried}, the piece reaches ${named(RING, wants)}. But ${named(RING, shared)} ${shared.length === 1 ? "is" : "are"} taken.`
              : free.length
                ? `${count(laid.length, "piece")} ${laid.length === 1 ? "lies" : "lie"} on the ring. Point at one of the free places: ${named(RING, free)}.`
                : `${count(laid.length, "piece")} with ${s.length} marks each, and ${laid.length} · ${s.length} = 12.`}
          </p>
          <p className="hands__acts">
            <Act on={() => game.set({ laid: [0], tried: null })} off={laid.length === 1 && tried === null}>
              Begin again
            </Act>
            {tried !== null && <Act on={() => game.set({ tried: null })}>Take it back</Act>}
          </p>
        </div>
      </div>
    </>
  );
}

// ── The reader's own piece, lying at e ──────────────────────────────────────────────────────

const GROUPS = [
  { g: RING, name: "the ring", s: [0, 3] },
  { g: S3, name: "permutations of 1, 2, 3", s: [0, at(S3, "(1 2)"), at(S3, "(1 3)")] },
];
/** `ring` is the last piece that lay in the ring: the chords keep it while the reader is among the permutations. */
const own = kept<{ which: number; s: number[]; ring: number[]; found: number[][][] }>({ which: 0, s: GROUPS[0].s, ring: GROUPS[0].s, found: [[], []] });
/** Says which piece it is, so that what was laid with another one is not taken for copies of it. */
const key = (which: number, s: number[]) => `${which}:${s.join()}`;
const set = (g: Group, s: number[]) => `{${s.map((x) => g.names[x]).join(", ")}}`;
function Own() {
  const { which, s, found } = own.use();
  const { g } = GROUPS[which];
  const bad = clashes(g, s);
  const put = (next: number[]) => {
    const fine = !clashes(g, next).length && !known(found[which], next);
    own.set({ s: next, ring: which ? own.now().ring : next, found: fine ? found.map((f, i) => (i === which ? [...f, next] : f)) : found });
  };
  const [first] = bad;
  const wants = first === undefined ? [] : copy(g, first, s);
  return (
    <>
      <Choose names={GROUPS.map((q) => q.name)} at={which} on={(i) => own.set({ which: i, s: GROUPS[i].s, ...(i ? {} : { ring: GROUPS[0].s }) })} label="Where to lay" />
      <div className="duo">
        <div>
          <Places
            g={g}
            label="The marks of your piece"
            of={(x) => (s.includes(x) ? { look: 0, says: "in the piece" } : bad.includes(x) ? { mark: "blocked", says: "free, but a copy would clash" } : { says: "free, with room" })}
            on={(x) => x && put(s.includes(x) ? s.filter((y) => y !== x) : sorted([...s, x]))}
          />
          <p className="lab ckey">Touch a place to put a mark there, or to take it away. {g.names[0]} stays. Dashed: free, but the piece would clash there.</p>
        </div>
        <div className="duo__say" aria-live="polite" style={say("19em")}>
          <p className="big">{s.length === size(g) ? "No place is left free." : bad.length ? `It clashes at ${bad.length} of ${size(g) - s.length} free places.` : "Room at every free place."}</p>
          <p>
            {first !== undefined
              ? `Point at ${g.names[first]}: from there the piece reaches ${named(g, wants)}. But ${named(g, meet(wants, s))} ${meet(wants, s).length === 1 ? "is" : "are"} taken.`
              : s.length === 1
                ? "A piece with one mark covers only the place where it is laid."
                : s.length === size(g)
                  ? "Your piece covers everything by itself."
                  : `${size(g) / s.length} copies fill everything, if one points at a free place each time.`}
          </p>
          <p className="hands__acts">
            {first !== undefined ? <Act on={() => put(sorted([...s, first]))}>Put {g.names[first]} into the piece</Act> : <Act on={() => own.set({ s: GROUPS[which].s, ...(which ? {} : { ring: GROUPS[0].s }) })}>Begin again</Act>}
          </p>
          <p className="lab">{found[which].length ? `Without a clash so far: ${found[which].map((f) => (f.length === size(g) ? "everything" : set(g, f))).join("; ")}.` : "Is there a piece that clashes nowhere?"}</p>
        </div>
      </div>
    </>
  );
}

// ── Laying until nothing fits ───────────────────────────────────────────────────────────────

const stuck = kept<{ piece: number; of: string; laid: number[]; ends: number[] }>({ piece: 0, of: "", laid: [0], ends: [] });
function Stuck() {
  const { piece, ...state } = stuck.use();
  const mine = own.use();
  const g = piece === 2 ? GROUPS[mine.which].g : RING;
  const s = [RECTANGLE, [0, 1, 3], mine.s][piece];
  const of = key(piece === 2 ? mine.which : 0, s);
  const { laid, ends }: { laid: number[]; ends: number[] } = state.of === of ? state : { laid: [0], ends: [] };
  const [full, no, fits] = [covered(g, laid, s), blocked(g, laid, s), open(g, laid, s)];
  const one = blocked(g, [0], s).length;
  const ended = fits.length || ends.includes(laid.length) ? ends : [laid.length];
  return (
    <>
      <Choose names={["the rectangle", "0, 1, 3", "your piece"]} at={piece} on={(i) => stuck.set({ piece: i, laid: [0], ends: [] })} label="Which piece" />
      <div className="duo">
        <div>
          <Places
            g={g}
            label="Lay a copy where one fits"
            of={(x) => {
              const look = laid.findIndex((a) => copy(g, a, s).includes(x));
              return look >= 0 ? { look, says: "covered", shut: true } : no.includes(x) ? { mark: "blocked", says: "free, but no copy fits", shut: true } : { mark: "fits", says: "a copy fits" };
            }}
            on={(x) => {
              const next = [...laid, x];
              const end = !open(g, next, s).length && !ends.includes(next.length);
              stuck.set({ of, laid: next, ends: end ? sorted([...ends, next.length]) : ends });
            }}
          />
          <p className="lab ckey">Touch a place with a full green rim. Dashed: free, but no copy fits.</p>
        </div>
        <div className="duo__say" aria-live="polite" style={say("18em")}>
          <p className="big">{fits.length ? `${count(laid.length, "copy", "copies")} so far.` : `Nothing fits any more. ${count(laid.length, "copy lies", "copies lie")}.`}</p>
          <p>
            {laid.length === 1 ? "It covers" : "Together they cover"} {count(full.length, "place")}. {full.length === size(g) ? "No place is free." : !fits.length ? "At no free place does a copy fit." : no.length === full.length ? "At every free place a copy fits." : `At ${no.length - full.length} of the ${size(g) - full.length} free places no copy fits.`}
          </p>
          {ended.length > 0 && (
            <p>
              One copy alone covers {count(s.length, "place")}, and no second one fits at {count(one, "place")}, these included.
            </p>
          )}
          <p className="hands__acts">
            <Act off={laid.length === 1} on={() => stuck.set({ of, laid: [0], ends: ended })}>
              Begin again
            </Act>
          </p>
          <p className="lab">{ended.length ? `You have ended with ${ended.join(" and with ")}.` : "How soon can it end, and how late?"}</p>
        </div>
      </div>
    </>
  );
}

// ── Six of the twelve even permutations ─────────────────────────────────────────────────────

const six = kept<{ s: number[]; found: number }>({ s: sorted(["e", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)", "(1 2 3)", "(1 3 2)"].map((x) => at(A4, x))), found: 0 });
function Six() {
  const { s, found } = six.use();
  const fits = open(A4, [0], s);
  const good = s.length === 6 && fits.length > 0;
  const more = 6 - s.length;
  return (
    <div className="duo">
      <div>
        <Places
          g={A4}
          label="Your six elements"
          of={(x) => (s.includes(x) ? { look: 0, says: "chosen" } : { look: good ? 1 : undefined, mark: fits.includes(x) ? "fits" : undefined, says: fits.includes(x) ? "a second copy fits here" : "not chosen", shut: more === 0 })}
          on={(x) => {
            if (!x) return;
            const next = s.includes(x) ? s.filter((y) => y !== x) : sorted([...s, x]);
            six.set({ s: next, found: found + (next.length === 6 && open(A4, [0], next).length ? 1 : 0) });
          }}
        />
        <p className="lab ckey">Take one out and put another in. e stays. Green rim: a second copy fits there.</p>
      </div>
      <div className="duo__say" aria-live="polite" style={say("13em")}>
        <p className="big">{good ? "Two copies fill the group." : more ? `${count(more, "element")} to choose.` : "No second copy fits."}</p>
        <p>
          {good
            ? `The copy at ${named(A4, fits)} ${fits.length > 1 ? "is each time" : "is"} made of the six that you did not choose.`
            : `${s.length === 1 ? "Your element blocks itself" : `Your ${count(s.length, "element")} block ${fits.length ? `${12 - fits.length} of the 12` : "all 12"} places`}${fits.length ? "." : ": wherever a second copy goes, it meets the first."}`}
        </p>
      </div>
    </div>
  );
}

// ── The twelve places as the twelve notes of an octave ──────────────────────────────────────

/** The same ring, with the names of the notes. */
const NOTES: Group = { ...RING, names: ["C", "C♯", "D", "D♯", "E", "F", "F♯", "G", "G♯", "A", "A♯", "B"] };
const CHORDS = [[0, 4, 7], RECTANGLE, SQUARE, [0, 4, 8]];
const chords = kept<{ which: number; of: string; from: number | null; begun: number[] }>({ which: 0, of: "", from: null, begun: [] });
function Chords() {
  const { which, ...state } = chords.use();
  const mine = own.use();
  // Each note has one height, so the same set of notes is the same sound.
  const s = CHORDS[which] ?? mine.ring;
  const of = key(0, s);
  const { from, begun }: { from: number | null; begun: number[] } = state.of === of ? state : { from: null, begun: [] };
  const now = from === null ? [] : copy(RING, from, s);
  const before = from === null ? [] : begun.filter((x) => x !== from && same(copy(RING, x, s), now));
  const n = different(RING, s, begun);
  const all12 = begun.length === 12;
  const play = (x: number) => {
    pluck(copy(RING, x, s).map((k) => 261.63 * 2 ** (k / 12)));
    chords.set({ of, from: x, begun: begun.includes(x) ? begun : sorted([...begun, x]) });
  };
  return (
    <>
      <Choose names={["major chord", "the rectangle", "the square", "0, 4, 8", "your piece"]} at={which} on={(i) => chords.set({ which: i, from: null, begun: [] })} label="Which chord" />
      <div className="duo">
        <div>
          <Places
            g={RING}
            label="Begin the chord on a note"
            of={(x) => ({ look: now.includes(x) ? 0 : undefined, mark: x === from ? "reached" : undefined, says: `${NOTES.names[x]}${now.includes(x) ? ", sounds" : ""}${begun.includes(x) ? ", begun here" : ""}` })}
            on={play}
          />
          <p className="lab ckey">Touch a note to begin the chord there. 0 is C. You can hear it if your sound is on.</p>
        </div>
        <div className="duo__say" aria-live="polite" style={say("17em")}>
          <p className="big">{from === null ? "Begin it somewhere." : all12 ? `${count(n, "different chord")}.` : `${count(n, "chord")} so far.`}</p>
          <p>{from === null ? `On C the chord is ${named(NOTES, s)}.` : `Begun on ${NOTES.names[from]}: ${named(NOTES, now)}. ${before.length ? `The same chord as on ${named(NOTES, before)}.` : begun.length > 1 ? "No other note that you have tried gives this chord." : ""}`}</p>
          <p>
            {all12
              ? `You have begun it on all twelve notes. ${n * s.length === 12 ? `And ${n} · ${s.length} = 12: no two different ones share a note.` : `But ${n} · ${s.length} = ${n * s.length}, and there are only 12 notes: different ones share notes.`}`
              : `Tried: ${begun.length} of 12 notes.`}
          </p>
          <p className="hands__acts">
            <Act on={() => play(from === null ? 0 : (from + 1) % 12)}>{from === null ? "Begin on C" : "One note higher"}</Act>
            <Act off={all12} on={() => chords.set({ of, from: from ?? 0, begun: all(RING) })}>
              Try all the others, silently
            </Act>
          </p>
        </div>
      </div>
    </>
  );
}

/** Pieces laid in a group: the game with two pieces (`game`), a piece of one's own (`own`), chords on the twelve notes (`chords`), laying until nothing fits (`stuck`), and six elements of A₄ (`six`). */
export default function Room({ show = "game" }: { show?: "game" | "own" | "chords" | "stuck" | "six" }) {
  return show === "own" ? <Own /> : show === "chords" ? <Chords /> : show === "stuck" ? <Stuck /> : show === "six" ? <Six /> : <Game />;
}
