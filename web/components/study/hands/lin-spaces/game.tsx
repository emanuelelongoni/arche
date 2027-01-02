"use client";

import { useState } from "react";
import { Choose, kept } from "../kit";
import { and } from "../lin-shared/parts";
import { finish, has, odd, possible, shared, those, verdict } from "./game-rules";
import "./game.css";

const NAMES = "abcdefgh";
const SIZES = [3, 4, 5];
const any = (from: number[]) => from[Math.floor(Math.random() * from.length)];
const list = (v: number, n: number) => and(Array.from({ length: n }, (_, i) => i).filter((i) => has(v, i)).map((i) => i + 1));
const lamps = (v: number, n: number) => (shared(v, v) === 1 ? <>lamp {list(v, n)}</> : <>lamps {list(v, n)}</>);
const names = (way: number) => and(NAMES.split("").filter((_, k) => has(way, k)).map((c) => <i key={c}>{c}</i>));
/** The board that the reader and Ben left behind, without the switch that lost. */
const last = kept<{ n: number; board: number[]; own: boolean }>({ n: 4, board: [0b0011, 0b1110, 0b1001], own: false });

const Lamp = ({ on, i, goal }: { on: boolean; i: number; goal?: boolean }) => (
  <span className="switchboard__lamp" data-on={on || undefined} data-goal={goal || undefined}>
    {i + 1}
  </span>
);

/** The game: in turn, each builds a switch that makes something new possible. Whoever makes it possible to light lamp 1 alone loses. */
function Play() {
  const [n, setN] = useState(3);
  const [first, setFirst] = useState(0);
  const [built, setBuilt] = useState<{ v: number; by: number }[]>([]);
  const [pressed, setPressed] = useState(0);
  const [draft, setDraft] = useState(0);
  const [note, setNote] = useState<"empty" | "useless" | null>(null);
  const [lost, setLost] = useState<{ by: number; spare: boolean } | null>(null);
  const columns = Array.from({ length: n }, (_, i) => i);
  const switches = built.map((b) => b.v);

  /** One switch more. Returns the board if the game goes on. */
  const add = (board: typeof built, v: number, by: number) => {
    const before = board.map((b) => b.v);
    const next = [...board, { v, by }];
    setBuilt(next);
    setPressed(0);
    if (verdict(before, v) !== "loses") return next;
    setLost({ by, spare: those(n, before, "safe").length > 0 });
    setPressed(possible(next.map((b) => b.v)).get(1)!);
    last.set({ n, board: before, own: true });
    return null;
  };
  const ben = (board: typeof built, size = n) => {
    const now = board.map((b) => b.v);
    const safe = those(size, now, "safe");
    add(board, any(safe.length ? safe : those(size, now, "loses")), 1);
  };
  const again = (size: number, who: number) => {
    setN(size);
    setFirst(who);
    setLost(null);
    setNote(null);
    setDraft(0);
    setPressed(0);
    setBuilt([]);
    // Ben's first switch can never lose here: there are at least three lamps.
    if (who) ben([], size);
  };
  const build = () => {
    const said = draft === 0 ? "empty" : verdict(switches, draft) === "useless" ? "useless" : null;
    setNote(said);
    if (said) return;
    setDraft(0);
    const next = add(built, draft, 0);
    if (next) ben(next);
  };
  const lit = switches.reduce((s, v, k) => (has(pressed, k) ? s ^ v : s), 0);
  const end = built[built.length - 1];
  const way = lost && possible(switches).get(1)!;
  return (
    <>
      <Choose names={SIZES.map((s) => `${s} lamps`)} at={SIZES.indexOf(n)} on={(i) => again(SIZES[i], first)} label="How many lamps" />{" "}
      <Choose names={["you begin", "Ben begins"]} at={first} on={(i) => again(n, i)} label="Who begins" />
      <div className="duo">
        <div className="switchboard" style={{ "--n": n, "--rows": n + 1 } as React.CSSProperties}>
          <div className="switchboard__row switchboard__row--lamps" role="img" aria-label={lit ? `Lit now: ${columns.filter((i) => has(lit, i)).map((i) => `lamp ${i + 1}`).join(", ")}` : "All lamps are dark"}>
            <span />
            {columns.map((i) => (
              <Lamp key={i} on={has(lit, i)} i={i} goal={i === 0} />
            ))}
            <span />
          </div>
          {built.map(({ v, by }, k) => (
            <div className="switchboard__row" key={k}>
              <button type="button" className="switchboard__press" aria-pressed={has(pressed, k)} aria-label={`Switch ${NAMES[k]}, for lamps ${columns.filter((i) => has(v, i)).map((i) => i + 1).join(", ")}`} onClick={() => setPressed(pressed ^ (1 << k))}>
                {NAMES[k]}
              </button>
              {columns.map((i) => (
                <span key={i} className="switchboard__tie" data-on={has(v, i) || undefined} />
              ))}
              <span className="switchboard__by">{by ? "Ben" : "you"}</span>
            </div>
          ))}
          {!lost && (
            <div className="switchboard__row switchboard__row--new">
              <span className="switchboard__by">new</span>
              {columns.map((i) => (
                <button
                  key={i}
                  type="button"
                  className="switchboard__choose"
                  aria-pressed={has(draft, i)}
                  aria-label={`Join the new switch to lamp ${i + 1}`}
                  onClick={() => {
                    setNote(null);
                    setDraft(draft ^ (1 << i));
                  }}
                />
              ))}
              <button type="button" className="switchboard__build" onClick={build}>
                Build
              </button>
            </div>
          )}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
          {lost ? (
            <>
              <p className="big">{lost.by ? "Ben loses." : "You lose."}</p>
              <p>
                {lost.by ? "Ben" : "You"} built <i>{NAMES[built.length - 1]}</i>, and now {names(way!)} {shared(way!, way!) === 1 ? "lights" : "together light"} lamp 1 and no other.
                {lost.spare && " Another switch would not have lost."}
              </p>
              <p className="hands__acts">
                <button type="button" className="drill__link" onClick={() => again(n, first)}>
                  Play again
                </button>
              </p>
            </>
          ) : note ? (
            <>
              <p className="big">{note === "empty" ? "A switch without a lamp does nothing." : "This would be nothing new."}</p>
              <p>{note === "empty" ? "Touch the rings in the last row to choose its lamps." : <>{names(possible(switches).get(draft)!)} {shared(possible(switches).get(draft)!, 255) === 1 ? "does" : "together do"} the same already.</>}</p>
            </>
          ) : (
            <>
              <p className="big">{end ? <>Ben built <i>{NAMES[built.length - 1]}</i>, for {lamps(end.v, n)}.</> : "You begin."}</p>
              <p>{end ? "Your turn. To try what is possible, press the switches." : "Touch the rings in the last row to choose the lamps of your first switch. Then build it."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

/** A finished board. The reader marks lamps until every switch changes an even number of them. */
function Even() {
  const { n, board, own } = last.use();
  const [mark, setMark] = useState({ board, v: 0 });
  // A mark belongs to one board. If another game has ended meanwhile, nothing is marked.
  const marked = mark.board === board ? mark.v : 0;
  const switches = finish(n, board);
  const added = switches.length - board.length;
  const columns = Array.from({ length: n }, (_, i) => i);
  const wrong = odd(switches, marked);
  const other = (size: number) => last.set({ n: size, board: finish(size, [], any), own: false });
  return (
    <>
      <div className="hands__acts">
        <span className="lab">{own ? `The board of your last game${added ? ", finished with safe switches" : ", without the switch that lost"}.` : "A board that two careful players left behind."}</span>
        <button type="button" className="drill__link" onClick={() => other(n)}>
          Another board
        </button>
        {[3, 4, 5].filter((m) => Math.abs(m - n) === 1).map((m) => (
          <button key={m} type="button" className="drill__link" onClick={() => other(m)}>
            With {m} lamps
          </button>
        ))}
      </div>
      <div className="duo">
        <div className="switchboard" style={{ "--n": n, "--rows": n } as React.CSSProperties}>
          <div className="switchboard__row switchboard__row--lamps">
            <span />
            {columns.map((i) => (
              <button key={i} type="button" className="switchboard__mark" aria-pressed={has(marked, i)} aria-label={`Mark lamp ${i + 1}`} onClick={() => setMark({ board, v: marked ^ (1 << i) })}>
                <Lamp on={false} i={i} />
              </button>
            ))}
            <span />
          </div>
          {switches.map((v, k) => (
            <div className="switchboard__row" key={k}>
              <i className="switchboard__name">{NAMES[k]}</i>
              {columns.map((i) => (
                <span key={i} className="switchboard__tie" data-on={has(v, i) || undefined} data-marked={has(marked, i) || undefined} />
              ))}
              <span className="switchboard__count" data-odd={wrong.includes(k) || undefined}>
                {shared(v, marked)}
              </span>
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
          {!marked ? (
            <>
              <p className="big">Mark some lamps.</p>
              <p>At the end of each row you see how many marked lamps this switch changes. Every one of these numbers shall be even.</p>
            </>
          ) : wrong.length ? (
            <>
              <p className="big">Not yet.</p>
              <p>
                {and(wrong.map((k) => <i key={k}>{NAMES[k]}</i>))} {wrong.length === 1 ? "changes" : "change"} an odd number of marked lamps.
              </p>
            </>
          ) : (
            <>
              <p className="big">Every switch changes an even number of marked lamps.</p>
              <p>On this board no other marking does it, except to mark nothing. Is that so on every finished board?</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}

/** The game with switches (`play`), and the one line that every finished board obeys (`even`). */
export default function GameLive({ show = "play" }: { show?: "play" | "even" }) {
  return show === "even" ? <Even /> : <Play />;
}
