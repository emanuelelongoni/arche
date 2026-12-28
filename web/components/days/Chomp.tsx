"use client";

import { Yeseva_One } from "next/font/google";
import { useEffect, useState, type KeyboardEvent } from "react";
import { answer, bite, full, good, left, winning, type Bite } from "../../lib/days/chomp";
import { Stage, type PostProps } from "./Stage";

const display = Yeseva_One({ weight: "400", subsets: ["latin"], variable: "--day-display", preload: false });
const SIZES = ["3 by 4", "4 by 5", "4 by 7", "5 by 8"];
const pieces = (n: number) => `${n} ${n === 1 ? "piece" : "pieces"}`;

export default function Chomp({ post }: PostProps) {
  const [size, setSize] = useState(SIZES[1]);
  const [rows, cols] = size.split(" by ").map(Number);
  const [bar, setBar] = useState(() => full(4, 5));
  const [turn, setTurn] = useState<"you" | "page">("you");
  const [ate, setAte] = useState(0);
  const [aim, setAim] = useState<Bite | null>(null);
  const [helped, setHelped] = useState(false);
  const begun = left(bar) < rows * cols || turn === "page";
  const over = left(bar) === 1;
  const begin = (next: string, first: "you" | "page" = "you") => {
    const [m, n] = next.split(" by ").map(Number);
    setSize(next);
    setBar(full(m, n));
    setTurn(first);
    setAte(0);
    setAim(null);
    setHelped(false);
  };
  useEffect(() => {
    if (turn !== "page" || left(bar) === 1) return;
    const wait = setTimeout(() => {
      const next = bite(bar, answer(bar)!);
      setAte(left(bar) - left(next));
      setBar(next);
      setTurn("you");
    }, 900);
    return () => clearTimeout(wait);
  }, [turn, bar]);
  const eat = (b: Bite) => {
    if (turn === "page" || over || b.row + b.col === 0) return;
    setBar(bite(bar, b));
    setTurn("page");
    setAim(null);
    setHelped(false);
  };
  const move = (e: KeyboardEvent<HTMLDivElement>) => {
    const by = { ArrowLeft: [0, -1], ArrowRight: [0, 1], ArrowUp: [-1, 0], ArrowDown: [1, 0] }[e.key];
    const at = (document.activeElement as HTMLElement).dataset.at?.split(",").map(Number);
    const to = by && at && e.currentTarget.querySelector<HTMLElement>(`[data-at="${at[0] + by[0]},${at[1] + by[1]}"]`);
    if (to) e.preventDefault(), to.focus();
  };
  const tips = helped && turn === "you" ? winning(bar) : [];
  const told = over
    ? turn === "page"
      ? "Only the poisoned piece is left, and it is my turn. You have won."
      : "Only the poisoned piece is left, and it is your turn. I have won."
    : turn === "page"
      ? "I am thinking."
      : helped
        ? tips.length
          ? "The marked bite wins, if you go on as well as you begin."
          : "Whatever you eat now, I can win. You had a better bite before."
        : ate
          ? `I ate ${pieces(ate)}. Your turn.`
          : "";
  return (
    <Stage
      post={post}
      className={display.variable}
      art={
        <div className="bar" style={{ "--rows": rows, "--cols": cols } as React.CSSProperties}>
          <div className="bar__foil" aria-hidden="true" />
          <div className="bar__pieces" role="group" aria-label={`A bar with ${rows} rows of ${cols} pieces`} onKeyDown={move} onPointerLeave={() => setAim(null)}>
            {bar.flatMap((length, row) =>
              Array.from({ length }, (_, col) => {
                const poison = row + col === 0;
                const goes = aim !== null && turn === "you" && row >= aim.row && col >= aim.col;
                const tip = tips.some((t) => t.row === row && t.col === col);
                return (
                  <button
                    key={`${row},${col}`}
                    type="button"
                    data-at={`${row},${col}`}
                    style={{ gridArea: `${row + 1} / ${col + 1}` }}
                    className={[poison && "is-poison", goes && "is-aim", tip && "is-tip"].filter(Boolean).join(" ") || undefined}
                    aria-disabled={poison || turn === "page"}
                    aria-label={poison ? "The poisoned piece" : `Row ${row + 1}, piece ${col + 1}${tip ? ", this bite wins" : ""}`}
                    onPointerEnter={() => setAim(poison ? null : { row, col })}
                    onFocus={() => setAim(poison ? null : { row, col })}
                    onBlur={() => setAim(null)}
                    onClick={() => eat({ row, col })}
                  />
                );
              }),
            )}
          </div>
        </div>
      }
    >
      <p className="stage__told" role="status">
        {told}
      </p>
      <div className="stage__acts">
        <label>
          The bar{" "}
          <select value={size} onChange={(e) => begin(e.target.value)}>
            {SIZES.map((s) => (
              <option key={s}>{s}</option>
            ))}
          </select>
        </label>
        {begun ? (
          <button type="button" onClick={() => begin(size)}>
            A new bar
          </button>
        ) : (
          <button type="button" onClick={() => begin(size, "page")}>
            Let the page begin
          </button>
        )}
        {!over && turn === "you" && !helped && (
          <button type="button" onClick={() => setHelped(true)}>
            {good(bar) ? "Show me a bite that wins" : "Can I still win?"}
          </button>
        )}
      </div>
    </Stage>
  );
}
