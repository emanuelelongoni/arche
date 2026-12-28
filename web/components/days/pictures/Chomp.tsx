import { bite, full, winning, type Bar, type Bite } from "../../../lib/days/chomp";
import { Arrow, Plate, path } from "./Plate";

/** A bar with its poisoned piece. What is eaten stays as an outline; `goes` are the pieces that a bite is about to take. */
function Pieces({ x, y, cell, bar, whole, goes }: { x: number; y: number; cell: number; bar: Bar; whole?: [number, number]; goes?: Bite }) {
  const [rows, cols] = whole ?? [bar.length, bar[0]];
  return (
    <g>
      {Array.from({ length: rows * cols }, (_, i) => {
        const [r, c] = [Math.floor(i / cols), i % cols];
        const there = c < (bar[r] ?? 0);
        const taken = there && goes && r >= goes.row && c >= goes.col;
        return <rect key={i} className={!there ? "q" : r + c === 0 ? "fa" : taken ? "glow edge" : "fi"} x={x + c * cell + 1.5} y={y + r * cell + 1.5} width={cell - 3} height={cell - 3} rx={cell > 12 ? 2 : 0.5} />;
      })}
    </g>
  );
}

export function OneBite() {
  const at = { row: 1, col: 3 };
  return (
    <Plate
      height={170}
      says="A bar with four rows of five pieces. A bite at the fourth piece of the second row takes six pieces: the fourth and fifth of the second row, of the third and of the last."
      caption="A bite at the fourth piece of the second row takes six: the fourth and the fifth of this row and of both rows below. The red one is poisoned."
    >
      <Pieces x={20} y={20} cell={34} bar={full(4, 5)} goes={at} />
      <Arrow from={[208, 88]} to={[262, 88]} />
      <Pieces x={284} y={20} cell={34} bar={bite(full(4, 5), at)} whole={[4, 5]} />
    </Plate>
  );
}

/** All shapes that are left of a bar with two rows of three. */
export function FromTheEnd() {
  const cell = 24;
  const shapes = [1, 2, 3].flatMap((a) => Array.from({ length: a + 1 }, (_, b) => [a, b]));
  return (
    <Plate
      height={322}
      says="The nine shapes that can be left of a bar with two rows of three. Three of them are bad for whoever has the turn: the poisoned piece alone, two pieces above one, and three pieces above two. From each of the six others a bite leads to a bad one."
      caption="All that can be left of a bar with two rows of three. In a frame: the shapes that are bad for whoever has the turn. From each of the others a bite, in pink, leads into a frame."
    >
      {shapes.map(([a, b]) => {
        const [x, y] = [30 + (a - 1) * 150, 14 + b * 78];
        const bar = [a, b];
        const best = winning(bar)[0];
        return (
          <g key={`${a}${b}`}>
            {!best && <rect className="soft edge" x={x - 13} y={y - 10} width={a * cell + 26} height={68} rx={5} />}
            <Pieces x={x} y={y} cell={cell} bar={bar} whole={[b ? 2 : 1, a]} goes={best} />
          </g>
        );
      })}
    </Plate>
  );
}

export function Stolen() {
  const reply = { row: 1, col: 2 };
  const corner = { row: 2, col: 3 };
  const small = bite(full(3, 4), corner);
  const cell = 27;
  return (
    <Plate
      height={330}
      says="Above: a bar of three rows of four. You eat the corner piece, then I bite at the third piece of the second row. Below: you bite at the third piece of the second row at once. The same shape is left, and now it is my turn."
      caption="Above, my answer to your small bite. Below, you take my answer as your first bite. The same shape is left, but now it is my turn."
    >
      <Pieces x={6} y={34} cell={cell} bar={full(3, 4)} goes={corner} />
      <Arrow from={[122, 74]} to={[176, 74]} />
      <Pieces x={186} y={34} cell={cell} bar={small} whole={[3, 4]} goes={reply} />
      <Arrow from={[302, 74]} to={[356, 74]} />
      <Pieces x={366} y={34} cell={cell} bar={bite(small, reply)} whole={[3, 4]} />
      <text x={6} y={20}>you eat the corner</text>
      <text x={186} y={20}>I answer</text>
      <Pieces x={6} y={204} cell={cell} bar={full(3, 4)} goes={reply} />
      <Arrow from={[122, 244]} to={[356, 244]} />
      <Pieces x={366} y={204} cell={cell} bar={bite(full(3, 4), reply)} whole={[3, 4]} />
      <text x={6} y={190}>you begin with my answer</text>
      <text className="tq" x={474} y={146} textAnchor="end">your turn</text>
      <text className="ta" x={474} y={316} textAnchor="end">my turn</text>
    </Plate>
  );
}

export function Mirror() {
  const cell = 26;
  const corner = bite(full(5, 5), { row: 1, col: 1 });
  const you = { row: 0, col: 3 };
  const after = bite(corner, you);
  const me = { row: 3, col: 0 };
  const y = 14;
  return (
    <Plate
      height={186}
      says="A square bar with five rows. The first bite leaves only the top row and the left column. The other player takes two pieces from the row, and the first takes two from the column."
      caption="The first bite leaves two arms of the same length. Whatever is then eaten from one arm, you eat from the other."
    >
      <Pieces x={6} y={y} cell={cell} bar={full(5, 5)} goes={{ row: 1, col: 1 }} />
      <Pieces x={174} y={y} cell={cell} bar={corner} whole={[5, 5]} goes={you} />
      <Pieces x={342} y={y} cell={cell} bar={after} whole={[5, 5]} goes={me} />
      <path className="q dash" d={path([[342, y], [342 + 5 * cell, y + 5 * cell]])} />
      <text x={6} y={y + 5 * cell + 28}>you</text>
      <text x={174} y={y + 5 * cell + 28}>the other</text>
      <text x={342} y={y + 5 * cell + 28}>you again</text>
    </Plate>
  );
}

export function NoPattern() {
  const cell = 16;
  const at = [4, 5, 6, 7, 8, 9, 10, 11, 12, 13];
  return (
    <Plate
      height={322}
      says={`The one winning first bite on bars with three rows. ${at.map((n) => ((b) => `With ${n} pieces in a row, it is at piece ${b.col + 1} of row ${b.row + 1}`)(winning(full(3, n))[0])).join(". ")}.`}
      caption="In pink, the one bite that wins at the beginning, on bars with three rows of 4 to 13 pieces. It seems to take turns between the second row and the third, until 10 and 11."
    >
      {at.map((n, i) => {
        const [x, y] = [i < 5 ? 30 : 266, 4 + (i % 5) * 66];
        return (
          <g key={n}>
            <Pieces x={x} y={y} cell={cell} bar={full(3, n)} goes={winning(full(3, n))[0]} />
            <text className="tq" x={x - 8} y={y + 30} textAnchor="end">{n}</text>
          </g>
        );
      })}
    </Plate>
  );
}

export function Divisors() {
  const cell = 62;
  const [x, y] = [116, 12];
  return (
    <Plate
      height={212}
      says="The twelve divisors of 72 as a bar. The top row is 1, 2, 4, 8, the second 3, 6, 12, 24, the third 9, 18, 36, 72. Whoever names 12 takes 12, 24, 36 and 72."
      caption="The divisors of 72 as a bar: to the right times 2, downwards times 3. Whoever says 12 takes 12, 24, 36 and 72 out of the game."
    >
      {[1, 3, 9].flatMap((t, r) =>
        [1, 2, 4, 8].map((e, c) => {
          const goes = r > 0 && c > 1;
          return (
            <g key={t * e}>
              <rect className={r + c === 0 ? "fa" : goes ? "glow edge" : "fi"} x={x + c * cell + 2} y={y + r * cell + 2} width={cell - 4} height={cell - 4} rx={3} />
              <text className={`big ${goes ? "" : "on"}`} x={x + (c + 0.5) * cell} y={y + (r + 0.5) * cell + 8} textAnchor="middle">{t * e}</text>
            </g>
          );
        }),
      )}
    </Plate>
  );
}

export function Endless() {
  const cell = 28;
  const rows = [
    { bar: [13, 4], note: "you bite in the lower row", goes: { row: 0, col: 5 } },
    { bar: [4, 4], note: "you bite in the upper row", goes: { row: 1, col: 3 } },
  ];
  return (
    <Plate
      height={272}
      says="A bar with two rows that go on to the right without end. If the first player leaves four pieces in the lower row, the second leaves five in the upper one. If the first player cuts both rows to four pieces, the second takes the last piece of the lower one."
      caption="Two rows without an end. Whatever your first bite is, the pink bite answers it, and leaves the upper row one piece longer than the lower one."
    >
      {rows.map(({ bar, note, goes }, i) => (
        <g key={note}>
          <text x={6} y={22 + i * 140}>{note}</text>
          <Pieces x={6} y={36 + i * 140} cell={cell} bar={bar} whole={[2, 13]} goes={goes} />
          {i === 0 && [376, 386, 396].map((dot) => <circle key={dot} className="fi" cx={dot + 2} cy={50 + i * 140} r={1.8} />)}
        </g>
      ))}
    </Plate>
  );
}
