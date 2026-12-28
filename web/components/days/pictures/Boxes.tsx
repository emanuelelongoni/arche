import { alone, chance, loops } from "../../../lib/days/boxes";
import { Arrow, Plate, path } from "./Plate";

const CELL = 40;
/** A box: its number above, and below it the number that lies in it. */
function Box({ x, y, name, inside, mark }: { x: number; y: number; name: ReactLabel; inside?: ReactLabel; mark?: boolean }) {
  return (
    <g>
      <rect className={mark ? "fa" : "fi"} x={x - CELL / 2} y={y - CELL / 2} width={CELL} height={CELL} rx={3} />
      <text className="big on" x={x} y={y + 8} textAnchor="middle">{name}</text>
      {inside !== undefined && (
        <>
          <rect className="g edge" x={x - CELL / 2} y={y + CELL / 2 + 3} width={CELL} height={28} rx={2} />
          <text x={x} y={y + CELL / 2 + 23} textAnchor="middle">{inside}</text>
        </>
      )}
    </g>
  );
}
type ReactLabel = string | number;

/** Things on a circle, joined by arrows in one direction. */
function Ring({ x, y, r, names, size = 17, mark = [], className = "a" }: { x: number; y: number; r: number; names: ReactLabel[]; size?: number; mark?: ReactLabel[]; className?: string }) {
  const at = (i: number): [number, number] => {
    const turn = -Math.PI / 2 + (2 * Math.PI * i) / names.length;
    return [x + r * Math.cos(turn), y + r * Math.sin(turn)];
  };
  return (
    <g>
      {names.length === 1 ? (
        <path className={className} d={`M${x - 8} ${y + size - 2}C${x - 44} ${y + 62} ${x + 44} ${y + 62} ${x + 8} ${y + size + 2}`} />
      ) : (
        names.map((name, i) => {
          const [a, b] = [at(i), at(i + 1)];
          const far = Math.hypot(b[0] - a[0], b[1] - a[1]);
          const part = (t: number): [number, number] => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t];
          const free = (size * 1.25) / far;
          return <Arrow key={name} className={className} from={part(free)} to={part(1 - free)} />;
        })
      )}
      {names.map((name, i) => {
        const [cx, cy] = names.length === 1 ? [x, y] : at(i);
        return (
          <g key={name}>
            <circle className={mark.includes(name) ? "fa" : "fi"} cx={cx} cy={cy} r={size} />
            <text className="on" x={cx} y={cy + 6} textAnchor="middle">{name}</text>
          </g>
        );
      })}
    </g>
  );
}

export function TwoPeople() {
  return (
    <Plate
      height={196}
      says="Two people and two boxes. Either each number lies in its own box, and then both people win if each opens the box with their own number. Or the numbers are exchanged, and then both fail."
      caption="Two people, two boxes, and each opens the box with their own number. Either both are right or both are wrong."
    >
      {[[1, 2], [2, 1]].map((inside, i) => (
        <g key={i}>
          <Box x={92 + i * 250} y={64} name={1} inside={inside[0]} mark={!i} />
          <Box x={142 + i * 250} y={64} name={2} inside={inside[1]} mark={!i} />
          <text className={i ? "tq" : "ta"} x={117 + i * 250} y={162} textAnchor="middle">{i ? "both are wrong" : "both are right"}</text>
        </g>
      ))}
    </Plate>
  );
}

/** What lies in the eight boxes of the picture. */
export const EIGHT = [3, 1, 4, 2, 6, 8, 7, 5];
export function EightBoxes() {
  const found = loops(EIGHT.map((k) => k - 1)).map((l) => l.map((i) => i + 1));
  return (
    <Plate
      height={336}
      says="Eight boxes hold the numbers 3, 1, 4, 2, 6, 8, 7, 5 in this order. Box 1 leads to 3, 3 to 4, 4 to 2, and 2 back to 1. Box 5 leads to 6, 6 to 8, and 8 back to 5. Box 7 holds its own number."
      caption="Above, eight boxes and what lies in them. Below, where each box sends you: a loop of four, a loop of three, and box 7, which holds its own number."
    >
      {EIGHT.map((inside, i) => <Box key={i} x={44 + i * 56} y={26} name={i + 1} inside={inside} />)}
      <Ring x={104} y={228} r={66} names={found[0]} />
      <Ring x={284} y={232} r={56} names={found[1]} />
      <Ring x={420} y={222} r={0} names={found[2]} />
    </Plate>
  );
}

export function TwoKindsOfLuck() {
  const single = alone(100);
  // With the plan, a loop of L > 50 boxes has the chance 1/L, and then 100 − L people find their number.
  const plan = Array.from({ length: 101 }, (_, found) => (found === 100 ? chance(100) : found < 50 ? 1 / (100 - found) : 0));
  const x = (k: number) => 40 + k * 4.1;
  const tall = 330;
  return (
    <Plate
      height={330}
      says="How many of the hundred find their number. If each opens fifty boxes at random, it is nearly always between 35 and 65, and practically never a hundred. With the plan it is less than fifty, each number with a small chance, or all hundred, with a chance of about 31 in a hundred."
      caption="How many of the hundred find their number, and how likely each result is. Above, each opens fifty boxes at random. Below, all follow the plan: fewer than fifty succeed, or everybody."
    >
      {[{ of: single, base: 86, name: "at random" }, { of: plan, base: 286, name: "with the plan" }].map(({ of, base, name }) => (
        <g key={name}>
          <path className="l" d={path([[x(-1), base], [x(101.5), base]])} />
          {of.map((p, k) => p * tall > 0.15 && <rect key={k} className={k === 100 ? "fa" : "fi"} x={x(k) - 1.6} y={base - p * tall} width={k === 100 ? 4.4 : 3.2} height={p * tall} />)}
          <text x={x(0)} y={base - 62}>{name}</text>
          {[0, 50, 100].map((k) => <text key={k} className="tq" x={x(k)} y={base + 22} textAnchor="middle">{k}</text>)}
        </g>
      ))}
      <text className="ta" x={x(98)} y={286 - chance(100) * tall + 14} textAnchor="end">≈ 31 in 100</text>
    </Plate>
  );
}

export function MorePeople() {
  const x = (n: number) => 56 + n * 9.9;
  const y = (p: number) => 206 - p * 340;
  const limit = 1 - Math.log(2);
  return (
    <Plate
      height={250}
      says="The chance to win with the plan, for 2, 4, 6 and so on up to 40 people. It falls from one half and stays above a line at 1 − ln 2, about 30.7 in a hundred."
      caption="The chance to win with the plan, for 2, 4, 6 and up to 40 people. It falls with every pair that joins, and never reaches the dashed line, at 1 − ln 2, about 30.7 in a hundred."
    >
      <path className="l" d={path([[x(0), 14], [x(0), y(0)], [x(41.5), y(0)]])} />
      <path className="a dash" d={path([[x(0), y(limit)], [x(41.5), y(limit)]])} />
      {Array.from({ length: 20 }, (_, i) => 2 * i + 2).map((n) => (
        <g key={n}>
          <path className="q" d={path([[x(n), y(0)], [x(n), y(chance(n))]])} />
          <circle className="fi" cx={x(n)} cy={y(chance(n))} r={5} />
        </g>
      ))}
      <text className="tq" x={x(0) - 8} y={y(0.5) + 6} textAnchor="end">½</text>
      <text className="tq" x={x(0) - 8} y={y(0) + 6} textAnchor="end">0</text>
      {[2, 10, 20, 30, 40].map((n) => <text key={n} className="tq" x={x(n)} y={232} textAnchor="middle">{n}</text>)}
    </Plate>
  );
}

export function OneExchange() {
  const names = Array.from({ length: 12 }, (_, i) => i + 1);
  const at = (cx: number, r: number, i: number): [number, number] => [cx + r * Math.sin((2 * Math.PI * (i - 1)) / 12), 112 - r * Math.cos((2 * Math.PI * (i - 1)) / 12)];
  const arrow = (cx: number, from: number, to: number, className: string) => {
    const [a, b] = [at(cx, 88, from), at(cx, 88, to)];
    const far = Math.hypot(b[0] - a[0], b[1] - a[1]);
    const part = (t: number): [number, number] => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t];
    return <Arrow key={`${from}-${to}`} className={className} from={part(16 / far)} to={part(1 - 16 / far)} />;
  };
  return (
    <Plate
      height={226}
      says="Left, one loop of twelve boxes. Right, the numbers in the boxes 6 and 12 have been exchanged. Now box 6 leads to 1 and box 12 to 7, and there are two loops of six."
      caption="Left, a loop of twelve boxes. Right, the contents of the boxes 6 and 12 have been exchanged: 6 now leads to 1, and 12 to 7. Two loops of six."
    >
      {[112, 368].map((cx, side) => (
        <g key={cx}>
          {names.map((n) => (side && n % 6 === 0 ? arrow(cx, n, n === 6 ? 1 : 7, "a wide") : arrow(cx, n, (n % 12) + 1, "q firm")))}
          {names.map((n) => (
            <g key={n}>
              <circle className={n % 6 === 0 ? "fa" : "fi"} cx={at(cx, 88, n)[0]} cy={at(cx, 88, n)[1]} r={14} />
              <text className="on" x={at(cx, 88, n)[0]} y={at(cx, 88, n)[1] + 5.5} textAnchor="middle">{n}</text>
            </g>
          ))}
        </g>
      ))}
    </Plate>
  );
}

/** The cables of the second day: which letters they exchange. */
const CABLES: Record<string, string> = { B: "K", T: "R", A: "M", W: "O" };
export function Letters() {
  const before = [["B", "T", "E", "L"], ["A", "F", "W"]];
  const after = before.map((l) => l.map((c) => CABLES[c] ?? c));
  return (
    <Plate
      height={180}
      says="Left, a loop of the letters B, T, E, L and a loop of A, F, W. Right, after four cables have been plugged in, the loops are K, R, E, L and M, F, O. The lengths are still four and three."
      caption="Left, two loops of letters without any cables. Right, the wheels stand as before, and four cables exchange B with K, T with R, A with M and W with O. Other letters, and still a loop of four and a loop of three."
    >
      {[before, after].map((pair, side) => (
        <g key={side}>
          <Ring x={66 + side * 244} y={82} r={50} size={15} names={pair[0]} mark={side ? Object.values(CABLES) : []} />
          <Ring x={186 + side * 244} y={90} r={34} size={15} names={pair[1]} mark={side ? Object.values(CABLES) : []} />
        </g>
      ))}
    </Plate>
  );
}
