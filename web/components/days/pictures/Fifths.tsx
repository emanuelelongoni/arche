import { COMMA, FIFTH, miss, within } from "../../../lib/days/fifths";
import { Plate, path } from "./Plate";

export function Strings() {
  const strings: [number, string, string][] = [[1, "the whole string", "1"], [2 / 3, "a fifth higher", "⅔"], [1 / 2, "an octave higher", "½"]];
  const [x, long] = [20, 440];
  return (
    <Plate
      height={226}
      says="Three strings. The whole one sounds the first note. Two thirds of it sound a fifth higher, and half of it sounds an octave higher."
      caption="The same string three times. Two thirds of it sound a fifth higher, one half an octave higher."
    >
      {strings.map(([part, name, sign], i) => {
        const y = 34 + i * 74;
        const end = x + long * part;
        return (
          <g key={name}>
            <path className="q" d={path([[end, y], [x + long, y]])} />
            {[-1, 1].map((s) => <path key={s} className="a" d={`M${x} ${y}Q${(x + end) / 2} ${y + s * 30} ${end} ${y}`} />)}
            {[x, end].map((at) => <path key={at} className="l wide" d={path([[at, y - 12], [at, y + 12]])} />)}
            <text x={(x + end) / 2} y={y + 6} textAnchor="middle">{sign}</text>
            <text className="tq" x={x} y={y + 34}>{name}</text>
          </g>
        );
      })}
    </Plate>
  );
}

export function TwoLadders() {
  const x = (cents: number) => 14 + cents * 0.0526;
  const near = (cents: number) => 14 + (cents - 8360) * 0.0526 * 120;
  return (
    <Plate
      height={312}
      says="Two rows of steps from the same beginning. Seven octaves above, twelve pure fifths below. The fifths end a little further to the right. Under them the end of both rows, a hundred and twenty times as wide."
      caption="Seven octaves, and twelve pure fifths. Below, the end of both rows, a hundred and twenty times as wide. The fifths go on for almost a quarter of a semitone."
    >
      {Array.from({ length: 7 }, (_, i) => <rect key={i} className={i % 2 ? "soft edge" : "g ring"} x={x(i * 1200)} y={40} width={x(1200) - x(0)} height={42} />)}
      {Array.from({ length: 12 }, (_, i) => <rect key={i} className={i % 2 ? "fa" : "fi"} x={x(i * FIFTH) + 0.5} y={112} width={FIFTH * 0.0526 - 1} height={42} />)}
      <text x={x(0)} y={26}>2 · 2 · 2 · 2 · 2 · 2 · 2</text>
      <text x={x(0)} y={186}>twelve factors of 3/2</text>
      <path className="q dash" d={path([[x(8360), 158], [x(8360), 172], [14, 206], [14, 214]]) + path([[x(8430), 158], [near(8430), 214]])} />
      <rect className="soft edge" x={14} y={218} width={near(8400) - 14} height={38} />
      <rect className="fa" x={14} y={262} width={near(8400 + COMMA) - 14} height={38} />
      <rect className="glow" x={near(8400)} y={218} width={near(8400 + COMMA) - near(8400)} height={38} />
      <text x={(near(8400) + near(8400 + COMMA)) / 2} y={243} textAnchor="middle">the gap</text>
    </Plate>
  );
}

export function NearMisses() {
  const x = (n: number) => 20 + n * 8.3;
  const y = (cents: number) => 150 - cents * 0.19;
  const records = [1, 2, 5, 12, 41, 53];
  return (
    <Plate
      height={296}
      says="For 1 to 53 pure fifths, how far the last note is from the nearest octave of the first, above or below. After 12 fifths it is 23 cents too high, after 41 it is 20 too low, and after 53 not quite 4 too high."
      caption="How far the last note is from the first or an octave of it, after 1 to 53 pure fifths: too high above the line, too low below it. Pink: closer than ever before."
    >
      <path className="l" d={path([[x(0), y(0)], [x(54), y(0)]])} />
      {Array.from({ length: 53 }, (_, i) => i + 1).map((n) => (
        <path key={n} className={records.includes(n) ? "a wide" : "q firm"} d={path([[x(n), y(0)], [x(n), y(miss(n))]])} />
      ))}
      {records.map((n) => {
        const up = miss(n) > 0;
        return <text key={n} className="ta" x={x(n)} y={up && n > 2 ? y(0) + 20 : y(miss(n)) + (up ? -8 : 20)} textAnchor="middle">{n}</text>;
      })}
      <text className="tq" x={x(54)} y={16} textAnchor="end">too high</text>
      <text className="tq" x={x(54)} y={288} textAnchor="end">too low</text>
    </Plate>
  );
}

/** Twelve fifths round a circle, with what each of them lacks. */
function Round({ x, lacks, title }: { x: number; lacks: number[]; title: string }) {
  const names = ["C", "G", "D", "A", "E", "B", "F♯", "C♯", "G♯", "E♭", "B♭", "F"];
  const at = (k: number, r: number): [number, number] => [x + r * Math.sin((k * Math.PI) / 6), 112 - r * Math.cos((k * Math.PI) / 6)];
  return (
    <g>
      {lacks.map((cents, k) => {
        const [a, b] = [at(k + 0.12, 68), at(k + 0.88, 68)];
        return <path key={k} className={cents > 10 ? "a thick" : cents > 0 ? "a wide" : "l"} d={`M${a.join(" ")}A68 68 0 0 1 ${b.join(" ")}`} />;
      })}
      {names.map((name, k) => <text key={name} x={at(k, 90)[0]} y={at(k, 90)[1] + 6} textAnchor="middle">{name}</text>)}
      <text className="tq" x={x} y={118} textAnchor="middle">{title}</text>
    </g>
  );
}
export function WhereItGoes() {
  return (
    <Plate
      height={226}
      says="Two circles of twelve fifths. On the left eleven fifths are pure, and the one from G sharp to E flat carries the whole gap. On the right each of the twelve carries a twelfth of it."
      caption="Left, eleven pure fifths, and one that takes the whole gap, the wolf. Right, each of the twelve takes a twelfth."
    >
      <Round x={120} title="one wolf" lacks={Array.from({ length: 12 }, (_, k) => (k === 8 ? COMMA : 0))} />
      <Round x={360} title="shared" lacks={Array<number>(12).fill(COMMA / 12)} />
    </Plate>
  );
}

export function Frets() {
  const [x, long] = [16, 448];
  const place = (k: number) => x + long * (1 - 2 ** (-k / 12));
  const pure = x + long / 3;
  return (
    <Plate
      height={200}
      says="The neck of a guitar with its frets up to the fourteenth. The seventh and the twelfth are marked, and the twelfth halves the string. The frets come closer and closer. The seventh is almost at a third of the string, where the pure fifth is."
      caption="Each fret shortens the string by the same factor, and the twelfth halves it. For a pure fifth the seventh would be at the dashed line, a third of the way. It misses it by less than a thousandth of the string."
    >
      <rect className="glow" x={x} y={34} width={place(14) - x} height={92} />
      {Array.from({ length: 15 }, (_, k) => <path key={k} className={k === 7 || k === 12 ? "a wide" : "q firm"} d={path([[place(k), 34], [place(k), 126]])} />)}
      {[0, 1, 2, 3].map((s) => <path key={s} className="l" d={path([[x, 50 + s * 20], [x + long, 50 + s * 20]])} />)}
      <path className="l dash" d={path([[pure, 14], [pure, 146]])} />
      <path className="l wide" d={path([[x + long, 40], [x + long, 120]])} />
      {[7, 12].map((k) => <text key={k} className="ta" x={place(k)} y={170} textAnchor="middle">{k}</text>)}
      <text className="tq" x={x + long} y={170} textAnchor="end">bridge</text>
    </Plate>
  );
}

export function WhatItCosts() {
  const wants: [string, number, string][] = [["fifth", FIFTH, "3 : 2"], ["fourth", 1200 - FIFTH, "4 : 3"], ["major third", 1200 * Math.log2(5 / 4), "5 : 4"], ["minor third", 1200 * Math.log2(6 / 5), "6 : 5"]];
  const y = (i: number) => 30 + i * 48;
  const mid = 320;
  return (
    <Plate
      height={230}
      says="How far twelve equal steps to the octave are from the simple ratios. The fifth is about 2 hundredths of a semitone too narrow, the fourth 2 too wide, the major third 14 too wide, the minor third 16 too narrow."
      caption="How far twelve equal steps to the octave miss the simple ratios, in hundredths of a semitone, rounded: to the left too narrow, to the right too wide. The thirds pay most."
    >
      <path className="l" d={path([[mid, 8], [mid, y(3) + 24]])} />
      {wants.map(([name, pure, ratio], i) => {
        const off = Math.round(within(pure) / 100) * 100 - pure;
        const to = mid + off * 7;
        return (
          <g key={name}>
            <text x={10} y={y(i) + 6}>{name}</text>
            <text className="tq" x={130} y={y(i) + 6}>{ratio}</text>
            <rect className="fa" x={Math.min(mid, to)} y={y(i) - 9} width={Math.abs(off * 7)} height={18} />
            <text x={off > 0 ? to + 10 : mid + 10} y={y(i) + 6}>{Math.round(Math.abs(off))}</text>
          </g>
        );
      })}
      <text className="tq" x={mid - 12} y={222} textAnchor="end">too narrow</text>
      <text className="tq" x={mid + 12} y={222}>too wide</text>
    </Plate>
  );
}
