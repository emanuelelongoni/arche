import { angle } from "../../../lib/days/corner";
import { Plate, path, wedge, W } from "./Plate";

type P = [number, number, number];
const less = (a: P, b: P): P => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
const cross = (a: P, b: P): P => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot = (a: P, b: P) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const unit = (a: P): P => a.map((v) => v / Math.sqrt(dot(a, a))) as P;

/** The faces of the solid without dents that has these corners, the middle of space inside, each face in order round its edge. */
function facesOf(corners: P[]) {
  const seen = new Set<string>();
  const faces: { out: P; corners: P[] }[] = [];
  corners.forEach((a, i) =>
    corners.slice(i + 1).forEach((b, j) =>
      corners.slice(i + j + 2).forEach((c) => {
        let out = unit(cross(less(b, a), less(c, a)));
        if (dot(out, a) < 0) out = out.map((v) => -v) as P;
        const height = dot(out, a);
        if (corners.some((p) => dot(out, p) > height + 1e-6)) return;
        const on = corners.filter((p) => dot(out, p) > height - 1e-6);
        const key = on.map((p) => corners.indexOf(p)).join();
        if (seen.has(key)) return;
        seen.add(key);
        const middle = on.reduce<P>((m, p) => [m[0] + p[0] / on.length, m[1] + p[1] / on.length, m[2] + p[2] / on.length], [0, 0, 0]);
        const u = unit(less(on[0], middle));
        const v = cross(out, u);
        const turn = (p: P) => Math.atan2(dot(less(p, middle), v), dot(less(p, middle), u));
        faces.push({ out, corners: on.toSorted((p, q) => turn(p) - turn(q)) });
      }),
    ),
  );
  return faces;
}

/** Seen from in front, after a turn about the upright axis and a tilt towards the reader: right, up, near. */
const seen = (turn: number, tilt: number) => ([x, y, z]: P): P => {
  const [a, b] = [x * Math.cos(turn) + z * Math.sin(turn), z * Math.cos(turn) - x * Math.sin(turn)];
  return [a, y * Math.cos(tilt) - b * Math.sin(tilt), b * Math.cos(tilt) + y * Math.sin(tilt)];
};
const light = unit([-0.5, 0.75, 0.6]);

function Drawn({ corners, x, y, r, turn, tilt, dark }: { corners: P[]; x: number; y: number; r: number; turn: number; tilt: number; dark?: number }) {
  const look = seen(turn, tilt);
  const size = r / Math.sqrt(dot(corners[0], corners[0]));
  return facesOf(corners).map((face) => {
    const out = look(face.out);
    if (out[2] <= 1e-6) return null;
    const flat = face.corners.map(look).map(([a, b]) => [x + a * size, y - b * size]);
    const full = face.corners.length === dark;
    return <path key={flat.join()} className={full ? "fi edged" : "face"} fillOpacity={full ? 1 : 0.42 - 0.34 * Math.max(0, dot(out, light))} d={path(flat, true)} />;
  });
}

const PHI = (1 + Math.sqrt(5)) / 2;
const signs = [1, -1];
const cube = signs.flatMap((a) => signs.flatMap((b) => signs.map((c): P => [a, b, c])));
/** The three turns of a corner that lies in a plane of two axes. */
const round = (a: number, b: number): P[] => signs.flatMap((s) => signs.flatMap((t): P[] => [[0, s * a, t * b], [s * a, t * b, 0], [t * b, 0, s * a]]));
const icosahedron = round(1, PHI);
const dodecahedron = [...cube, ...round(1 / PHI, PHI)];
const octahedron = signs.flatMap((s): P[] => [[s, 0, 0], [0, s, 0], [0, 0, s]]);
const tetrahedron: P[] = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]];

const FIVE: { corners: P[]; sides: number; many: number; turn: number; tilt: number }[] = [
  { corners: tetrahedron, sides: 3, many: 3, turn: 0.35, tilt: 0.3 },
  { corners: octahedron, sides: 3, many: 4, turn: 0.45, tilt: 0.35 },
  { corners: cube, sides: 4, many: 3, turn: 0.5, tilt: 0.42 },
  { corners: icosahedron, sides: 3, many: 5, turn: 0.2, tilt: 0.25 },
  { corners: dodecahedron, sides: 5, many: 3, turn: 0.3, tilt: 0.3 },
];

export function TwoDiscs() {
  return (
    <Plate
      height={262}
      says="The five solids, each with the gaps of all its corners put together below: 4 times 180 degrees, 6 times 120, 8 times 90, 12 times 60 and 20 times 36. Each time they fill two full discs."
      caption="The five solids, with the gaps of all their corners laid side by side. They always fill two discs."
    >
      {FIVE.map(({ corners, sides, many, turn, tilt }, i) => {
        const x = 48 + i * 96;
        const gap = 360 - many * angle(sides as 3);
        const each = Math.round(360 / gap);
        return (
          <g key={i}>
            <Drawn corners={corners} x={x} y={52} r={43} turn={turn} tilt={tilt} />
            {[146, 212].map((y) =>
              Array.from({ length: each }, (_, n) => <path key={`${y}${n}`} className="soft edge" d={wedge(x, y, 27, 90 + n * gap, 90 + (n + 1) * gap)} />),
            )}
            <text x={x} y={259} textAnchor="middle">{`${corners.length} × ${Math.round(gap)}°`}</text>
          </g>
        );
      })}
    </Plate>
  );
}

/** The corners of an icosahedron cut off at a third of each edge: twelve pentagons and twenty hexagons. */
const football = icosahedron.flatMap((a) => icosahedron.filter((b) => Math.abs(dot(less(a, b), less(a, b)) - 4) < 1e-6).map((b): P => [(2 * a[0] + b[0]) / 3, (2 * a[1] + b[1]) / 3, (2 * a[2] + b[2]) / 3]));

export function Football() {
  const look = seen(0.25, 0.35);
  const inSight = [...new Set(facesOf(football).filter((f) => look(f.out)[2] > 1e-6).flatMap((f) => f.corners))].map(look);
  return (
    <Plate
      height={300}
      says="A football of flat black pentagons and pale hexagons, with a dot at every corner for an atom of carbon."
      caption="Twelve pentagons, twenty hexagons, sixty corners. With an atom at every corner, it is the ball of carbon."
    >
      <Drawn corners={football} x={W / 2} y={150} r={138} turn={0.25} tilt={0.35} dark={5} />
      {inSight.map(([a, b]) => {
        const size = 138 / Math.sqrt(dot(football[0], football[0]));
        return <circle key={`${a},${b}`} className="fa" cx={+(W / 2 + a * size).toFixed(2)} cy={+(150 - b * size).toFixed(2)} r={5.5} />;
      })}
    </Plate>
  );
}

export function Eighth() {
  const [cx, cy, r] = [W / 2, 162, 132];
  const look = seen(-0.35, 0.5);
  const rad = Math.PI / 180;
  const at = (lat: number, lon: number) => look([Math.cos(lat * rad) * Math.sin(lon * rad), Math.sin(lat * rad), Math.cos(lat * rad) * Math.cos(lon * rad)]);
  const flat = ([a, b]: P) => [cx + r * a, cy - r * b];
  /** Only what is in front. */
  const front = (points: P[]) => {
    const parts: number[][][] = [[]];
    for (const p of points) {
      if (p[2] >= 0) parts[parts.length - 1].push(flat(p));
      else if (parts[parts.length - 1].length) parts.push([]);
    }
    return parts.filter((p) => p.length > 1).map((p) => path(p)).join("");
  };
  const steps = (from: number, to: number) => Array.from({ length: 31 }, (_, n) => from + ((to - from) * n) / 30);
  const sides = [...steps(90, 0).map((lat) => at(lat, 0)), ...steps(0, 90).map((lon) => at(0, lon)), ...steps(0, 90).map((lat) => at(lat, 90))];
  const [pole, west, east] = [flat(at(90, 0)), flat(at(0, 0)), flat(at(0, 90))];
  const mark = (points: P[]) => path(points.map(flat));
  return (
    <Plate
      height={308}
      says="A globe with a triangle from the North Pole to the equator, a quarter of the way along it and back. All three corners are right angles."
      caption="Three right angles in one triangle. Eight of these cover the globe."
    >
      <circle className="l" cx={cx} cy={cy} r={r} />
      <path className="q firm" d={[-60, -30, 0, 30, 60].map((lat) => front(steps(-180, 180).flatMap((lon) => [at(lat, lon), at(lat, lon + 6)]))).join("")} />
      <path className="q firm" d={Array.from({ length: 12 }, (_, n) => front(steps(-90, 90).map((lat) => at(lat, n * 30)))).join("")} />
      <path className="glow" d={path(sides.map(flat), true)} />
      <path className="a wide" d={path(sides.map(flat), true)} />
      <path className="a" d={`${mark([at(10, 0), at(10, 10), at(0, 10)])}${mark([at(10, 90), at(10, 80), at(0, 80)])}${mark([at(80, 0), at(76, 45), at(80, 90)])}`} />
      {[pole, west, east].map(([a, b]) => <circle key={a} className="fa" cx={a} cy={b} r={5} />)}
      <text x={pole[0]} y={cy - r - 10} textAnchor="middle">90°</text>
      <text x={west[0] - 12} y={west[1] + 22} textAnchor="middle">90°</text>
      <text x={east[0] + 12} y={east[1] + 20}>90°</text>
    </Plate>
  );
}

export function Pizza() {
  const half = 0.36;
  /** A place on the slice, from the tip (0) to the crust (1) and from edge to edge (−1 to 1), as it lies flat: how far from the crust, how far to the side. */
  const flat = (r: number, s: number) => [1 - r * Math.cos(s * half), r * Math.sin(s * half)];
  const hanging = (r: number, s: number): P => {
    const [far, side] = flat(r, s);
    const R = 0.62;
    return [side, -R * (1 - Math.cos(far / R)), R * Math.sin(far / R)];
  };
  const held = (r: number, s: number): P => {
    const [far, side] = flat(r, s);
    const R = 0.33;
    return [R * Math.sin(side / R), R * (1 - Math.cos(side / R)), far];
  };
  const look = seen(-0.75, 0.42);
  const range = (from: number, to: number) => Array.from({ length: 25 }, (_, n) => from + ((to - from) * n) / 24);
  const slice = (x: number, bend: typeof held, label: string) => {
    const place = ([a, b]: P) => [x + 190 * a, 60 - 190 * b];
    const at = (r: number, s: number) => place(look(bend(r, s)));
    const topping = (r: number, s: number) => path(range(0, 2 * Math.PI).map((t) => at(r + 0.062 * Math.cos(t), s + (0.062 * Math.sin(t)) / (r * half))), true);
    return (
      <g>
        <path className="glow" d={path([...range(0, 1).map((r) => at(r, -1)), ...range(-1, 1).map((s) => at(1, s)), ...range(1, 0).map((r) => at(r, 1))], true)} />
        <path className="l" d={path([...range(0, 1).map((r) => at(r, -1)), ...range(-1, 1).map((s) => at(1, s)), ...range(1, 0).map((r) => at(r, 1))], true)} />
        <path className="fa" d={path([...range(-1, 1).map((s) => at(0.92, s)), ...range(1, -1).map((s) => at(1.02, s))], true)} />
        <path className="fa" d={[[0.76, 0.45], [0.7, -0.42], [0.47, 0.1]].map(([r, s]) => topping(r, s)).join("")} />
        <text x={x - 62} y={262} textAnchor="middle">{label}</text>
      </g>
    );
  };
  return (
    <Plate
      height={272}
      says="Two slices of pizza held at the crust. The flat one hangs down at the tip. The one that is bent across stays straight along its length."
      caption="Flat across, it can bend along its length, and the tip drops. Bent most strongly straight across, it stays straight along its length."
    >
      {slice(180, hanging, "flat across")}
      {slice(410, held, "bent across")}
    </Plate>
  );
}

export function Net() {
  const a = 62;
  const h = (a * Math.sqrt(3)) / 2;
  const [x, y] = [24, 82];
  /** A corner of the grid of triangles: steps to the right, and rows down, each row half a step further. */
  const at = (n: number, row: number) => [x + (n + row / 2) * a, y + row * h];
  const up = (n: number, row: number) => [at(n, row + 1), at(n - 0, row), at(n + 1, row)];
  const strip = [0, 1, 2].flatMap((n) => [up(n, 0), [at(n + 1, 0), at(n, 1), at(n + 1, 1)]]);
  const lids = [[at(1, 0), at(2, 0), at(2, -1)], [at(1, 1), at(2, 1), at(1, 2)]];
  return (
    <Plate
      height={226}
      says="A net of eight triangles in one flat sheet, and beside it the octahedron to which it folds."
      caption="One sheet of eight triangles, and what it folds to."
    >
      {[...strip, ...lids].map((t, n) => <path key={n} className="soft edge" d={path(t, true)} />)}
      <path className="l" d="M272 109H312M303 102L312 109L303 116" />
      <Drawn corners={octahedron} x={394} y={109} r={68} turn={0.45} tilt={0.35} />
    </Plate>
  );
}
