import { both, line, TRICK, without, type Cord } from "../../../lib/days/nails";
import { Plate, path, W } from "./Plate";

function Hanging({ x, cord, nails = [0, 1], down = 0 }: { x: number; cord: Cord; nails?: number[]; down?: number }) {
  const xs = [x + 62, x + 158];
  const d = line(cord, xs, 58, [[x + 74, 176], [x + 146, 176]], 0.62);
  return (
    <g>
      <path className="a wide" d={cord.length ? d : `M${x + 74} ${176 + down}q36 -34 72 0`} />
      {nails.map((n) => <circle key={n} className="fi" cx={xs[n]} cy={58} r={6} />)}
      <rect className="fi" x={x + 54} y={176 + down} width={112} height={62} />
      <rect className="g" x={x + 62} y={184 + down} width={96} height={46} />
    </g>
  );
}
export function TwoWays() {
  return (
    <Plate
      height={262}
      says="Left, the cord goes over both nails and down again. Right, it goes over the left nail, over the right nail, back round the left one and back round the right one."
      caption="Left, as people hang a picture. Right, over the left nail, over the right one, back over the left, back over the right."
    >
      <Hanging x={0} cord={[[0, 1], [1, 1]]} />
      <Hanging x={250} cord={TRICK} />
    </Plate>
  );
}

/** A cord as a row of signs. Those that go out are pale. */
const SIGN = ["a", "b", "c", "d"];
function Signs({ cord, x, y, step = 46, pale }: { cord: Cord; x: number; y: number; step?: number; pale?: number }) {
  return (
    <g>
      {cord.map(([nail, way], i) => (
        <text key={i} className={`big ${nail === pale ? "tq faint" : nail === 0 ? "ta" : ""}`} x={x + i * step} y={y} textAnchor="middle">
          {SIGN[nail]}
          {way < 0 && <tspan dy={-9} style={{ fontSize: "0.68em" }}>−1</tspan>}
        </text>
      ))}
    </g>
  );
}
export function OneNailLess() {
  return (
    <Plate
      height={236}
      says="Above, the cord a, b, a back, b back. In the middle the left nail is pulled: b, b back remain, and they undo each other. Below the right nail is pulled: a, a back remain, and they undo each other too."
      caption="Pull a nail, and its signs go out of the row. What is left stands side by side and undoes itself."
    >
      {[
        [undefined, "both nails", "it hangs"],
        [0, "without a", "nothing holds"],
        [1, "without b", "nothing holds"],
      ].map(([pale, left, right], i) => {
        const y = 40 + i * 78;
        return (
          <g key={i}>
            <text className="tq" x={8} y={y}>{left}</text>
            <Signs cord={TRICK} x={156} y={y} pale={pale as number | undefined} />
            {i > 0 && <path className="a" d={i === 1 ? `M202 ${y + 12}q46 26 92 0` : `M156 ${y + 12}q46 26 92 0`} />}
            <text className={i ? "ta" : ""} x={W - 6} y={y} textAnchor="end">{right}</text>
          </g>
        );
      })}
    </Plate>
  );
}

export function ThreeNails() {
  const two = TRICK;
  const three = both(two, [[2, 1]]);
  return (
    <Plate
      height={252}
      says="A cord for three nails has ten turns: the four of the trick, then c, then the four of the trick backwards, then c back. Without c the two groups of four undo each other. Without a or b each group undoes itself, and then c and c back do."
      caption={`Ten turns for three nails. Without c the two brackets meet and undo each other. Without a or b each bracket is nothing, and then c meets its own way back.`}
    >
      <Signs cord={three} x={26} y={56} step={47} />
      {[[0, 3], [5, 8]].map(([from, to], i) => (
        <g key={i}>
          <path className="q firm" d={`M${10 + from * 47} 74v10H${46 + to * 47}v-10`} />
          <text className="tq" x={28 + ((from + to) / 2) * 47} y={108} textAnchor="middle">{i ? "the trick, backwards" : "the trick"}</text>
        </g>
      ))}
      <Signs cord={without(three, 2)} x={62} y={164} step={42} />
      <path className="a" d="M188 178q21 20 42 0M146 184q63 40 126 0M104 190q105 58 210 0M62 196q147 74 294 0" />
      <text className="tq" x={W - 6} y={164} textAnchor="end">without c</text>
    </Plate>
  );
}

export function HowLong() {
  // By adding one nail at a time, and by halves.
  const one = [1, 2, 3, 4, 5, 6, 7, 8].map((n) => 3 * 2 ** (n - 1) - 2);
  const halves = [[1, 1], [2, 4], [4, 16], [8, 64]];
  const x = (n: number) => 52 + n * 50;
  const y = (v: number) => 262 - v * 0.62;
  return (
    <Plate
      height={300}
      says={`How many turns these cords have. Adding one nail at a time: ${one.join(", ")} turns for 1 to 8 nails. Putting halves together: 1, 4, 16, 64 turns for 1, 2, 4 and 8 nails.`}
      caption="Turns of the cord for 1 to 8 nails. Dark: one nail after another. Blue: two equal halves put together, for 1, 2, 4 and 8 nails."
    >
      <path className="l" d={path([[x(0.4), y(0)], [x(8.5), y(0)]])} />
      <path className="l" d={path(one.map((v, i) => [x(i + 1), y(v)]))} />
      <path className="a" d={path(halves.map(([n, v]) => [x(n), y(v)]))} />
      {one.map((v, i) => (
        <g key={i}>
          <circle className="fi" cx={x(i + 1)} cy={y(v)} r={5} />
          <text className="tq" x={x(i + 1)} y={288} textAnchor="middle">{i + 1}</text>
          {i > 3 && <text x={x(i + 1) - 11} y={y(v) + 2} textAnchor="end">{v}</text>}
        </g>
      ))}
      {halves.slice(1).map(([n, v]) => (
        <g key={n}>
          <circle className="fa" cx={x(n)} cy={y(v)} r={6} />
          {n === 8 && <text className="ta" x={x(n) + 4} y={y(v) - 14} textAnchor="middle">{v}</text>}
        </g>
      ))}
    </Plate>
  );
}

export function Rings() {
  const R = 74;
  const mids: [number, number][] = [-90, 30, 150].map((d) => [240 + 50 * Math.cos((d * Math.PI) / 180), 134 + 50 * Math.sin((d * Math.PI) / 180)]);
  const names = ["a", "l wide", "q firm"];
  // Each ring lies over the next one at both of their crossings: the first over the second, the second over the third, the third over the first.
  const over = mids.flatMap(([x, y], i) => {
    const [u, v] = mids[(i + 1) % 3];
    const far = Math.hypot(u - x, v - y);
    const high = Math.sqrt(R * R - (far / 2) ** 2);
    return [1, -1].map((s) => {
      const p = [(x + u) / 2 - (s * high * (v - y)) / far, (y + v) / 2 + (s * high * (u - x)) / far];
      return { ring: i, turn: Math.atan2(p[1] - y, p[0] - x) };
    });
  });
  const arc = (i: number, turn: number, half: number) => {
    const [x, y] = mids[i];
    const p = (t: number) => `${(x + R * Math.cos(t)).toFixed(1)} ${(y + R * Math.sin(t)).toFixed(1)}`;
    return `M${p(turn - half)}A${R} ${R} 0 0 1 ${p(turn + half)}`;
  };
  return (
    <Plate
      height={262}
      says="Three rings. The first lies on the second at both places where they cross, the second on the third, and the third on the first."
      caption="Look at any two of the three: one simply lies on the other. And yet nobody can take the three apart."
    >
      {mids.map(([x, y], i) => <circle key={i} className={names[i]} style={{ strokeWidth: 9 }} cx={x} cy={y} r={R} />)}
      {over.map(({ ring, turn }, k) => (
        <g key={k}>
          <path d={arc(ring, turn, 0.2)} style={{ fill: "none", stroke: "var(--ground)", strokeWidth: 19 }} />
          <path className={names[ring]} d={arc(ring, turn, 0.24)} style={{ strokeWidth: 9, strokeLinecap: "butt" }} />
        </g>
      ))}
    </Plate>
  );
}

/** The cord of the trick with its ends tied, and a ring for each nail. Each stretch of the cord lies in front of the earlier ones, the rings go in front of it and return behind it. */
export function RingsAreNails() {
  const xs = [178, 302];
  const y = 78;
  const cord = `${line(TRICK, xs, y, [[204, 250], [276, 250]], 0.8)}C276 282 204 282 204 250`;
  // The stretches one by one, each from the point where the last one ended.
  const parts = cord.slice(1).split(/(?=[AC])/);
  const stretches = parts.slice(1).map((part, i) => `M${parts[i].replace(/^[AC]/, "").split(" ").slice(-2).join(" ")}${part}`);
  const half = (x: number, i: number, front: boolean) => `M${x} ${y}A62 44 0 0 ${(i === 0) === front ? 1 : 0} ${x + (i ? 124 : -124)} ${y}`;
  const over = (d: string, className: string) => (
    <g key={d}>
      <path d={d} style={{ fill: "none", stroke: "var(--ground)", strokeWidth: 9 }} />
      <path className={className} d={d} />
    </g>
  );
  return (
    <Plate
      height={286}
      says="Each of the two nails has become a part of a ring, which runs outwards in front of the cord and returns behind it. The ends of the cord have been tied together. Where the cord crosses itself, the later stretch lies in front of the earlier one. Together they are three rings."
      caption="Each nail goes on in front of the cord, turns, and comes back behind it (dashed). The ends of the cord are tied, and each new stretch of it lies in front of the earlier ones. These are the three rings again, drawn in another way."
    >
      {xs.map((x, i) => <path key={x} className="l wide dash" d={half(x, i, false)} />)}
      {stretches.map((d) => over(d, "a wide"))}
      {xs.map((x, i) => over(half(x, i, true), "l wide"))}
      {xs.map((x) => <circle key={x} className="fi" cx={x} cy={y} r={6} />)}
    </Plate>
  );
}
