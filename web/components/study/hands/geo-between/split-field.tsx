import { dec } from "../numbers";
import { alike, colour, shares, type Mixed } from "./lights";
import "./between.css";

const COLOURS = ["red", "green", "blue"];
const share = (v: number) => dec(v, Number.isInteger(Math.round(v * 1e6) / 1e6) ? 0 : 1);

/** The two halves as the eye sees them, and below them the three shares of each: a dot for the left half, a ring for the right one. */
export function SplitField({ left, right }: { left: Mixed; right: Mixed }) {
  const [l, r] = [shares(left), shares(right)];
  const x = (v: number) => Number((88 + 31 * v).toFixed(2));
  const say = (s: typeof l) => (s ? COLOURS.map((c, i) => `${c} ${share(s[i])}`).join(", ") : "dark");
  return (
    <svg viewBox="0 0 420 388" className="art" role="img" aria-label={`The left half: ${say(l)}. The right half: ${say(r)}.`}>
      <path className="geo-half" data-dark={l ? undefined : ""} style={l ? { fill: colour(l) } : undefined} d="M210 14A100 100 0 0 0 210 214Z" />
      <path className="geo-half" data-dark={r ? undefined : ""} style={r ? { fill: colour(r) } : undefined} d="M210 14A100 100 0 0 1 210 214Z" />
      <text x={70} y={120}>left</text>
      <text x={350} y={120}>right</text>
      {COLOURS.map((c, i) => {
        const y = 256 + 38 * i;
        return (
          <g key={c}>
            <text x={2} y={y + 6} data-start="">{c}</text>
            <path className="axis" d={`M${x(0)} ${y}H${x(10)}`} />
            {[0, 5, 10].map((v) => <path key={v} className="axis" d={`M${x(v)} ${y - 4}V${y + 4}`} />)}
            {l && r && <path className="gap" d={`M${x(l[i])} ${y}H${x(r[i])}`} />}
            {r && <circle className="geo-zero" cx={x(r[i])} cy={y} r={9} />}
            {l && <circle className="dot-a" cx={x(l[i])} cy={y} r={5} />}
          </g>
        );
      })}
      {[0, 5, 10].map((v) => <text key={v} x={x(v)} y={371}>{v}</text>)}
    </svg>
  );
}

/** Where the halves differ most, in a sentence, or that they are alike. */
export function differ(left: Mixed, right: Mixed): string {
  const [l, r] = [shares(left), shares(right)];
  if (!r) return "The right half is dark.";
  if (!l) return "The left half is dark.";
  if (alike(left, right)) return "The two halves are alike.";
  const gap = l.map((x, i) => Math.abs(x - r[i]));
  const i = gap.indexOf(Math.max(...gap));
  return `They differ most in ${COLOURS[i]}: ${share(l[i])} ${l[i] === 1 ? "tenth" : "tenths"} on the left, ${share(r[i])} on the right.`;
}
