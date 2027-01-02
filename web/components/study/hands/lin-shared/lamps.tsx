import type { Net } from "../lin-spaces/network";
import type { Q } from "./exact";
import "./lamps.css";

const [W, H] = [480, 380];
/** The lamps stand on a circle; the first one is at the top, or two are if there are four. */
const spot = (i: number, n: number) => {
  const a = -Math.PI / 2 + ((i + (n === 4 ? -0.5 : 0)) * 2 * Math.PI) / n;
  // Rounded, so that the page and the server write the same numbers.
  return [W / 2 + Math.cos(a) * 140, (n === 3 ? 215 : 190) + Math.sin(a) * 140].map((v) => Math.round(v * 10) / 10);
};
const press = (f: () => void) => ({
  role: "button",
  tabIndex: 0,
  onClick: f,
  onKeyDown: (e: React.KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    f();
  },
});

/** A network of lamps on a circle, or at places that are given. `marks` are written beside the lamps, and `rings` are drawn round them. */
export function Lamps({ net, lit, edge, lamp, marks, rings, at = spot, called = "Lamp" }: { net: Net; lit: Q[]; edge?: (a: number, b: number) => void; lamp?: (i: number) => void; marks?: Q[]; rings?: boolean[]; at?: (i: number, n: number) => number[]; called?: string }) {
  const all = Array.from({ length: net.n }, (_, i) => i);
  const pairs = edge ? all.flatMap((a) => all.slice(a + 1).map((b) => [a, b] as [number, number])) : net.edges;
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="art art--square lamps" role="group" aria-label="The lamps and their connections">
      {pairs.map(([a, b]) => {
        const [p, r] = [at(a, net.n), at(b, net.n)];
        const on = net.edges.some(([x, y]) => x === a && y === b);
        const d = `M${p}L${r}`;
        return (
          <g key={`${a}${b}`} className={edge && "tie"} {...(edge && { ...press(() => edge(a, b)), "aria-pressed": on, "aria-label": `Connection between lamp ${a + 1} and lamp ${b + 1}` })}>
            <path d={d} className={on ? "cord" : "cord cord--no"} />
            {edge && <path d={d} className="cord__hit" />}
          </g>
        );
      })}
      {all.map((i) => {
        const [x, y] = at(i, net.n);
        const v = lit[i][0] / lit[i][1];
        const off = 48;
        const m = marks?.[i];
        return (
          <g key={i} className={lamp && "tie"} {...(lamp && { ...press(() => lamp(i)), "aria-pressed": v !== 0, "aria-label": `${called} ${i + 1}` })}>
            {rings?.[i] && <circle cx={x} cy={y} r={35} className="lamp__ring" />}
            <circle cx={x} cy={y} r={26} className="lamp" />
            <circle cx={x} cy={y} r={26} className={v < 0 ? "lamp__below" : "lamp__glow"} style={{ opacity: Math.min(1, Math.abs(v)) }} />
            <text x={x} y={y + 6} className="lamp__no">
              {i + 1}
            </text>
            {m && m[0] !== 0 && (
              <text x={x + ((x - W / 2) / 140) * off} y={y + ((y - (net.n === 3 ? 215 : 190)) / 140) * off + 7} className="cap">
                {m[0] < 0 ? "−1" : "+1"}
              </text>
            )}
          </g>
        );
      })}
    </svg>
  );
}
