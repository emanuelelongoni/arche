import "./remainders.css";

const at = (h: number, m: number, r: number) => {
  const a = (h / m) * 2 * Math.PI;
  return [220 + r * Math.sin(a), 212 - r * Math.cos(a)].map((v) => Math.round(v * 10) / 10);
};

/** A clock with m hours. Dark points for the hours in `on`, rings for those in `ring`, a hand to `hand`. */
export function Clock({ m, on, ring, hand, label }: { m: number; on: (h: number) => boolean; ring?: (h: number) => boolean; hand?: number; label: string }) {
  const every = m <= 25 ? 1 : m <= 50 ? 5 : 10;
  return (
    <svg viewBox="0 0 440 424" className="art art--square rm-clock" role="img" aria-label={label}>
      <circle cx={220} cy={212} r={160} className="rm-face" />
      {hand !== undefined && <path className="hop hop-a" d={`M220 212L${at(hand, m, 146).join(" ")}`} />}
      {Array.from({ length: m }, (_, h) => {
        const [x, y] = at(h, m, 160);
        const [tx, ty] = at(h, m, 192);
        const [dark, round] = [on(h), !!ring?.(h)];
        return (
          <g key={h}>
            {dark && round && <circle cx={x} cy={y} r={17} className="rm-both" />}
            <circle cx={x} cy={y} r={dark ? 7 : 3.5} className={dark ? "rm-on" : undefined} />
            {round && <circle cx={x} cy={y} r={12} className="rm-ring" />}
            {h % every === 0 && (
              <text x={tx} y={ty + 6}>
                {h}
              </text>
            )}
          </g>
        );
      })}
    </svg>
  );
}
export const Pow = ({ x, n }: { x: string; n: number }) => (
  <>
    <i>{x}</i>
    {n > 1 && <sup>{n}</sup>}
  </>
);
export const list = (v: readonly (number | string)[]) => (v.length < 2 ? `${v[0] ?? ""}` : `${v.slice(0, -1).join(", ")} and ${v[v.length - 1]}`);
