import { FIELDS, LINES } from "./between";

/** The ten fields between ℚ and the field of the four roots, with some of them marked. */
export function Diagram({ on, arrows = [], tap, says }: { on: number[]; arrows?: [number, number][]; tap?: (k: number) => void; says: string }) {
  const press = (k: number) => (tap ? { role: "button", tabIndex: 0, "aria-pressed": on.includes(k), "aria-label": `The field ${FIELDS[k].name}`, onClick: () => tap(k), onKeyDown: (e: React.KeyboardEvent) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), tap(k)) } : {});
  return (
    <svg viewBox="0 0 360 240" className="art" role={tap ? "group" : "img"} aria-label={says}>
      {LINES.map(([i, k]) => <path key={`${i} ${k}`} d={`M${FIELDS[i].x} ${FIELDS[i].y + 15}L${FIELDS[k].x} ${FIELDS[k].y - 15}`} className="btw__line" />)}
      {arrows.map(([i, k]) => {
        const [a, b] = [FIELDS[i], FIELDS[k]].sort((u, v) => u.x - v.x);
        const m = (a.x + b.x) / 2;
        return <path key={`${i} ${k}`} d={`M${a.x + 6} ${a.y - 18}Q${m} ${a.y - 44} ${b.x - 6} ${b.y - 18}m-9 -2l9 2l-1 -9M${a.x + 6} ${a.y - 18}m9 -2l-9 2l1 -9`} className="btw__arrow" />;
      })}
      {FIELDS.map((f, k) => (
        <g key={k} className={tap ? "btw__tap" : undefined} {...press(k)}>
          <rect x={f.x - 31} y={f.y - 14} width={62} height={28} rx={14} className={on.includes(k) ? "btw__node btw__node--on" : "btw__node"} />
          <text x={f.x} y={f.y + 5} className={on.includes(k) ? "btw__name btw__name--on" : "btw__name"}>{f.name}</text>
        </g>
      ))}
    </svg>
  );
}
