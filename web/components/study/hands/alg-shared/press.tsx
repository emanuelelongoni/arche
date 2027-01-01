import type { ReactNode } from "react";

/** A point of a drawing that can be pressed. */
export function Press({ x, y, label, pressed, on, children }: { x: number; y: number; label: string; pressed?: boolean; on: () => void; children: ReactNode }) {
  return (
    <g
      className="pressable"
      transform={`translate(${x} ${y})`}
      role="button"
      tabIndex={0}
      aria-label={label}
      aria-pressed={pressed}
      onClick={on}
      onKeyDown={(e) => {
        if (e.key !== "Enter" && e.key !== " ") return;
        e.preventDefault();
        on();
      }}
    >
      <circle r={22} className="hit" />
      {children}
    </g>
  );
}

/** Several of a few, side by side: each can be switched on and off. */
export function Several({ names, on, flip, label }: { names: ReactNode[]; on: boolean[]; flip: (i: number) => void; label: string }) {
  return (
    <div className="choose" role="group" aria-label={label}>
      {names.map((n, i) => (
        <button key={i} type="button" aria-pressed={on[i]} onClick={() => flip(i)}>
          {n}
        </button>
      ))}
    </div>
  );
}

/** a, b and c */
export const listed = (o: (string | number)[]) => (o.length < 2 ? `${o[0] ?? ""}` : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);
