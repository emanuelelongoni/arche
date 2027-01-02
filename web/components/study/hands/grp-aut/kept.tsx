"use client";

import { A4, C6, D4, D5, Q8, subgroups, symmetries, V4 } from "./autos";
import { Pick } from "./row";

/** All subgroups of a small group, and where a symmetry carries them. */
export default function Kept() {
  return (
    <Pick groups={[D4, V4, Q8, D5, A4, C6]}>
      {(g, f) => {
        const all = subgroups(g);
        const image = (h: number[], by: number[]) => h.map((x) => by[x]).sort((a, b) => a - b).join();
        const name = new Map(all.map((s) => [s.of.join(), s.name]));
        const safe = all.filter((s) => symmetries(g).every((by) => image(s.of, by) === s.of.join()));
        const moved = all.filter((s) => image(s.of, f) !== s.of.join());
        return (
          <>
            {[...new Set(all.map((s) => s.of.length))].map((n) => (
              <div key={n} className="shelf">
                <small>{n}</small>
                {all
                  .filter((s) => s.of.length === n)
                  .map((s) => (
                    <span key={s.name} data-safe={safe.includes(s) || undefined}>
                      {s.name}
                      {moved.includes(s) && <em> → {name.get(image(s.of, f))}</em>}
                    </span>
                  ))}
              </div>
            ))}
            <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
              <p>{moved.length === 0 ? "This symmetry keeps all subgroups." : `This symmetry moves ${moved.length} of the ${all.length} subgroups.`}</p>
              <p>The {safe.length} dark ones are kept by every symmetry.</p>
            </div>
          </>
        );
      }}
    </Pick>
  );
}
