"use client";

import { useEffect, useRef, useState } from "react";
import type { Place } from "../../lib/search/kinds";
import { useFound } from "./find";

/** Finds a reading, a theorem or any other place, to link to it. */
export function Finder({ onPick, onClose }: { onPick: (p: Place) => void; onClose: () => void }) {
  const [q, setQ] = useState("");
  const { found } = useFound(q);
  const box = useRef<HTMLInputElement>(null);
  useEffect(() => box.current?.focus({ preventScroll: true }), []);
  const places = found?.places ?? [];
  const pick = ({ href, title, kind }: Place) => onPick({ href, title, kind });
  return (
    <div className="finder" data-study="" onKeyDown={(e) => e.key === "Escape" && (e.stopPropagation(), onClose())}>
      <input ref={box} type="search" value={q} placeholder="A reading, a theorem, a formula" aria-label="Find a place to link to" onChange={(e) => setQ(e.target.value)} onKeyDown={(e) => e.key === "Enter" && found?.q === q && places[0] && pick(places[0])} />
      <ul>
        {places.map((p) => (
          <li key={p.href}>
            <button type="button" onClick={() => pick(p)}>
              <span>{p.lead && <><i>{p.lead}</i> </>}<span dangerouslySetInnerHTML={{ __html: p.name }} /></span>
              <small>{p.kind}</small>
            </button>
          </li>
        ))}
        {q.trim() && found?.q === q && !places.length && <li className="finder__none">Nothing answers to this.</li>}
      </ul>
    </div>
  );
}
