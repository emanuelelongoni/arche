"use client";

import { OBJECTS } from "./objects";

/** The live objects one may put on a page. */
export default function ObjectMenu({ onPick }: { onPick: (name: string, first: unknown) => void }) {
  return (
    <ul className="finder">
      {Object.entries(OBJECTS).map(([name, o]) => (
        <li key={name}>
          <button type="button" onClick={() => onPick(name, o.first)}>
            <span>{o.title}</span>
            <small>{o.about}</small>
          </button>
        </li>
      ))}
    </ul>
  );
}
