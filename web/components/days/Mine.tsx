"use client";

import Link from "next/link";
import { useEffect, useState } from "react";
import { hrefOf } from "../study/Board";
import { useAll } from "../../lib/study/store";
import { trail, type Step } from "../../lib/study/trail";

const useTrail = () => {
  const [steps, set] = useState<Step[] | null>(null);
  useEffect(() => set(trail()), []);
  return steps;
};
const to = (s: Step) => (s.part ? `${s.href}#${s.part.id}` : s.href);

/** One line under the page of the day, for somebody who has begun something. */
export function WhereYouWere() {
  const last = useTrail()?.[0];
  if (!last) return null;
  return (
    <p className="were">
      <span>You were reading</span>{" "}
      <Link href={to(last)} prefetch={false}>
        {last.title}
      </Link>
      {last.part && <small>at “{last.part.title}”</small>}
    </p>
  );
}

/** The front page of somebody who wants to go on with their own work. */
export function Mine() {
  const steps = useTrail();
  const papers = useAll();
  if (!steps || !papers) return <div className="mine" aria-hidden="true" />;
  const [last, ...rest] = steps;
  const written = papers.filter((p) => p.id.startsWith("board:") || (p.id.startsWith("page:") && p.strokes.length + p.things.length > 0)).slice(0, 4);
  return (
    <div className="mine">
      {last ? (
        <>
          <h1>
            <small>Go on where you were</small>
            <Link href={to(last)} prefetch={false}>
              {last.title}
            </Link>
          </h1>
          {last.part && <p>You were at “{last.part.title}”.</p>}
        </>
      ) : (
        <>
          <h1>Nothing is begun yet</h1>
          <p>What you read and write will be here, so that you can go on with it.</p>
        </>
      )}
      <div className="mine__rest">
        {rest.length > 0 && (
          <section>
            <h2>Before that</h2>
            <ul>
              {rest.slice(0, 4).map((s) => (
                <li key={s.href}>
                  <Link href={to(s)} prefetch={false}>
                    {s.title}
                  </Link>
                </li>
              ))}
            </ul>
          </section>
        )}
        {written.length > 0 && (
          <section>
            <h2>What you wrote</h2>
            <ul>
              {written.map((p) => (
                <li key={p.id}>
                  <Link href={hrefOf(p.id)} prefetch={false}>
                    {p.title || "Whiteboard"}
                  </Link>
                </li>
              ))}
            </ul>
          </section>
        )}
        <section>
          <h2>Elsewhere</h2>
          <ul>
            <li>
              <Link href="/next" prefetch={false}>
                What next?
              </Link>
            </li>
            <li>
              <Link href="/desk" prefetch={false}>
                Your desk
              </Link>
            </li>
          </ul>
        </section>
      </div>
    </div>
  );
}
