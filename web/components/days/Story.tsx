import Link from "next/link";
import type { ReactNode } from "react";
import type { PostId } from "../../lib/days/days";
import { sheet } from "../../lib/sheets";

/** The special reading of a day, under its picture and in its colours: for everybody, with nothing to know beforehand. `trust` names what it tells without a proof. */
export function Story({ of, title, lead, sources, trust, children }: { of: PostId; title: string; lead: string; sources: ReactNode; trust?: string; children: ReactNode }) {
  return (
    <article id="story" className={`story ${sheet("story", of)}`} data-style={of} aria-labelledby="story-title">
      <header>
        <h2 id="story-title">{title}</h2>
        <p>{lead}</p>
      </header>
      <div className="story__text">{children}</div>
      <footer>
        <h3>Where this comes from</h3>
        {sources}
        {trust && <p>{trust}</p>}
      </footer>
    </article>
  );
}

/** A way out of a story, into the library: to a reading, or to a single entry. */
export const To = ({ id, children }: { id: string; children: ReactNode }) => (
  <Link href={`/${id.startsWith("dev.") ? "read" : "atom"}/${id}`} prefetch={false}>
    {children}
  </Link>
);
export const Source = ({ href, children }: { href: string; children: ReactNode }) => (
  <a href={href} target="_blank" rel="noopener">
    {children}
  </a>
);
