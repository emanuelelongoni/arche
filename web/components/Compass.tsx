import Link from "next/link";
import type { Compass as Ties, Tie } from "../lib/theorem";

function Side({ at, name, ties }: { at: string; name: string; ties: Tie[] }) {
  if (!ties.length) return null;
  const row = (t: Tie) => (
    <li key={t.id}>
      <Link href={`/atom/${t.id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: t.title }} />
      {t.reason && <small dangerouslySetInnerHTML={{ __html: t.reason }} />}
    </li>
  );
  const first = ties.length > 4 ? 3 : 4;
  return (
    <div className={`compass__side compass__side--${at}`}>
      <h3>{name}</h3>
      <ul>{ties.slice(0, first).map(row)}</ul>
      {ties.length > first && (
        <details>
          <summary>The others</summary>
          <ul>{ties.slice(first).map(row)}</ul>
        </details>
      )}
    </div>
  );
}

/** A statement among its neighbours: what says more stands above it, what says less below. */
export function Compass({ title, ties, heading = "Its neighbours" }: { title: string; ties: Ties; heading?: string }) {
  const { stronger, weaker, same, apart, light } = ties;
  if (!stronger.length && !weaker.length && !same.length && !apart.length && !light.length) return null;
  const has = [stronger.length && "n", weaker.length && "s", same.length && "w", apart.length && "e"].filter(Boolean).join(" ");
  return (
    <section className="folio__part" id="neighbours">
      <h2>{heading}</h2>
      {has && (
        <div className="compass" data-has={has}>
          <Side at="n" name="Stronger" ties={stronger} />
          <Side at="w" name="The same idea" ties={same} />
          <p className="compass__here">
            {/* The four twigs, drawn as taper strokes; those without a neighbour are not shown. */}
            <svg viewBox="-100 -100 200 200" aria-hidden="true" preserveAspectRatio="none">
              <path className="n" d="M-2.6 -30C-1.5 -60 3 -80 1 -100C0 -80 -1 -60 2.6 -30Z" />
              <path className="s" d="M-2.6 30C-1.5 60 -4 80 -1 100C1 80 2 60 2.6 30Z" />
            </svg>
            <span dangerouslySetInnerHTML={{ __html: title }} />
          </p>
          <Side at="e" name="Not to be confused with it" ties={apart} />
          <Side at="s" name="Weaker, or a special case" ties={weaker} />
        </div>
      )}
      <Side at="light" name="Seen in another light" ties={light} />
    </section>
  );
}
