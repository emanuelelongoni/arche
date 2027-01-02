import Link from "next/link";
import { acrossSubjects, occurrences, type Move, type Occurrence } from "../lib/techniques";

const How = ({ html }: { html: string }) => (html ? <small dangerouslySetInnerHTML={{ __html: html }} /> : null);

function Rows({ list, subjects }: { list: Occurrence[]; subjects?: boolean }) {
  return (
    <ul className="rows">
      {list.map((o) => (
        <li key={o.proof}>
          <Link href={`/atom/${o.about}`} prefetch={false} dangerouslySetInnerHTML={{ __html: o.title }} />
          {subjects && <span className="tag">{o.subject.title}</span>}
          <How html={o.how} />
        </li>
      ))}
    </ul>
  );
}

const FIRST = 8;
/** The proofs in which a technique is at work: some from as many subjects as there are, and all others by subject. */
export function AtWork({ id }: { id: string }) {
  const all = occurrences(id);
  if (!all.length) return null;
  const list = acrossSubjects(all);
  const first = list.length > FIRST + 2 ? list.slice(0, FIRST) : list;
  const shown = new Set(first);
  const rest = Map.groupBy(all.filter((o) => !shown.has(o)), (o) => o.subject.title);
  return (
    <section className="folio__part" id="at-work">
      <h2>{all.length > 1 ? `At work in ${all.length} theorems` : "At work"}</h2>
      <Rows list={first} subjects />
      {rest.size > 0 && (
        <details className="more">
          <summary>The others, by subject</summary>
          {[...rest].sort(([a], [b]) => a.localeCompare(b)).map(([subject, l]) => (
            <section key={subject}>
              <h3>{subject}</h3>
              <Rows list={l} />
            </section>
          ))}
        </details>
      )}
    </section>
  );
}

const MOVES = 4;
/** At the foot of a reading: the techniques in the library's proofs of its theorems, which need not be the proofs that the page tells, and one place far away for each. */
export function Moves({ moves }: { moves: Move[] }) {
  if (!moves.length) return null;
  const rows = (l: Move[]) => (
    <ul className="rows">
      {l.map((m) => (
        <li key={m.id}>
          <Link href={`/atom/${m.id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: m.title }} />
          {m.here.slice(0, 2).map((h) => (
            <small key={h.about}>
              <em dangerouslySetInnerHTML={{ __html: h.title }} />{" "}
              <span dangerouslySetInnerHTML={{ __html: h.how }} />
            </small>
          ))}
          {m.there.map((o) => (
            <small key={o.proof}>
              Far from here, in {o.subject.title.toLowerCase()}: <Link href={`/atom/${o.about}`} prefetch={false} dangerouslySetInnerHTML={{ __html: o.title }} />
            </small>
          ))}
        </li>
      ))}
    </ul>
  );
  return (
    <section className="links moves" aria-labelledby="moves">
      <h2 id="moves">Techniques that prove these theorems</h2>
      {rows(moves.slice(0, MOVES))}
      {moves.length > MOVES && (
        <details className="more">
          <summary>The others</summary>
          {rows(moves.slice(MOVES))}
        </details>
      )}
    </section>
  );
}
