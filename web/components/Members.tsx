import Link from "next/link";
import { developments } from "../lib/developments";
import { links, pageOf, type Inquiry, type Link as Tie, type Member } from "../lib/inquiries";
import { inline, labelHtml } from "../lib/render";
import { hasAtom } from "../lib/repo";
import { Html } from "./Html";

/** What a development is called: its title, or the question of the plan, as HTML. */
export const titleOf = (m: Member) => inline((m.dev && developments().get(m.dev)?.title) || m.question);

/** A development as a link, with a word on it if it is not written. */
export function MemberLink({ m, lead }: { m: Member; lead?: boolean }) {
  const page = pageOf(m);
  if (!page)
    return (
      <>
        <span className="quiet" dangerouslySetInnerHTML={{ __html: titleOf(m) }} />
        <span className="tag">to come</span>
      </>
    );
  return (
    <>
      <Link href={`/read/${page}`} className={lead ? "next" : undefined} prefetch={false} dangerouslySetInnerHTML={{ __html: titleOf(m) }} />
      {m.gathered && <span className="tag">to come</span>}
    </>
  );
}

/** The statements the plan gives a reading, folded, and what is still to be written for it. */
export function BuiltFrom({ m }: { m: Member }) {
  const atoms = m.atoms.filter(hasAtom);
  if (!atoms.length && !m.missing.length) return null;
  return (
    <details>
      <summary>What it is built from</summary>
      <ul>
        {atoms.map((a) => (
          <li key={a}>
            <Link href={`/atom/${a}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(a) }} />
          </li>
        ))}
        {m.missing.map((x) => (
          <li key={x.what}>
            <span className="quiet" dangerouslySetInnerHTML={{ __html: inline(x.what) }} />
            <span className="tag">to come</span>
          </li>
        ))}
      </ul>
    </details>
  );
}

/** Where a link leads: the reading if it has a page, or else its inquiry. */
export function TieRow({ to, m, why }: { to: Inquiry; m: Member; why: string }) {
  const page = pageOf(m);
  return (
    <li>
      <Link href={page ? `/read/${page}` : `/inquiry/${to.name}`} prefetch={false} dangerouslySetInnerHTML={{ __html: titleOf(m) }} />
      {m.dev === null && <span className="tag">to come</span>}
      {inline(why) !== titleOf(m) && <Html className="why" html={inline(why)} />}
    </li>
  );
}

/** What an inquiry takes from others, is helped by, gives to others and leads to, each with its reason. */
export function Joined({ q }: { q: Inquiry }) {
  const all = links();
  const part = (title: string, some: Tie[], end: "start" | "end") =>
    some.length > 0 && (
      <section className="links">
        <h2>{title}</h2>
        <ul className="rows">
          {some.map((l, i) => (
            <TieRow key={i} to={end === "start" ? l.from : l.to} m={l[end]} why={l.reason} />
          ))}
        </ul>
      </section>
    );
  /** One row for each reading at the other end. */
  const once = (some: Tie[], end: "start" | "end") => some.filter((l, i) => some.findIndex((x) => x[end] === l[end]) === i);
  // Where the text itself stands on the page, what it takes for granted is data for recommendations and not for the reader.
  const before = !q.chapters.length;
  return (
    <>
      {before && part("What it takes from other inquiries", once(all.filter((l) => l.kind === "need" && l.to === q), "start"), "start")}
      {before && part("What helps, and can wait", once(all.filter((l) => l.kind === "help" && l.to === q), "start"), "start")}
      {part("What other inquiries take from it", once(all.filter((l) => l.kind === "need" && l.from === q), "end"), "end")}
      {part("Where it leads", once(all.filter((l) => l.kind === "lead" && l.from === q), "end"), "end")}
    </>
  );
}
