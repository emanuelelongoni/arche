import Link from "next/link";
import { developments } from "../lib/developments";
import { across, between, inquiry, pageOf, type Inquiry, type Member } from "../lib/inquiries";
import { inline } from "../lib/render";
import { reasonOf } from "../lib/reason";
import { Html } from "./Html";

/** What a development is called: its title, or the question of the map, as HTML. */
export const titleOf = (m: Member) => inline((m.dev && developments().get(m.dev)?.title) || m.question);

/** A development as a link, with a word on it if it is not written. */
export function MemberLink({ m, lead, bare }: { m: Member; lead?: boolean; bare?: boolean }) {
  const page = pageOf(m);
  if (!page)
    return (
      <>
        <span className="quiet" dangerouslySetInnerHTML={{ __html: titleOf(m) }} />
        <span className="tag">planned, not written</span>
      </>
    );
  return (
    <>
      <Link href={`/read/${page}`} className={lead ? "next" : undefined} prefetch={false} dangerouslySetInnerHTML={{ __html: titleOf(m) }} />
      {m.gathered && <span className="tag">gathered{!bare && `, ${m.gathered.shows.length} atoms`}</span>}
    </>
  );
}

/** The developments of an inquiry named in the text of its map, by their handles, as links; the map's own numbers left out. */
export function mapText(q: Inquiry, text: string): string {
  return text.replace(/ \([A-Z]\d\d\)/g, "").replace(/\*\*([a-z0-9-]+)\*\*/g, (whole, h: string) => {
    const m = q.members.find((x) => x.handle === h);
    const page = m && pageOf(m);
    return page ? `[${h.replaceAll("-", " ")}](/read/${page})` : m || inquiry(h) ? `*${h.replaceAll("-", " ")}*` : whole;
  });
}

/** What an inquiry takes from others, gives to others and is compared with, each with the reason that is recorded. */
export function Joined({ q, level = 2 }: { q: Inquiry; level?: 2 | 4 }) {
  const name = (n: string, handle: string) => {
    const m = inquiry(n)?.members.find((x) => x.handle === handle);
    return m ? titleOf(m) : handle;
  };
  const rows = [
    ...between()
      .filter((b) => b.to === q.name || b.from === q.name)
      .map((b) => ({ ...b, kind: "need" as const, html: `<i>${name(b.to, b.for)}</i> needs <i>${name(b.from, b.needs)}</i>${b.reason ? `<br>${inline(b.reason)}` : ""}` })),
    ...across()
      .filter((l) => l.to === q.name || l.from === q.name)
      .map((l) => ({ from: l.from, to: l.to, kind: l.kind, html: inline(reasonOf(l)) })),
  ].map((r) => ({ ...r, other: inquiry(r.from === q.name ? r.to : r.from)!, takes: r.to === q.name }));
  if (!rows.length) return null;
  const H = level === 2 ? "h2" : "h4";
  const part = (title: string, some: typeof rows) =>
    some.length > 0 && (
      <section className={level === 2 ? "links" : undefined}>
        <H>{title}</H>
        <ul className="rows">
          {some.map((r, i) => (
            <li key={i}>
              <Link href={`/inquiry/${r.other.name}`} prefetch={false}>
                {r.other.title}
              </Link>
              {r.other.tree !== q.tree && <span className="tag">{r.other.tree.replaceAll("-", " ")}</span>}
              <Html className="why" html={r.html} />
            </li>
          ))}
        </ul>
      </section>
    );
  return (
    <>
      {part("What it takes from other inquiries", rows.filter((r) => r.kind === "need" && r.takes))}
      {part("What other inquiries take from it", rows.filter((r) => r.kind === "need" && !r.takes))}
      {part("What it is compared with", rows.filter((r) => r.kind === "comparison"))}
    </>
  );
}
