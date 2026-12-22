import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Html } from "../../../components/Html";
import { Header } from "../../../components/Mark";
import { developments } from "../../../lib/developments";
import { inOrder, inquiries, type Member } from "../../../lib/inquiries";
import { inline, md } from "../../../lib/render";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => inquiries().map((q) => ({ name: q.name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const { name } = await params;
  return { title: inquiries().find((q) => q.name === name)?.title ?? "Not found" };
}

function Rows({ members }: { members: Member[] }) {
  return (
    <ul className="rows">
      {members.map((m) => {
        const d = m.dev ? developments().get(m.dev) : undefined;
        return (
          <li key={m.handle}>
            {d ? <Link href={`/read/${d.id}`}>{d.title}</Link> : <span className="quiet" dangerouslySetInnerHTML={{ __html: inline(m.question) }} />}
            {!d && <span className="tag">planned, not written</span>}
          </li>
        );
      })}
    </ul>
  );
}

export default async function InquiryPage({ params }: Props) {
  const { name } = await params;
  const q = inquiries().find((x) => x.name === name);
  if (!q) notFound();
  const order = inOrder(q);
  const spine = order.filter((m) => m.role === "spine");
  const side = order.filter((m) => m.role !== "spine");
  // The maps speak of developments by bold handles; a reader knows them by their questions.
  const handles = new Map(q.members.map((m) => [m.handle, m]));
  const link = (text: string) =>
    text.replace(/\*\*([a-z0-9-]+)\*\*/g, (whole, h: string) => {
      const m = handles.get(h);
      return m?.dev ? `[${h.replaceAll("-", " ")}](/read/${m.dev})` : m ? `*${h.replaceAll("-", " ")}*` : whole;
    });
  return (
    <>
      <Header home={`/?in=${q.name}`}>
        <nav className="crumbs" aria-label="Where you are">
          <Link href={`/?in=${q.name}`}>Back to the plant</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head" style={{ marginBottom: 36 }}>
          <span className="atom__kind">Inquiry</span>
          <h1 className="t-h1">{q.title}</h1>
          <p className="draft">The plan and its texts are drafts, not yet accepted by the owner of the library.</p>
        </header>
        <Html className="prose" html={md(link(q.fullQuestion))} />
        <section className="links">
          <h2>The answer it teaches</h2>
          <Html className="prose" html={md(link(q.answer))} />
        </section>
        <section className="links">
          <h2>The spine</h2>
          <Rows members={spine} />
        </section>
        <section className="links">
          <h2>Off the spine</h2>
          <Rows members={side} />
        </section>
      </main>
    </>
  );
}
