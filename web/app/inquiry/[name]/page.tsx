import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Html } from "../../../components/Html";
import { Header } from "../../../components/Mark";
import { BuiltFrom, Joined, MemberLink } from "../../../components/Members";
import { inOrder, inquiry, inquiries, plan, type Member } from "../../../lib/inquiries";
import { inline, md, plainText } from "../../../lib/render";

type Props = { params: Promise<{ name: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => inquiries().map((q) => ({ name: q.name }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const q = inquiry((await params).name);
  return { title: q ? plainText(q.title) : "Not found" };
}

function Rows({ members, built }: { members: Member[]; built: boolean }) {
  return (
    <ul className="rows">
      {members.map((m) => (
        <li key={m.handle}>
          <MemberLink m={m} />
          {built && <BuiltFrom m={m} />}
        </li>
      ))}
    </ul>
  );
}

export default async function InquiryPage({ params }: Props) {
  const q = inquiry((await params).name);
  if (!q) notFound();
  const tree = plan().trees.find((t) => t.id === q.tree)!;
  const order = q.designed ? inOrder(q) : q.members;
  const spine = order.filter((m) => m.role === "spine");
  const side = order.filter((m) => m.role !== "spine");
  return (
    <>
      <Header home={q.designed ? `/?in=${q.name}` : "/"}>
        <nav className="crumbs" aria-label="Where you are">
          {q.designed && (
            <>
              <Link href={`/?in=${q.name}`} className="crumbs__last">
                Back to the tree
              </Link>
              <i aria-hidden="true" className="crumbs__last" />
            </>
          )}
          <Link href={`/plan/${q.tree}#${q.name}`}>{tree.title}</Link>
        </nav>
      </Header>
      <main className="page">
        <header className="page__head" style={{ marginBottom: 36 }}>
          <span className="atom__kind">Inquiry</span>
          <h1 className="t-h1" dangerouslySetInnerHTML={{ __html: inline(q.title) }} />
          <p className="draft">{q.designed ? "The plan and its texts are drafts, not yet accepted by the owner of the library." : "This is an outline and a draft: the questions and the statements under them, before anyone has thought the inquiry through."}</p>
        </header>
        {q.designed && <Html className="prose" html={md(q.question)} />}
        {q.answer && (
          <section className="links">
            <h2>The answer it teaches</h2>
            <Html className="prose" html={md(q.answer)} />
          </section>
        )}
        {spine.length > 0 && (
          <section className="links">
            <h2>{q.designed ? "The spine" : "Its readings"}</h2>
            <Rows members={spine} built={!q.designed} />
          </section>
        )}
        {side.length > 0 && (
          <section className="links">
            <h2>Off the spine</h2>
            <Rows members={side} built={!q.designed} />
          </section>
        )}
        {q.missing.length > 0 && (
          <section className="links">
            <h2>What the library still lacks for it</h2>
            <ul className="rows">
              {q.missing.map((x) => (
                <li key={x.what} dangerouslySetInnerHTML={{ __html: inline(x.what) }} />
              ))}
            </ul>
          </section>
        )}
        <Joined q={q} />
      </main>
    </>
  );
}
