import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import type { CSSProperties } from "react";
import { Html } from "../../../components/Html";
import { ReadingBar } from "../../../components/study/ReadingBar";
import { Header, TextTools } from "../../../components/Mark";
import { KeepAll } from "../../../components/offline/KeepAll";
import { BuiltFrom, Joined, MemberLink } from "../../../components/Members";
import { Answer } from "../../../components/study/Answer";
import { assignments } from "../../../lib/assignments";
import { written, type Written } from "../../../lib/written";
import { inOrder, inquiry, inquiries, plan, type Member } from "../../../lib/inquiries";
import { practiceOf } from "../../../lib/problems";
import { inline, md, plainText } from "../../../lib/render";
import { signsIn } from "../../../lib/study/words";
import "../inquiry.css";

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

/** The chapters of an inquiry that is written, each with its question. */
function Chapters({ q }: { q: Written }) {
  return (
    <section className="inq inq--home" style={{ "--own": q.colour } as CSSProperties}>
      <p className="inq__ask" dangerouslySetInnerHTML={{ __html: q.question }} />
      <ol className="inq__chapters">
        {q.chapters.map((c, i) => (
          <li key={i}>
            <Link href={`/inquiry/${q.name}/${i + 1}`} prefetch={false}>
              <b dangerouslySetInnerHTML={{ __html: c.title }} />
              <span dangerouslySetInnerHTML={{ __html: c.ask }} />
            </Link>
          </li>
        ))}
      </ol>
    </section>
  );
}

export default async function InquiryPage({ params }: Props) {
  const q = inquiry((await params).name);
  if (!q) notFound();
  const tree = plan().trees.find((t) => t.id === q.tree)!;
  const order = q.designed ? inOrder(q) : q.members;
  const text = written(q.name);
  // Beside the chapters stand only the readings that one can open.
  const shown = text ? order.filter((m) => m.dev) : order;
  const spine = shown.filter((m) => m.role === "spine");
  const side = shown.filter((m) => m.role !== "spine");
  const work = assignments(q.name);
  return (
    <>
      <Header immersive={!!text} map={`/map?in=${q.name}`} />
      <main className={work.length ? "page page--reading" : "page"}>
        <header className="page__head" style={{ marginBottom: 36 }}>
          <span className="atom__kind">Inquiry{!text && <> · <Link href={`/plan/${q.tree}#${q.name}`}>{tree.title}</Link></>}</span>
          <h1 className="t-h1" dangerouslySetInnerHTML={{ __html: inline(q.title) }} />
          {!text && <TextTools map={`/map?in=${q.name}`} path={q.members.some((m) => m.dev) ? `/way#to-question-${q.name}` : undefined} />}
          <p className="draft">{text ? "A draft, not yet accepted by the owner of the library." : q.designed ? "The plan and its texts are drafts, not yet accepted by the owner of the library." : "This is an outline and a draft: the questions and the statements under them, before anyone has thought the inquiry through."}</p>
        </header>
        {text ? <Chapters q={text} /> : q.designed && <Html className="prose" html={md(q.question)} />}
        {/* Whoever goes through the chapters finds the answer there. */}
        {!text && q.answer && (
          <section className="links">
            <h2>The answer it teaches</h2>
            <Html className="prose" html={md(q.answer)} />
          </section>
        )}
        {spine.length > 0 && (
          <section className="links">
            <h2>{text ? "Readings on it" : q.designed ? "The spine" : "Its readings"}</h2>
            <Rows members={spine} built={!q.designed && !text} />
          </section>
        )}
        {side.length > 0 && (
          <section className="links">
            <h2>{text ? "And to the side" : "Off the spine"}</h2>
            <Rows members={side} built={!q.designed && !text} />
          </section>
        )}
        {practiceOf(q.name) && (
          <section className="links" id="together">
            <h2>All of it together</h2>
            <p className="prose">
              <Link href={`/practice/${q.name}`}>First moves, review, problems and a paper</Link>, when you have read the path.
            </p>
          </section>
        )}
        {work.length > 0 && (
          <section className="links alone" id="alone">
            <h2>On your own</h2>
            <p className="prose">These have no single right answer. Take the time they need, a day or a week, and any book you like.</p>
            {work.map((a) => (
              <section key={a.id} className="write">
                <h3 dangerouslySetInnerHTML={{ __html: a.title }} />
                {a.why && <div className="beside" dangerouslySetInnerHTML={{ __html: a.why }} />}
                <Html className="prose" html={a.html} />
                <Answer id={a.id} title={a.plain} signs={signsIn(a.source)} name="work" />
                <details>
                  <summary>What good work does</summary>
                  <ul>
                    {a.good.map((g) => (
                      <li key={g} dangerouslySetInnerHTML={{ __html: g }} />
                    ))}
                  </ul>
                </details>
                {a.note && (
                  <details>
                    <summary>Something to check yourself against</summary>
                    <Html html={a.note} />
                  </details>
                )}
              </section>
            ))}
          </section>
        )}
        <KeepAll paths={order.flatMap((m) => (m.dev ? [`/read/${m.dev}`] : []))} />
        {!text && q.missing.length > 0 && (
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
        <ReadingBar />
      </main>
    </>
  );
}
