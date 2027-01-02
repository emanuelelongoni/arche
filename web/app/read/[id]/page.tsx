import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Moves } from "../../../components/AtWork";
import { GatheredAtoms } from "../../../components/Gathered";
import { Html } from "../../../components/Html";
import { Reading } from "../../../components/Reading";
import { Veil } from "../../../components/Veil";
import { ReadingBar } from "../../../components/study/ReadingBar";
import { Header, TextTools } from "../../../components/Mark";
import { MemberLink, TieRow } from "../../../components/Members";
import { Sheet } from "../../../components/Sheet";
import { Way } from "../../../components/Way";
import { developments, readingOf } from "../../../lib/developments";
import { againOf } from "../../../lib/hands";
import { gathered, nextOf, placeOf, type Member, plan as plans } from "../../../lib/inquiries";
import { hardAfter, practiceOf } from "../../../lib/problems";
import "../../../components/study/practice.css";
import { inline, md, plainText } from "../../../lib/render";
import { movesIn } from "../../../lib/techniques";

type Props = { params: Promise<{ id: string }> };

export const dynamicParams = false;
export const generateStaticParams = () => [...developments().keys(), ...gathered().keys()].map((id) => ({ id }));

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const { id } = await params;
  const plan = gathered().get(id);
  return { title: developments().get(id)?.title ?? (plan ? plainText(plan.title) : "Not found") };
}

function Row({ m, lead }: { m: Member; lead?: boolean }) {
  return (
    <li>
      <MemberLink m={m} lead={lead} />
    </li>
  );
}

export default async function Read({ params }: Props) {
  const { id } = await params;
  const dev = developments().get(id);
  const plan = gathered().get(id);
  if (!dev && !plan) notFound();
  const place = placeOf(id);
  const next = place && nextOf(place.inquiry, place.member.handle);
  const back = `/map?at=${id}`;
  const hard = hardAfter(id);
  const together = place && practiceOf(place.inquiry.name) ? `/practice/${place.inquiry.name}` : null;
  const reading = dev && readingOf(dev);
  const certified =
    reading?.blocks.flatMap((b, i) =>
      b.type === "check" && b.check.lean ? [{ key: b.check.id, name: `Exercise ${b.check.n}`, ...b.check.lean }] : b.type === "pile" ? b.pile.lean.map((l, j) => ({ key: `${i}.${j}`, name: b.pile.title, ...l })) : [],
    ) ?? [];
  return (
    <>
      <Header map={back} />
      <main className="page page--reading" id="top">
        <header className="page__head">
          <nav className="crumbs" aria-label="Where you are">
            {place && (
              <>
                <Link href={`/plan/${place.inquiry.tree}#${place.inquiry.name}`} className="crumbs__wide">
                  {plans().trees.find((t) => t.id === place.inquiry.tree)!.title}
                </Link>
                <i aria-hidden="true" className="crumbs__wide" />
                <Link href={`/inquiry/${place.inquiry.name}`} dangerouslySetInnerHTML={{ __html: inline(place.inquiry.title) }} />
              </>
            )}
          </nav>
          <h1 className="t-h1" dangerouslySetInnerHTML={{ __html: inline(dev?.title ?? plan!.title) }} />
          <TextTools map={back} path={dev && place ? `/way#text-${id}` : undefined}>
            {reading && <Way title={inline(dev.title)} parts={reading.sections} />}
          </TextTools>
        </header>
        {plan && (
          <div className="prose">
            <Html html={md(plan.opening)} />
            <Html html={md(plan.answer)} />
          </div>
        )}
        {plan && <GatheredAtoms dev={plan} />}
        <Veil />
        {reading && <Reading blocks={reading.blocks} id={id} again={againOf(id)} sections={reading.sections} exercises={!!together} />}
        {dev && (hard.length > 0 || together) && (
          <section className="more-wanted">
            <h2>When you want more</h2>
            {hard.map((h) => (
              <p key={h.href}>
                <Link href={h.href} prefetch={false} dangerouslySetInnerHTML={{ __html: h.title }} />. A problem. Nobody tells you how to begin.
              </p>
            ))}
            {together && (
              <p>
                At the end of the path: <Link href={together}>all of it together</Link>, with mixed questions, problems and a paper.
              </p>
            )}
          </section>
        )}
        <ReadingBar text={place ? `${place.inquiry.name}/${place.member.handle}` : undefined} subject={place?.inquiry.tree} />
        {dev && <Moves moves={movesIn(id)} />}
        {next && (
          <nav className="onward" aria-label="Where to go from here">
            {next.spine.length > 0 && (
              <>
                <h2>{next.spine.length > 1 ? "Where to go next, either way" : "Where to go next"}</h2>
                <ul className="rows">
                  {next.spine.map((m) => (
                    <Row key={m.handle} m={m} lead />
                  ))}
                </ul>
              </>
            )}
            {next.side.length > 0 && (
              <>
                <h2>Side paths from here</h2>
                <ul className="rows">
                  {next.side.map((m) => (
                    <Row key={m.handle} m={m} />
                  ))}
                </ul>
              </>
            )}
            {next.leads.length > 0 && (
              <>
                <h2>In other inquiries</h2>
                <ul className="rows">
                  {next.leads.map((l) => (
                    <TieRow key={`${l.to.name}.${l.end.handle}`} to={l.to} m={l.end} why={l.reason} />
                  ))}
                </ul>
              </>
            )}
            {next.used.length > 0 && (
              <>
                <h2>Built on this elsewhere</h2>
                <ul className="rows">
                  {next.used.map((l) => (
                    <TieRow key={`${l.to.name}.${l.end.handle}`} to={l.to} m={l.end} why={l.reason} />
                  ))}
                </ul>
              </>
            )}
            {/* The reason of such a link speaks from the other page, "here" and "there", so its question stands instead. */}
            {next.from.length > 0 && (
              <>
                <h2>Other ways to this page</h2>
                <ul className="rows">
                  {next.from.map((l) => (
                    <TieRow key={`${l.from.name}.${l.start.handle}`} to={l.from} m={l.start} why={l.start.question} />
                  ))}
                </ul>
              </>
            )}
            {!next.spine.length && !next.side.length && !next.leads.length && !next.used.length && !next.from.length && <h2>This path ends here for now</h2>}
          </nav>
        )}
        <footer className="colophon">
          <p>{plan ? "This reading is still to be written; its statements and proofs are drafts." : dev!.status === "draft" ? "This reading is a draft." : `Status: ${dev!.status}.`}</p>
          {certified.length > 0 && (
            <details className="lean">
              <summary>Which answers a computer has proved</summary>
              <ul>
                {certified.map((c) => (
                  <li key={c.key}>
                    <em dangerouslySetInnerHTML={{ __html: c.name }} />. {c.scope} <code>{c.declaration}</code>
                  </li>
                ))}
              </ul>
            </details>
          )}
        </footer>
      </main>
      <Sheet />
    </>
  );
}
