import type { Metadata } from "next";
import Link from "next/link";
import { notFound } from "next/navigation";
import { Fragment } from "react";
import { AtomBlock, AtomRows, Lean } from "../../../components/Atom";
import { AtWork } from "../../../components/AtWork";
import { ComeBack, Part } from "../../../components/ComeBack";
import { Compass } from "../../../components/Compass";
import { Html } from "../../../components/Html";
import { Reading } from "../../../components/Reading";
import { Veil } from "../../../components/Veil";
import { ReadingBar } from "../../../components/study/ReadingBar";
import { Header, TextTools } from "../../../components/Mark";
import { NoIdea } from "../../../components/NoIdea";
import { Sheet } from "../../../components/Sheet";
import { Turns } from "../../../components/Turns";
import { Answer } from "../../../components/study/Answer";
import { Live } from "../../../components/study/Live";
import "../../../components/study/practice.css";
import { Stuck } from "../../../components/study/Stuck";
import { Ready, Routes } from "../../../components/study/Routes";
import { Way } from "../../../components/Way";
import { entriesOf } from "../../../lib/chapters";
import { developments, shownIn } from "../../../lib/developments";
import { cameFrom, turnName, turnsOf } from "../../../lib/false";
import { againOf, STATEMENT } from "../../../lib/hands";
import { gathered } from "../../../lib/inquiries";
import { hardOf } from "../../../lib/problems";
import { restsOn } from "../../../lib/next";
import { pageOf } from "../../../lib/pages";
import { REACH, splitReach } from "../../../lib/reach";
import { atomBody, bodyUnderTitle, inline, isUntitled, labelHtml, plainTitle } from "../../../lib/render";
import { hasAtom, incoming, kindName, loadAtom } from "../../../lib/repo";
import { familyTitle } from "../../../lib/subjects";
import { elsewhere, isSentence, shared, situations } from "../../../lib/techniques";
import { compassOf, problemsOf, proofView, said, usesOf, type ProofView } from "../../../lib/theorem";
import { signsIn } from "../../../lib/study/words";

type Props = { params: Promise<{ id: string }>; searchParams: Promise<{ from?: string }> };

// Rendered when asked for: there are more than 21,000.
export const dynamic = "force-dynamic";

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const { id } = await params;
  return { title: hasAtom(id) ? plainTitle(id) : "Not found" };
}

/** Above what becomes false when the theorem is turned round or loses an assumption. */
const NOT_TRUE = "What is not true";

const gistOf = (id: string) => {
  const g = loadAtom(id)?.gist;
  return g ? inline(g).replace(/<\/?a\b[^>]*>/g, "") : undefined;
};

/** A list that shows its beginning, and the rest when asked. */
function List({ ids, first = 8, kinds, gist = gistOf }: { ids: string[]; first?: number; kinds?: boolean; gist?: ((id: string) => string | undefined) | null }) {
  const n = ids.length > first + 3 ? first : ids.length;
  return (
    <>
      <AtomRows ids={ids.slice(0, n)} gist={gist ?? undefined} kinds={kinds} />
      {n < ids.length && (
        <details className="more">
          <summary>The others</summary>
          <AtomRows ids={ids.slice(n)} kinds={kinds} />
        </details>
      )}
    </>
  );
}

function Proof({ p, open, named }: { p: ProofView; open: boolean; named: boolean }) {
  const a = loadAtom(p.id)!;
  const known = new Set(shared());
  return (
    <details className="route" id={p.id} open={open}>
      <summary>
        <b dangerouslySetInnerHTML={{ __html: p.title || (named ? "Another proof" : "The proof") }} />
        {p.gist && <span dangerouslySetInnerHTML={{ __html: p.gist }} />}
        {p.needs.length > 0 && (
          <small className="route__needs">
            To follow it you need{" "}
            {p.needs.map((n, i) => (
              <Fragment key={n.id}>
                {i > 0 && "; "}
                <Link href={`/atom/${n.id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: n.title }} />
              </Fragment>
            ))}
          </small>
        )}
        {named && <Ready id={p.id} />}
      </summary>
      <div className="route__in">
        <div>
          <Html className="atom__body" html={bodyUnderTitle(p.id)} />
          <Lean lean={a.lean} />
        </div>
        {(p.steps.length > 1 || p.techniques.length > 0) && (
          <aside>
            {p.steps.length > 1 && (
              <ol className="route__steps">
                {p.steps.map((s) => (
                  <li key={s.id}>
                    <span dangerouslySetInnerHTML={{ __html: s.html }} />
                    {s.after && <small>{s.after}</small>}
                  </li>
                ))}
              </ol>
            )}
            {p.hypotheses.some((h) => h.steps) && (
              <>
                <h4>Where the assumptions are used</h4>
                <ul>
                  {p.hypotheses.map((h, i) => (
                    <li key={i}>
                      <span dangerouslySetInnerHTML={{ __html: h.html }} /> <small>{h.steps ? `${h.steps.includes(",") ? "steps" : "step"} ${h.steps}` : "throughout"}</small>
                    </li>
                  ))}
                </ul>
              </>
            )}
            {p.techniques.length > 0 && (
              <>
                <h4>{p.techniques.length > 1 ? "Techniques" : "Technique"}</h4>
                <ul>
                  {p.techniques.map((t) => (
                    <li key={t.id}>
                      <Link href={`/atom/${t.id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: t.title }} />
                      {isSentence(t.reason) && <span className="route__how" dangerouslySetInnerHTML={{ __html: t.reason }} />}
                      {known.has(t.id) &&
                        elsewhere(t.id, a.proves ?? p.id, 1).map((o) => (
                          <span className="route__how" key={o.proof}>
                            The same in {o.subject.title.toLowerCase()}: <Link href={`/atom/${o.about}`} prefetch={false} dangerouslySetInnerHTML={{ __html: o.title }} />
                          </span>
                        ))}
                    </li>
                  ))}
                </ul>
              </>
            )}
          </aside>
        )}
      </div>
    </details>
  );
}

export default async function AtomPage({ params, searchParams }: Props) {
  const { id } = await params;
  const { from } = await searchParams;
  const a = loadAtom(id);
  if (!a) notFound();
  const near = { ...incoming(id) };
  const devs = shownIn(id);
  const plans = [...gathered().values()].filter((d) => d.has(id));
  const inCrown = devs[0]?.id ?? plans[0]?.id;
  const crown = inCrown ? `/map?at=${inCrown}` : "/map";
  const reading = from ? developments().get(from) : undefined;
  // The front matter of a book says nothing about a theorem that it names.
  const places = entriesOf(id).filter(({ chapter }) => !chapter.title.startsWith("Front matter"));
  const requires = [...new Map((a.requires ?? []).flatMap((r) => (r && hasAtom(r.atom) ? [[r.atom, r.reason] as const] : [])))];
  const parent = a.proves ?? a.refutes ?? a.solves;
  // Some atoms have a page that teaches; what the library lists about them stands below it.
  const page = pageOf(id);
  const ties = compassOf(a);
  if (page) {
    near.examples = near.examples.filter((x) => !page.named.has(x));
    near.falseClaims = near.falseClaims.filter((x) => !page.named.has(x));
    for (const side of Object.keys(ties) as (keyof typeof ties)[]) ties[side] = ties[side].filter((t) => !page.named.has(t.id));
  }
  const turns = turnsOf(id).filter((t) => !page?.named.has(t.claim));
  near.falseClaims = near.falseClaims.filter((x) => !turns.some((t) => t.claim === x));
  const origins = a.kind === "refuted-claim" ? cameFrom(id) : [];
  const proofs = near.proofs.map(proofView);
  const comparisons = near.proofs.flatMap((p) => incoming(p).comparisons).filter((c, i, all) => all.indexOf(c) === i);
  const compared = comparisons.map((c) => ({ id: c, ...splitReach(loadAtom(c)?.body ?? "") }));
  const differ = compared.filter((c) => c.differ);
  const reach = compared.filter((c) => c.reach);
  const problems = problemsOf(id).filter((p) => !page?.named.has(p.id));
  const uses = usesOf(id);
  const back = reading ? `/read/${reading.id}#${id}` : crown;
  const title = labelHtml(id);
  const hard = a.kind === "problem" ? hardOf(id) : null;
  // Without a title of its own it is not given its first words twice.
  const bare = isUntitled(id);

  const again = page ? againOf(id, true) : new Map();
  const recall = again.get(STATEMENT);

  // What the solution does, under names that serve elsewhere. It stands behind the solution, since it would give it away.
  const used = [...new Set(near.solutions.flatMap((s) => (loadAtom(s)?.techniques ?? []).flatMap((t) => (t && hasAtom(t.atom) ? [t.atom] : []))))].slice(0, 4);
  // What a problem trains. Named behind the solution, and before it only to whoever asks for a second hint:
  // there not the statement that the exercise itself asks for, and none that the solution does not apply.
  const trains = near.practises.filter((t) => hasAtom(t) && !used.includes(t));
  const helps = trains.filter((t) => loadAtom(t)?.kind === "statement" && id !== `x.${t}` && near.solutions.some((s) => loadAtom(s)?.requires?.some((r) => r?.atom === t && r.capability === "apply")));
  const technique = a.kind === "technique";
  const situation = technique ? situations().find((s) => s.techniques.includes(id)) : undefined;
  const smaller = (a.components ?? []).filter(hasAtom);
  const larger = near.partOf;

  const certified = page
    ? [
        ...page.blocks.flatMap((b, i) => (b.type === "pile" ? b.pile.lean.map((l, j) => ({ key: `${i}.${j}`, name: b.pile.title, scope: l.scope, declaration: l.declaration })) : [])),
        ...[...page.claims].map(([key, c]) => ({ key, name: c.name, scope: c.lean.scope, declaration: c.lean.declaration })),
      ]
    : [];

  const parts = [
    ...(page?.sections ?? []),
    near.atWork.length && { id: "at-work", html: "At work" },
    smaller.length + larger.length && { id: "made-of", html: "Smaller and larger" },
    proofs.length && { id: "proofs", html: page ? `The proof${proofs.length > 1 ? "s" : ""}, step by step` : proofs.length > 1 ? "Proofs" : "The proof" },
    reach.length && { id: "reach", html: REACH },
    ties.stronger.length + ties.weaker.length + ties.same.length + ties.apart.length + ties.light.length && { id: "neighbours", html: page ? "Other neighbours" : "Its neighbours" },
    near.examples.length && { id: "examples", html: "Examples" },
    turns.length + near.falseClaims.length && { id: "false", html: turns.length ? NOT_TRUE : "False claims nearby" },
    problems.length && { id: "exercises", html: page ? "More exercises" : "Exercises" },
    requires.length + uses.length && { id: "place", html: "Before and after it" },
  ].filter((p) => !!p);

  // What stands under the statement would tell somebody who comes back a part of it, so it folds with it.
  const statement = (
    <>
      <Html className="atom__body folio__says" html={page?.says || bodyUnderTitle(id)} />
      {page?.says && (
        <details className="more">
          <summary>The statement in full</summary>
          <Html className="atom__body" html={bodyUnderTitle(id)} />
        </details>
      )}
      <Lean lean={a.lean} />
      {page?.needs && <p className="assumes" dangerouslySetInnerHTML={{ __html: page.needs }} />}
      {page && page.readings.length > 0 && (
        <div className="around">
          <p>{page.readings.length > 1 ? "Whole readings are built around it:" : "A whole reading is built around it:"}</p>
          <ul>
            {page.readings.map((r) => (
              <li key={r.id}>
                <Link href={`/read/${r.id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: r.title }} /> <span dangerouslySetInnerHTML={{ __html: r.says }} />
              </li>
            ))}
          </ul>
        </div>
      )}
    </>
  );
  const taught = (
    <>
      {recall ? (
        <Part heading="" ask={recall.ask} say={recall.say}>
          {statement}
        </Part>
      ) : (
        statement
      )}
      {page && <Reading blocks={page.blocks} id={id} page={page} again={again} sections={page.sections} />}
    </>
  );

  return (
    <>
      <Header map={crown} />
      <main className={page ? "page page--reading page--taught" : "page page--folio"} id="top">
        <header className="folio__head">
          <nav className="crumbs" aria-label="Where you are">
            <Link href={back}>{reading ? "Back to the reading" : "On the map"}</Link>
            {reading && (
              <>
                <i aria-hidden="true" className="crumbs__last" />
                <Link href={back} className="crumbs__last" dangerouslySetInnerHTML={{ __html: inline(reading.title) }} />
              </>
            )}
          </nav>
          {!bare && <span className="atom__kind">{kindName(a.kind)}</span>}
          <h1 className="t-h1" data-plain={plainTitle(id)} data-kind={kindName(a.kind)} dangerouslySetInnerHTML={{ __html: bare ? kindName(a.kind) : title }} />
          <TextTools map={crown} path={["definition", "statement", "object", "construction", "technique", "representation"].includes(a.kind) ? `/way#atom-${id}` : undefined}>
            {parts.length > 1 && <Way title={title} parts={parts} />}
          </TextTools>
          {situation && (
            <p className="assumes">
              For when <Link href={`/techniques#${situation.id}`}>{situation.title[0].toLowerCase() + situation.title.slice(1)}</Link>
            </p>
          )}
          {origins.map(({ theorem, turn }) => (
            <p className="assumes" key={theorem}>
              {turn.converse && "The converse of "}
              <Link href={`/atom/${theorem}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(theorem) }} />
              {turn.change && <span dangerouslySetInnerHTML={{ __html: `, ${inline(turn.change)}` }} />}
            </p>
          ))}
          {parent && hasAtom(parent) && (
            <p className="assumes">
              {a.proves ? "A proof of " : a.refutes ? "It shows to be false: " : "A solution of "}
              <Link href={`/atom/${parent}`} prefetch={false} data-leave="" dangerouslySetInnerHTML={{ __html: labelHtml(parent) }} />
            </p>
          )}
        </header>
        <Veil />
        {again.size ? <ComeBack>{taught}</ComeBack> : taught}
        <ReadingBar text={id} />
        {page?.reading && (
          <p className="taught__from">
            How one comes to this, step by step: <Link href={`/read/${page.reading.id}`} dangerouslySetInnerHTML={{ __html: page.reading.title }} />
          </p>
        )}
        {hard?.lab && (
          <section className="work">
            <h2>Try it</h2>
            <Live name={hard.lab} state={{}} />
          </section>
        )}
        {hard && (
          <section className="work">
            <h2>Your work</h2>
            <p>It stays here until you come back.</p>
            <Answer id={id} title={plainTitle(id)} signs={signsIn(a.body)} unfolded />
          </section>
        )}
        {hard && <Stuck id={id} title={plainTitle(id)} helps={hard.helps} />}
        {a.kind === "problem" && !hard && <Answer id={id} title={plainTitle(id)} signs={signsIn(a.body)} />}
        {a.kind === "problem" && !hard && <NoIdea helps={helps} />}
        {near.solutions.length > 0 && (
          <details className="solution">
            <summary>Show a solution</summary>
            {near.solutions.map((s) => (
              <Html key={s} className="atom__body" html={atomBody(loadAtom(s)?.body ?? "")} />
            ))}
            {hard && (
              <>
                <h4>How one could find it</h4>
                <Html className="atom__body" html={hard.found} />
                <h4>And now?</h4>
                <Html className="atom__body" html={hard.next.ask} />
                <details className="more">
                  <summary>The answer to this one</summary>
                  <Html className="atom__body" html={hard.next.answer} />
                </details>
                <p className="practice__from">
                  It follows{" "}
                  {hard.follows.map((f, i) => (
                    <Fragment key={f.href}>
                      {i > 0 && " and "}
                      <Link href={f.href} prefetch={false} dangerouslySetInnerHTML={{ __html: f.title }} />
                    </Fragment>
                  ))}{" "}
                  We guess that it takes {hard.size}. <span dangerouslySetInnerHTML={{ __html: hard.origin }} />
                </p>
              </>
            )}
            {trains.length > 0 && (
              <>
                <h4>This practises</h4>
                <AtomRows ids={trains} gist={gistOf} />
              </>
            )}
            {used.length > 0 && (
              <>
                <h4>{used.length > 1 ? "Techniques" : "Technique"}</h4>
                <AtomRows ids={used} gist={gistOf} />
              </>
            )}
          </details>
        )}
        {near.witnesses.map((w) => (
          <AtomBlock key={w} id={w} kind="witness" html={bodyUnderTitle(w)} lean={loadAtom(w)?.lean} />
        ))}

        {technique && <AtWork id={id} />}
        {smaller.length + larger.length > 0 && (
          <section className="folio__part folio__two" id="made-of">
            {smaller.length > 0 && (
              <div>
                <h2>Made of</h2>
                <List ids={smaller} />
              </div>
            )}
            {larger.length > 0 && (
              <div>
                <h2>Part of</h2>
                <List ids={larger} />
              </div>
            )}
          </section>
        )}

        {proofs.length > 0 && (
          <section className="folio__part" id="proofs">
            <h2>{page ? `The proof${proofs.length > 1 ? "s" : ""}, step by step` : proofs.length > 1 ? `${["Two", "Three", "Four", "Five", "Six"][proofs.length - 2] ?? proofs.length} proofs` : "The proof"}</h2>
            <Routes proofs={proofs.map((p) => ({ id: p.id, needs: proofs.length > 1 ? restsOn(p.id) : null, view: <Proof p={p} open={proofs.length === 1 && !page} named={proofs.length > 1} /> }))} />
            {differ.length > 0 && (
              <details className="apart">
                <summary>{proofs.length > 1 ? "How they differ" : "Compared with other proofs"}</summary>
                {differ.map((c) => (
                  <Html key={c.id} className="atom__body" html={atomBody(c.differ)} />
                ))}
              </details>
            )}
          </section>
        )}

        {reach.length > 0 && (
          <section className="folio__part" id="reach">
            <h2>{REACH}</h2>
            {reach.map((c) => (
              <Html key={c.id} className="atom__body" html={atomBody(c.reach)} />
            ))}
          </section>
        )}

        <Compass title={title} ties={ties} heading={page ? "Other neighbours" : undefined} />

        {near.examples.length > 0 && (
          <section className="folio__part" id="examples">
            <h2>Examples</h2>
            <List ids={near.examples} />
          </section>
        )}
        {turns.length + near.falseClaims.length > 0 && (
          <section className="folio__part" id="false">
            <h2>{turns.length ? NOT_TRUE : "False claims nearby"}</h2>
            {turns.length > 0 && <Turns turns={turns} />}
            {turns.length > 0 && near.falseClaims.length > 0 && <h3>False claims nearby</h3>}
            {near.falseClaims.length > 0 && <List ids={near.falseClaims} />}
          </section>
        )}
        {problems.length > 0 && (
          <section className="folio__part" id="exercises">
            <h2>{page ? "More exercises" : "Exercises"}</h2>
            <ol className="tasks">
              {problems.slice(0, 6).map((p) => (
                <li key={p.id}>
                  <Link href={`/atom/${p.id}`} prefetch={false} data-leave="" dangerouslySetInnerHTML={{ __html: p.html }} />
                </li>
              ))}
            </ol>
            {problems.length > 6 && (
              <details className="more">
                <summary>More</summary>
                <ol className="tasks" start={7}>
                  {problems.slice(6, 60).map((p) => (
                    <li key={p.id}>
                      <Link href={`/atom/${p.id}`} prefetch={false} data-leave="" dangerouslySetInnerHTML={{ __html: p.html }} />
                    </li>
                  ))}
                </ol>
              </details>
            )}
          </section>
        )}
        {requires.length + uses.length > 0 && (
          <section className="folio__part folio__two" id="place">
            {requires.length > 0 && (
              <div>
                <h2>What it rests on</h2>
                <List ids={requires.map(([r]) => r)} first={7} gist={(r) => { const why = requires.find(([x]) => x === r)?.[1]; return why ? said(why) : undefined; }} />
              </div>
            )}
            {uses.length > 0 && (
              <div>
                <h2>What rests on it</h2>
                <List ids={uses.map((u) => u.id)} first={7} />
              </div>
            )}
          </section>
        )}
        {(devs.length > 0 || plans.length > 0) && (
          <section className="folio__part">
            <h2>Readings that use it</h2>
            <ul className="rows">
              {devs.map((d) => (
                <li key={d.id}>
                  <Link href={`/read/${d.id}#${id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: inline(d.title) }} />
                </li>
              ))}
              {plans.map((d) => (
                <li key={d.id}>
                  <Link href={`/read/${d.id}#${id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: inline(d.title) }} />
                  <span className="tag">to come</span>
                </li>
              ))}
            </ul>
          </section>
        )}
        <footer className="colophon">
          <p>
            {a.status === "draft" ? "Draft." : `Status: ${a.status}.`} From{" "}
            <Link href={`/family/${a.cluster}`} prefetch={false}>
              {familyTitle(a.cluster)}
            </Link>
            . <code>{id}</code>
          </p>
          {places.length > 0 && (
            <ul>
              {places.map(({ shelf, chapter, entry }) => (
                <li key={entry.id}>
                  <Link href={`/library/${shelf.name}/${chapter.key}#${entry.id}`} prefetch={false}>
                    {shelf.title}: {chapter.title}
                  </Link>
                </li>
              ))}
            </ul>
          )}
          {certified.length > 0 && (
            <details className="lean">
              <summary>What on this page a computer has proved</summary>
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
