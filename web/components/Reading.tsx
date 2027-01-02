import type { Block } from "../lib/developments";
import type { Again } from "../lib/hands";
import type { PageView } from "../lib/pages";
import type { ProofMapView } from "../lib/proofmap";
import { plainTitle } from "../lib/render";
import { kindName, loadAtom } from "../lib/repo";
import { signsIn } from "../lib/study/words";
import { AtomBlock, Lean } from "./Atom";
import { Recall, YesNo } from "./Ask";
import { Bench } from "./Bench";
import { Check } from "./Check";
import { ComeBack, Part } from "./ComeBack";
import { Html } from "./Html";
import { Neighbours, Techniques } from "./Neighbours";
import { Pile } from "./Pile";
import { Answer } from "./study/Answer";
import { Live, LiveText } from "./study/Live";
import { Worlds } from "./Worlds";

/** An atom in the words of the reading. Its kind is the link to the atom. */
function Told({ id, kind, title, html, reading }: { id: string; kind: string; title: string; html: string; reading?: string }) {
  return (
    <section className="atom atom--told" id={id} data-kind={kind}>
      <p className="atom__head">
        {/* Its own page has everything known about it, and leads back here. */}
        <a href={`/atom/${id}${reading ? `?from=${reading}` : ""}`} className="atom__open" data-leave="" title="Everything about it">
          <span className="atom__kind">{kindName(kind)}</span>
          {title && <span className="atom__title" dangerouslySetInnerHTML={{ __html: title }} />}
        </a>
      </p>
      <Html className="atom__body" html={html} />
    </section>
  );
}

function ProofMap({ view }: { view: ProofMapView }) {
  return (
    <figure className="proofs">
      {view.sizes.map((s) => (
        <div key={s.name} className={`proofs__in proofs__in--${s.name}`} style={{ width: s.width, height: s.height }} role="img" aria-label={view.alt}>
          <svg viewBox={`0 0 ${s.width} ${s.height}`} width={s.width} height={s.height} aria-hidden="true">
            <path className="proofs__soil" d={`M0 ${s.ground}H${s.width}`} />
            <path className="proofs__body" d={s.body} fillRule="evenodd" />
            {s.lines.map((d, i) => (
              <path key={i} className="proofs__line" d={d} style={{ opacity: 0.75 - i * 0.22 }} />
            ))}
          </svg>
          {s.rooms.map((r, i) => (
            <div key={i} className="proofs__room" data-tone={r.tone || undefined} style={{ left: r.left, top: r.top, width: r.width }} dangerouslySetInnerHTML={{ __html: r.html }} />
          ))}
          {s.routes.map((r, i) => (
            <div key={i} className="proofs__route" style={{ left: r.left, top: r.top }} dangerouslySetInnerHTML={{ __html: r.html }} />
          ))}
        </div>
      ))}
      {view.caption && <figcaption dangerouslySetInnerHTML={{ __html: view.caption }} />}
    </figure>
  );
}

const HEADING = /(?=<h2 id=)/;
/** Whether what follows `html` stands under the heading "Problems", given whether what preceded it did. */
function underProblems(html: string, before: boolean): boolean {
  const last = html.match(/<h2 id=[\s\S]*?<\/h2>/g)?.at(-1);
  return last ? last.replace(/<[^>]*>/g, "").trim() === "Problems" : before;
}
/** The blocks of a reading in its parts: what stands before the first heading, and each heading with what follows it. */
function partsOf(blocks: Block[]): { heading: string; blocks: Block[] }[] {
  const parts: { heading: string; blocks: Block[] }[] = [{ heading: "", blocks: [] }];
  for (const b of blocks) {
    if (b.type !== "prose") {
      parts.at(-1)!.blocks.push(b);
      continue;
    }
    for (const html of b.html.split(HEADING)) {
      const [, heading = "", rest] = /^(<h2 id=[\s\S]*?<\/h2>)?([\s\S]*)$/.exec(html)!;
      if (heading) parts.push({ heading, blocks: [] });
      if (rest.trim()) parts.at(-1)!.blocks.push({ type: "prose", html: rest });
    }
  }
  return parts;
}

/** A reading, or with `page` the page of an atom, which is written in the same form. `again`: its questions for coming back. */
export function Reading({ blocks, id, page, again, sections = [], exercises = false }: { blocks: Block[]; id?: string; page?: PageView; again?: Map<string, Again>; sections?: { html: string }[]; /** What stands under "Problems" are exercises here: the problems of its path have pages of their own. */ exercises?: boolean }) {
  if (!again?.size)
    return (
      <article>
        <Blocks blocks={blocks} all={blocks} id={id} page={page} exercises={exercises} />
      </article>
    );
  return (
    <article>
      <ComeBack>
        {partsOf(blocks).map((p, i) => {
          const inside = <Blocks blocks={p.blocks} all={blocks} id={id} page={page} under={underProblems(p.heading, false)} exercises={exercises} />;
          const a = again.get(sections[i - 1]?.html ?? "");
          return a ? (
            <Part key={i} heading={p.heading} ask={a.ask} say={a.say}>
              {inside}
            </Part>
          ) : (
            <section key={i} className="part">
              {p.heading && <Html className="prose" html={p.heading} />}
              {inside}
            </section>
          );
        })}
      </ComeBack>
    </article>
  );
}

/** `all`: every block of the page, since one part may ask about what was written in another.
 *  `under`: these blocks stand under the heading "Problems", which is not among them. */
function Blocks({ blocks, all, id, page, under = false, exercises = false }: { blocks: Block[]; all: Block[]; id?: string; page?: PageView; under?: boolean; exercises?: boolean }) {
  let problems = under;
  return (
    <>
      {blocks.map((b, i) => {
        switch (b.type) {
          case "prose":
            problems = underProblems(b.html, problems);
            return <Html key={i} className="prose" html={b.html} />;
          case "told":
            return <Told key={i} {...b} reading={id} />;
          case "pause":
            return (
              <section key={i} className="pause">
                <Html className="pause__ask" html={b.html} />
                {b.yes !== undefined && <YesNo answer={b.yes} html={b.answer} />}
                {b.answer && b.yes === undefined && (
                  <details>
                    <summary>When you have thought about it</summary>
                    <Html html={b.answer} />
                  </details>
                )}
              </section>
            );
          case "note":
            return <div key={i} className="beside" dangerouslySetInnerHTML={{ __html: b.html }} />;
          case "pile":
            return <Pile key={i} pile={b.pile} />;
          case "neighbours":
            return page && <Neighbours key={i} page={page} />;
          case "techniques":
            return page && <Techniques key={i} page={page} />;
          case "claim":
            return (
              <section key={i} className="atom atom--told" id={b.name || undefined}>
                <h3 className="atom__title" dangerouslySetInnerHTML={{ __html: b.title }} />
                <Html className="atom__body" html={b.html} />
                {b.proof && (
                  <details>
                    <summary>Proof</summary>
                    <Html html={b.proof} />
                  </details>
                )}
                <Lean lean={page?.claims.get(b.name)?.lean} />
              </section>
            );
          case "recall":
            return <Recall key={i} id={b.id} title={all.flatMap((x) => (x.type === "write" && x.id === b.id ? [x.plain] : []))[0] ?? ""} html={b.html} />;
          case "write":
            return (
              // Among the problems it is framed as one of them.
              <section key={i} className={problems ? "write atom" : "write"} id={b.name} data-kind={problems ? "problem" : undefined}>
                {problems ? (
                  <div className="atom__head">
                    <span className="atom__kind">{exercises ? "Exercise" : kindName("problem")}</span>
                    {b.title && <h3 className="atom__title" dangerouslySetInnerHTML={{ __html: b.title }} />}
                  </div>
                ) : (
                  b.title && <h3 dangerouslySetInnerHTML={{ __html: b.title }} />
                )}
                <Html className={problems ? "atom__body" : undefined} html={b.html} />
                <Answer id={b.id} title={b.plain} size={b.size} signs={signsIn(b.signs)} name={b.size !== "line" ? "answer" : b.plain === "Your question" ? "question" : "guess"} />
                {b.hints.map((h, j) => (
                  <details key={j}>
                    <summary>{j ? "Another hint" : "A hint"}</summary>
                    <Html html={h} />
                  </details>
                ))}
                {b.model && (
                  <details className="solution">
                    <summary>Compare with one good answer</summary>
                    <Html html={b.model} />
                  </details>
                )}
              </section>
            );
          case "live":
            return <Live key={i} name={b.name} said={b.said} state={b.state} />;
          case "said":
            return <LiveText key={i} name={b.name} html={b.html} />;
          case "figure":
            return (
              <figure key={i} className="plate plate--still" data-said={/data-said="([^"]*)"/.exec(b.svg)?.[1]}>
                <div dangerouslySetInnerHTML={{ __html: b.svg }} />
                {b.html && <figcaption dangerouslySetInnerHTML={{ __html: b.html }} />}
              </figure>
            );
          case "bench":
            return <Bench key={i} bench={b.bench} carry={b.carry} />;
          case "worlds":
            return <Worlds key={i} of={id ?? ""} worlds={b.worlds} proof={b.proof} />;
          case "proofs":
            return <ProofMap key={i} view={b.view} />;
          case "check":
            return <Check key={i} check={b.check} />;
          case "missing":
            return (
              <p key={i} className="draft">
                Something the text shows here, {b.what}, is not in the library at present.
              </p>
            );
          default:
            return (
              <AtomBlock key={i} id={b.id} kind={b.kind} html={b.html}>
                {b.type === "problem" && <Answer id={b.id} title={plainTitle(b.id)} signs={signsIn(loadAtom(b.id)?.body ?? "")} />}
                {b.solution && (
                  <details className="solution">
                    <summary>Show a solution</summary>
                    <Html className="atom__body" html={b.solution} />
                  </details>
                )}
              </AtomBlock>
            );
        }
      })}
    </>
  );
}
