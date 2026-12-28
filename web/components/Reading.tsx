import type { Block } from "../lib/developments";
import type { PageView } from "../lib/pages";
import type { ProofMapView } from "../lib/proofmap";
import { plainTitle } from "../lib/render";
import { kindName, loadAtom } from "../lib/repo";
import { signsIn } from "../lib/study/words";
import { AtomBlock, Lean } from "./Atom";
import { Recall, YesNo } from "./Ask";
import { Check } from "./Check";
import { Html } from "./Html";
import { Neighbours, Techniques } from "./Neighbours";
import { Pile } from "./Pile";
import { Answer } from "./study/Answer";
import { Live } from "./study/Live";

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

/** A reading, or with `page` the page of an atom, which is written in the same form. */
export function Reading({ blocks, id, page }: { blocks: Block[]; id?: string; page?: PageView }) {
  return (
    <article>
      {blocks.map((b, i) => {
        switch (b.type) {
          case "prose":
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
            return <Recall key={i} id={b.id} title={blocks.flatMap((x) => (x.type === "write" && x.id === b.id ? [x.plain] : []))[0] ?? ""} html={b.html} />;
          case "write":
            return (
              <section key={i} className="write" id={b.name}>
                {b.title && <h3 dangerouslySetInnerHTML={{ __html: b.title }} />}
                <Html html={b.html} />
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
            return <Live key={i} name={b.name} state={b.state} />;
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
    </article>
  );
}
