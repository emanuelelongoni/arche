import type { Block } from "../lib/developments";
import type { ProofMapView } from "../lib/proofmap";
import { kindName } from "../lib/repo";
import { AtomBlock } from "./Atom";
import { Check } from "./Check";
import { Html } from "./Html";

/** An atom in the words of the lesson. Its kind is the link to the atom. */
function Told({ id, kind, title, html }: { id: string; kind: string; title: string; html: string }) {
  return (
    <section className="atom atom--told" id={id} data-kind={kind}>
      <p className="atom__head">
        <a href={`/atom/${id}`} className="atom__kind atom__open" title="Open the full statement and its proof">
          {kindName(kind)}
        </a>
        {title && <span className="atom__title" dangerouslySetInnerHTML={{ __html: title }} />}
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

export function Lesson({ blocks }: { blocks: Block[] }) {
  return (
    <article>
      {blocks.map((b, i) => {
        switch (b.type) {
          case "prose":
            return <Html key={i} className="prose" html={b.html} />;
          case "told":
            return <Told key={i} {...b} />;
          case "pause":
            return (
              <section key={i} className="pause">
                <Html className="pause__ask" html={b.html} />
                {b.answer && (
                  <details>
                    <summary>When you have thought about it</summary>
                    <Html html={b.answer} />
                  </details>
                )}
              </section>
            );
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
                {b.solution && (
                  <details>
                    <summary>Solution</summary>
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
