import type { Entry, PageView } from "../lib/pages";

function Entries({ items }: { items: Entry[] }) {
  return (
    <dl className="kin">
      {items.map((e, i) => (
        <div key={i}>
          <dt>
            {/* A formula may hold no link of its own, so the name as a whole is one. */}
            {e.atom ? <a href={`/atom/${e.atom}`} dangerouslySetInnerHTML={{ __html: e.name }} /> : <b dangerouslySetInnerHTML={{ __html: e.name }} />}
            {e.how && <i dangerouslySetInnerHTML={{ __html: e.how }} />}
          </dt>
          <dd>
            <span dangerouslySetInnerHTML={{ __html: e.says }} />
            {e.more && (
              <>
                {" "}
                <a href={`/atom/${e.more}`}>More about it</a>
              </>
            )}
          </dd>
        </div>
      ))}
    </dl>
  );
}

export const Techniques = ({ page }: { page: PageView }) => <Entries items={page.techniques} />;

/** The neighbours of a statement by the kind of likeness, each with what is kept and what is lost. */
export function Neighbours({ page }: { page: PageView }) {
  return page.neighbours.map((g) => (
    <section key={g.title} className="kin__group">
      <h3>{g.title}</h3>
      {g.note && <div className="beside" dangerouslySetInnerHTML={{ __html: g.note }} />}
      <Entries items={g.items} />
    </section>
  ));
}
