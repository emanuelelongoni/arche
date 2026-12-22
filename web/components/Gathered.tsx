import type { Gathered } from "../lib/gather";
import { atomBody } from "../lib/render";
import { incoming, loadAtom } from "../lib/repo";
import { AtomBlock } from "./Atom";
import { Html } from "./Html";

/** The atoms of a development that is not written, in full, each after what it needs. */
export function GatheredAtoms({ dev }: { dev: Gathered }) {
  const onPage = new Set(dev.shows);
  return (
    <article>
      {dev.shows.map((id) => {
        const a = loadAtom(id)!;
        return (
          <AtomBlock key={id} id={id} kind={a.kind} html={atomBody(a.body, { onPage })} lean={a.lean}>
            {incoming(id).solutions.map((s) => (
              <details key={s}>
                <summary>Solution</summary>
                <Html className="atom__body" html={atomBody(loadAtom(s)?.body ?? "", { onPage })} />
              </details>
            ))}
          </AtomBlock>
        );
      })}
    </article>
  );
}
