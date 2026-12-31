import Link from "next/link";
import type { ReactNode } from "react";
import { isUntitled, labelHtml, titleHtml } from "../lib/render";
import { kindName, loadAtom, type LeanRecord } from "../lib/repo";
import { fileAt } from "../lib/site";
import { Certificate } from "./Certificate";
import { Html } from "./Html";

export function Lean({ lean }: { lean?: LeanRecord }) {
  // Only a record that names a declaration is a certificate; one that says it is not certified is not mentioned.
  if (!lean?.declaration || (lean.status && lean.status !== "certified")) return null;
  return (
    <Certificate name={lean.declaration} path={lean.path} at={lean.path && fileAt(lean.path)}>
      <p>{lean.scope}</p>
    </Certificate>
  );
}

/** An atom set apart in a text, as a book sets a theorem. */
export function AtomBlock({ id, kind, html, lean, children }: { id: string; kind: string; html: string; lean?: LeanRecord; children?: ReactNode }) {
  return (
    <section className="atom" id={id} data-kind={kind}>
      <p className="atom__head">
        <Link href={`/atom/${id}`} className="atom__kind" style={{ textDecoration: "none" }} prefetch={false}>
          {kindName(kind)}
        </Link>
        {!isUntitled(id) && <Link href={`/atom/${id}`} className="atom__title" prefetch={false} dangerouslySetInnerHTML={{ __html: titleHtml(id) }} />}
      </p>
      <Html className="atom__body" html={html} />
      {children}
      <Lean lean={lean} />
    </section>
  );
}

/** Links to atoms, one to a row, each with its gist when it has one. */
export function AtomRows({ ids, gist, kinds }: { ids: string[]; kinds?: boolean; gist?: (id: string) => string | undefined }) {
  return (
    <ul className="rows">
      {ids.map((id) => {
        const g = gist?.(id);
        return (
          <li key={id}>
            <Link href={`/atom/${id}`} prefetch={false} dangerouslySetInnerHTML={{ __html: labelHtml(id) }} />
            {kinds && <span className="tag">{kindName(loadAtom(id)?.kind ?? "").toLowerCase()}</span>}
            {g && <small dangerouslySetInnerHTML={{ __html: g }} />}
          </li>
        );
      })}
    </ul>
  );
}
