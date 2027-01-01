import Link from "next/link";
import { claimHtml, turnName, type Turn } from "../lib/false";

/** What becomes false when one turns a theorem round or leaves something out of it. Each leads to what breaks it. */
export function Turns({ turns }: { turns: Turn[] }) {
  return (
    <ul className="turns">
      {turns.map((t) => (
        <li key={t.claim}>
          <small dangerouslySetInnerHTML={{ __html: turnName(t) }} />
          <Link href={`/atom/${t.claim}`} prefetch={false} dangerouslySetInnerHTML={{ __html: claimHtml(t.claim) }} />
        </li>
      ))}
    </ul>
  );
}
