import Link from "next/link";
import { situations } from "../lib/techniques";
import { AtomRows } from "./Atom";

/**
 * For whoever does not know how to begin: the techniques by what is wanted. It does not say which one the solution uses.
 * Whoever asks once more is told the theorems on which the solution leans most.
 */
export function NoIdea({ helps = [] }: { helps?: string[] }) {
  return (
    <details className="more noidea">
      <summary>No idea how to begin?</summary>
      <p>What does the exercise want? Each of these leads to techniques, listed by what one sees before one knows the proof.</p>
      <ul>
        {situations().map((s) => (
          <li key={s.id}>
            <Link href={`/techniques#${s.id}`} prefetch={false}>
              {s.title}
            </Link>
          </li>
        ))}
      </ul>
      {helps.length > 0 && (
        <details className="noidea__more">
          <summary>Still no idea? See what helps</summary>
          <p>{helps.length > 1 ? "The solution uses these. Where could they come in?" : "The solution uses this. Where could it come in?"}</p>
          <AtomRows ids={helps} />
        </details>
      )}
    </details>
  );
}
