import Link from "next/link";
import { situations } from "../lib/techniques";

/** For whoever does not know how to begin: the techniques by what is wanted. It does not say which one the solution uses. */
export function NoIdea() {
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
    </details>
  );
}
