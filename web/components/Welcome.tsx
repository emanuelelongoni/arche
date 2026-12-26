import Link from "next/link";
import { FIRST } from "../lib/days/days";
import type { Facts } from "../lib/welcome";
import { Html } from "./Html";
import { TryOne } from "./TryOne";

/** In one sentence. On the front page it stands right under the day. */
export const Hello = ({ as: Title = "h2" }: { as?: "h1" | "h2" }) => (
  <header className="hello">
    <Title>A free place to study seriously, for a lifetime.</Title>
    <p>
      <i>Archē</i> is Greek for a beginning, and for the ground on which something stands. This one begins with mathematics. The sciences, philosophy and the other humanities are to follow.
    </p>
  </header>
);
const many = (n: number) => n.toLocaleString("en-GB");
const NUMBERS = ["No", "One", "Two", "Three", "Four", "Five", "Six", "Seven", "Eight", "Nine", "Ten", "Eleven", "Twelve", "Thirteen", "Fourteen", "Fifteen"];
const word = (n: number) => NUMBERS[n] ?? String(n);

/**
 * What this place is, for somebody who has come for the first time. It promises nothing: each part is a thing that is here
 * today and can be used on the spot, and every number is counted when the site is built.
 */
export function Welcome({ facts: f, date, alone = false }: { facts: Facts; date: string; alone?: boolean }) {
  const q = f.questions[(((Date.parse(date) - Date.parse(FIRST)) / 86_400_000) % f.questions.length + f.questions.length) % f.questions.length];
  return (
    <div className="welcome">
      {alone && <Hello as="h1" />}
      <h2 className="welcome__now">What you can use today</h2>

      <section className="welcome__ask">
        <div>
          <h3>It asks before it tells</h3>
          <p>Every reading grows from a question that you can think about first. Here is one. It needs no formula.</p>
        </div>
        <div className="welcome__card">
          <TryOne drill={q.drill} />
          <p className="welcome__from">
            From the reading{" "}
            <Link href={q.href} prefetch={false}>
              {q.title}
            </Link>
          </p>
        </div>
      </section>

      <section className="welcome__proofs">
        <div>
          <h3>One truth, {word(f.theorem.proofs.length).toLowerCase()} reasons</h3>
          <p>
            <Link href={`/atom/${f.theorem.id}`} prefetch={false}>
              {f.theorem.title}
            </Link>
            . Each proof sees something that the others miss, so you find them side by side.
          </p>
          <p>
            Of the {many(f.proofs)} proofs in the library, {many(f.certified)} come with a certificate in Lean, a program that accepts no gap in an argument. What each one covers is written beside it.
          </p>
        </div>
        <ol>
          {f.theorem.proofs.map((p) => (
            <li key={p.id}>
              <Link href={`/atom/${p.id}`} prefetch={false}>
                <b>{p.title}</b>
                <span>{p.gist}</span>
              </Link>
            </li>
          ))}
        </ol>
      </section>

      <section className="welcome__path">
        <div>
          <h3>It finds out where you stand</h3>
          <p>Some questions, each chosen by what you answered before, show how far you have come in each subject. After that there is something fitting to do every day. It is a proposal and never an order: every page is open to everybody.</p>
          <p>
            <Link href="/next" prefetch={false} className="welcome__do">
              Find where to begin
            </Link>
          </p>
        </div>
        <svg viewBox="0 0 560 250" role="img" aria-label="A way through the library: what you have, the next step, and what it leads to">
          <g className="welcome__ways">
            <path d="M40 200C120 200 130 150 200 150S300 110 340 96S440 60 516 46" />
            <path d="M200 150C260 160 290 196 350 196S450 170 500 172" />
            <path d="M124 175C150 130 170 80 240 66S320 40 360 30" />
          </g>
          <path className="welcome__had" d="M40 200C120 200 130 150 200 150" />
          {[[40, 200], [124, 175], [200, 150]].map(([x, y]) => (
            <circle key={x} cx={x} cy={y} r="8" className="is-had" />
          ))}
          <circle cx="281" cy="128" r="15" className="is-now" />
          {[[340, 96], [406, 74], [289, 183], [407, 189], [500, 172], [176, 98], [289, 54], [360, 30]].map(([x, y]) => (
            <circle key={`${x}.${y}`} cx={x} cy={y} r="6.5" />
          ))}
          <circle cx="516" cy="46" r="13" className="is-goal" />
        </svg>
      </section>

      <section className="welcome__desk">
        <div>
          <h3>And there is a desk</h3>
          <p>Write in the margin with the keyboard or with a pencil, prove things in your own words, and find everything again where you left it. No points, no streaks, nothing that counts your days.</p>
        </div>
        <Html className="welcome__hand" html="<p>2 · 3 · 5 · 7 + 1 = 211, a prime.</p><p>Always?</p><p>2 · 3 · 5 · 7 · 11 · 13 + 1 = 30031 = 59 · 509. No!</p>" />
      </section>

      <footer>
        <p>
          {word(f.subjects)} subjects, {many(f.readings)} readings, {many(f.atoms)} definitions, theorems, proofs, examples and problems. All of them are drafts written by AI, and they grow and are corrected from day to day.
        </p>
        <p>
          Everything is free. <Link href="/account" prefetch={false}>With an account</Link>, which needs only an email address, what you write is on all your devices.
        </p>
      </footer>
    </div>
  );
}
