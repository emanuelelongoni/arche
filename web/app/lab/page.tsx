import type { Metadata } from "next";
import Link from "next/link";
import { StrobePlate } from "../../components/lab/Plate";
import { LETTERS } from "../../components/lab/type";
import { Header } from "../../components/Mark";
import { developments } from "../../lib/developments";
import { LABS } from "../../lib/lab/labs";
import "../../components/lab/lab.css";

export const metadata: Metadata = { title: "The labs", description: "Places to measure, predict and compare." };

/** The place of the labs: each with its question, and the readings in which its bench stands. */
export default function LabsPage() {
  return (
    <div className={`labs ${LETTERS}`} data-style="lab">
      <Header />
      <main>
        <StrobePlate title="The labs" />
        <ul className="lab__wrap labs__list">
          {LABS.map((l) => (
            <li key={l.name}>
              <h2>
                <Link href={`/lab/${l.name}`}>{l.title}</Link>
              </h2>
              <p className="labs__ask">{l.question}</p>
              <p>{l.does}</p>
              {l.readings.map((id) => (
                <p key={id} className="lab__small">
                  Its law is treated in <Link href={`/read/${id}`}>{developments().get(id)?.title}</Link>
                </p>
              ))}
            </li>
          ))}
        </ul>
        <p className="lab__wrap lab__small">What happens at these benches is calculated. It can show what a law says, and never whether nature obeys it. These texts are drafts.</p>
      </main>
    </div>
  );
}
