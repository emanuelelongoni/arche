import type { Metadata } from "next";
import { Header } from "../../components/Mark";
import { Welcome } from "../../components/Welcome";
import { FIRST } from "../../lib/days/days";
import { facts } from "../../lib/welcome";
import "../days.css";

export const metadata: Metadata = { title: "What Archē is" };

/** What visitors see on the front page, at an address of its own. */
export default function AboutPage() {
  return (
    <>
      <Header />
      <main className="front">
        <Welcome facts={facts()} date={FIRST} alone />
      </main>
    </>
  );
}
