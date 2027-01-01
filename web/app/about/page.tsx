import type { Metadata } from "next";
import { Header } from "../../components/Mark";
import { Welcome } from "../../components/Welcome";
import { facts } from "../../lib/welcome";
import "../days.css";

export const metadata: Metadata = { title: "What Archē is" };

/** What Archē is, for whoever asks. The front page does not say it. */
export default function AboutPage() {
  return (
    <>
      <Header />
      <main className="front">
        <Welcome facts={facts()} />
      </main>
    </>
  );
}
