import type { Metadata } from "next";
import Link from "next/link";
import { Header } from "../../components/Mark";
import { Search } from "../../components/study/Search";

export const metadata: Metadata = { title: "Find" };

export default function FindPage() {
  return (
    <>
      <Header />
      <main className="page find-page">
        <h1 className="t-h1">Find</h1>
        <Search />
        <p>
          <Link href="/library">All subjects</Link>
        </p>
      </main>
    </>
  );
}
