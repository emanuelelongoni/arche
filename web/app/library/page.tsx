import type { Metadata } from "next";
import { Header } from "../../components/Mark";
import { LibraryReference } from "../../components/study/Reference";

export const metadata: Metadata = { title: "Reference" };

export default function LibraryPage() {
  return (
    <>
      <Header />
      <main className="page library">
        <LibraryReference />
      </main>
    </>
  );
}
