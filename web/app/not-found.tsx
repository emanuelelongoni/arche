import Link from "next/link";
import { Header } from "../components/Mark";

export default function NotFound() {
  return (
    <>
      <Header />
      <main className="page">
        <h1 className="t-h1">Nothing grows here</h1>
        <p>
          The library has nothing under this name. <Link href="/">Back to the plant</Link>
        </p>
      </main>
    </>
  );
}
