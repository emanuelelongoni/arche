import type { Metadata } from "next";
import { Account } from "../../components/account/Account";
import { Header } from "../../components/Mark";

export const metadata: Metadata = { title: "Your account" };

export default function AccountPage() {
  return (
    <>
      <Header />
      <main className="page page--account">
        <h1 className="t-h1">Your account</h1>
        <p><a href="/way#journey">Your journey</a></p>
        <Account />
      </main>
    </>
  );
}
