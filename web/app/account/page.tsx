import type { Metadata } from "next";
import { Account } from "../../components/account/Account";
import { AccountJourney } from "../../components/study/AccountAccess";
import { Header } from "../../components/Mark";

export const metadata: Metadata = { title: "Your account" };

export default function AccountPage() {
  return (
    <>
      <Header />
      <main className="page page--account">
        <h1 className="t-h1">Your account</h1>
        <AccountJourney />
        <Account />
      </main>
    </>
  );
}
