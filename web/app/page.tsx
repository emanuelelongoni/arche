import { headers } from "next/headers";
import { DayPage } from "../components/days/DayPage";
import { Hello, Welcome } from "../components/Welcome";
import { Header } from "../components/Mark";
import { dateAt } from "../lib/days/days";
import { FIRST_LOOK } from "../lib/study/trail";
import { facts } from "../lib/welcome";

/** The front page: what was chosen for this day, and under it, for a visitor what this place is, and for a reader their own day. */
export default async function Home() {
  // Vercel says where a request comes from. The browser puts it right if that was a wrong guess.
  const zone = (await headers()).get("x-vercel-ip-timezone");
  const now = Date.now();
  const date = dateAt(now, zone ?? "Europe/Rome");
  return (
    <>
      <script dangerouslySetInnerHTML={{ __html: FIRST_LOOK }} />
      <Header />
      <DayPage home date={date} hello={<Hello />} welcome={<Welcome facts={facts()} date={date} />} />
    </>
  );
}
