import { notFound } from "next/navigation";
import { DayPage } from "../../../components/days/DayPage";
import { Header } from "../../../components/Mark";
import { Hello, Welcome } from "../../../components/Welcome";
import { shownOn } from "../../../lib/days/days";
import { FIRST_LOOK } from "../../../lib/study/trail";
import { facts } from "../../../lib/welcome";
import "../../days.css";

type Props = { params: Promise<{ date: string }> };

// Made once for each date, when the first reader comes on that date, and kept near the readers from then on.
export const dynamic = "force-static";
export const generateStaticParams = () => [];

/**
 * The front page: what was chosen for this day, and under it, for a visitor what this place is, and for a reader their own day.
 * It stands at "/": proxy.ts chooses the date, and lets nobody ask for one here.
 */
export default async function Home({ params }: Props) {
  const { date } = await params;
  if (!shownOn(date)) notFound();
  return (
    <>
      <script dangerouslySetInnerHTML={{ __html: FIRST_LOOK }} />
      <Header />
      <DayPage home date={date} hello={<Hello />} welcome={<Welcome facts={facts()} date={date} />} />
    </>
  );
}
