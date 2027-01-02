import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { DayPage } from "../../../components/days/DayPage";
import { Header } from "../../../components/Mark";
import { inWords, latest, shownOn } from "../../../lib/days/days";
import "../../days.css";

type Props = { params: Promise<{ date: string }> };

/** A day is open to everybody as soon as it has begun somewhere. Where it has not begun yet the page says so. */
async function open(params: Props["params"]) {
  const { date } = await params;
  return date <= latest(Date.now()) ? shownOn(date) : null;
}
export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const shown = await open(params);
  return shown ? { title: inWords(shown.date, true), description: shown.post.title } : { title: "Not found" };
}

export default async function Day({ params }: Props) {
  const shown = await open(params);
  if (!shown) notFound();
  return (
    <>
      <Header />
      <DayPage date={shown.date} />
    </>
  );
}
