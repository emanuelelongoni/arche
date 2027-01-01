"use client";

import { Libre_Bodoni } from "next/font/google";
import { useEffect, useState } from "react";
import { dateAt, plus } from "../../lib/days/days";
import { Stage, type PostProps } from "./Stage";

const display = Libre_Bodoni({ subsets: ["latin", "latin-ext"], variable: "--day-display", preload: false });

const CALENDARS = [
  ["gregory", "Gregorian"],
  ["hebrew", "Hebrew"],
  ["islamic-umalqura", "Islamic"],
  ["persian", "Persian"],
  ["ethiopic", "Ethiopian"],
  ["indian", "Indian national"],
] as const;
type Calendar = (typeof CALENDARS)[number][0];
/** The names of a day in a calendar. Browsers know the calendars. */
function named(date: string, calendar: Calendar) {
  const parts = new Intl.DateTimeFormat(`en-GB-u-ca-${calendar}-nu-latn`, { timeZone: "UTC", day: "numeric", month: "long", year: "numeric" }).formatToParts(new Date(date));
  const get = (type: string) => parts.find((p) => p.type === type)?.value ?? "";
  return { day: get("day"), month: get("month"), year: get("year") || get("relatedYear") };
}
const between = (a: string, b: string) => Math.round((Date.parse(b) - Date.parse(a)) / 86_400_000);

const [FROM, TO] = ["1900-01-01", "2099-12-31"];

export default function Names({ post }: PostProps) {
  const [calendar, setCalendar] = useState<Calendar>("gregory");
  const [today, setToday] = useState<string | null>(null);
  const [other, setOther] = useState("2000-01-01");
  // A window may stay open over midnight.
  useEffect(() => {
    const look = () => setToday(dateAt(Date.now()));
    look();
    const clock = setInterval(look, 30_000);
    document.addEventListener("visibilitychange", look);
    return () => (clearInterval(clock), document.removeEventListener("visibilitychange", look));
  }, []);
  const days = today ? between(other, today) : null;
  const sheet = (date: string | null, over: string) => {
    const n = date && named(date, calendar);
    return (
      <div className="leaf">
        <span className="leaf__over">{over}</span>
        <b>{n ? n.day : " "}</b>
        <span className="leaf__month">{n ? n.month : " "}</span>
        <span className="leaf__year">{n ? n.year : " "}</span>
      </div>
    );
  };
  return (
    <Stage
      post={post}
      className={display.variable}
      art={
        <div className="almanac">
          <div className="almanac__pair">
            {sheet(other, "That day")}
            <p className="almanac__gap" role="status">
              <b>{days === null ? " " : Math.abs(days).toLocaleString("en-GB")}</b>
              <span>{days !== null && Math.abs(days) === 1 ? "day" : "days"}</span>
            </p>
            {sheet(today, "Today")}
          </div>
          <div className="almanac__names" role="group" aria-label="Calendar">
            {CALENDARS.map(([id, name]) => (
              <button key={id} type="button" aria-pressed={calendar === id} onClick={() => setCalendar(id)}>
                {name}
              </button>
            ))}
          </div>
        </div>
      }
    >
      <div className="stage__acts">
        <label>
          Your birthday, or any day{" "}
          <input type="date" value={other} min={FROM} max={TO} onChange={(e) => e.target.value >= FROM && e.target.value <= TO && e.target.value.length === TO.length && setOther(e.target.value)} />
        </label>
        <button type="button" aria-label="A day earlier" disabled={other === FROM} onClick={() => setOther(plus(other, -1))}>
          −1
        </button>
        <button type="button" aria-label="A day later" disabled={other === TO} onClick={() => setOther(plus(other, 1))}>
          +1
        </button>
      </div>
      <p>The day you choose stays in this window.</p>
    </Stage>
  );
}
