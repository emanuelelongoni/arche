"use client";

import { useEffect, useId, useState } from "react";
import { eventFile, googleLink, local, tomorrow } from "../../lib/study/calendar";
import type { NextReading } from "../../lib/study/next";

/** Puts a reading into the reader's calendar, at a time they choose. */
export function Calendar({ of }: { of: NextReading }) {
  const [open, setOpen] = useState(false);
  const [when, setWhen] = useState("");
  const [file, setFile] = useState("");
  const id = useId();
  const at = new Date(when);
  const good = !Number.isNaN(at.getTime());
  const plan = { title: `Archē: ${of.plain}`, url: `${typeof location === "undefined" ? "" : location.origin}${of.href}`, minutes: of.minutes, at };
  useEffect(() => {
    if (!open || !good) return setFile("");
    const url = URL.createObjectURL(new Blob([eventFile(plan)], { type: "text/calendar;charset=utf-8" }));
    setFile(url);
    return () => URL.revokeObjectURL(url);
  }, [open, when, of]);
  if (!open)
    return (
      <button type="button" className="rows__let" onClick={() => (setWhen(local(tomorrow())), setOpen(true))}>
        Add to my calendar
      </button>
    );
  return (
    <span className="next__when">
      <label htmlFor={id}>When?</label> <input id={id} className="input" type="datetime-local" value={when} onChange={(e) => setWhen(e.target.value)} />
      {good && (
        <>
          <a className="rows__let" href={file || undefined} download="arche.ics">
            Calendar file
          </a>
          <a className="rows__let" href={googleLink(plan)} target="_blank" rel="noreferrer">
            Google Calendar
          </a>
        </>
      )}
      <button type="button" className="rows__let" onClick={() => setOpen(false)}>
        Close
      </button>
    </span>
  );
}
