// A reading as an event in the reader's own calendar. All of it is made in the browser, and nothing is sent to us.
export interface Plan {
  title: string;
  /** Where the reading is, in full. */
  url: string;
  minutes: number;
  /** When it begins. */
  at: Date;
}
const stamp = (d: Date) => d.toISOString().replace(/[-:]|\.\d+/g, "");
const end = (p: Plan) => new Date(p.at.getTime() + p.minutes * 60_000);

/** RFC 5545: commas and the like are marked, and a line has at most 75 bytes, never cut within a letter. */
const text = (s: string) => s.replace(/[\\;,]/g, "\\$&").replace(/\r?\n/g, "\\n");
function folded(line: string): string {
  const out = [""];
  let size = 0;
  for (const c of line) {
    const n = new TextEncoder().encode(c).length;
    if (size + n > 74) (out.push(""), (size = 0));
    out[out.length - 1] += c;
    size += n;
  }
  return out.join("\r\n ");
}

/** A file that any calendar opens. */
export function eventFile(p: Plan, now = new Date()): string {
  return [
    "BEGIN:VCALENDAR",
    "VERSION:2.0",
    "PRODID:-//Arche//arche.academy//EN",
    "BEGIN:VEVENT",
    `UID:${crypto.randomUUID()}@arche.academy`,
    `DTSTAMP:${stamp(now)}`,
    `DTSTART:${stamp(p.at)}`,
    `DTEND:${stamp(end(p))}`,
    `SUMMARY:${text(p.title)}`,
    `DESCRIPTION:${text(p.url)}`,
    `URL:${p.url}`,
    "END:VEVENT",
    "END:VCALENDAR",
    "",
  ]
    .map(folded)
    .join("\r\n");
}
/** The same for Google Calendar, which opens no files on a phone. */
export const googleLink = (p: Plan) => `https://calendar.google.com/calendar/render?${new URLSearchParams({ action: "TEMPLATE", text: p.title, dates: `${stamp(p.at)}/${stamp(end(p))}`, details: p.url })}`;

/** The first time offered: tomorrow at this hour. */
export const tomorrow = (now = new Date()) => new Date(now.getFullYear(), now.getMonth(), now.getDate() + 1, now.getHours());
/** As a field for a date and a time wants it, in the reader's own time. */
export function local(d: Date): string {
  const two = (n: number) => String(n).padStart(2, "0");
  return `${d.getFullYear()}-${two(d.getMonth() + 1)}-${two(d.getDate())}T${two(d.getHours())}:${two(d.getMinutes())}`;
}
