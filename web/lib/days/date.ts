/** The date at a moment, in a time zone; without one, where this runs. */
export function dateAt(at: number, timeZone?: string): string {
  try {
    const p = Object.fromEntries(new Intl.DateTimeFormat("en-US", { timeZone, year: "numeric", month: "2-digit", day: "2-digit" }).formatToParts(at).map((x) => [x.type, x.value]));
    return `${p.year}-${p.month}-${p.day}`;
  } catch {
    // An unknown time zone.
    return new Date(at).toISOString().slice(0, 10);
  }
}
