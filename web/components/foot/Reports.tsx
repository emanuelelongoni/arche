"use client";

import Link from "next/link";
import { useEffect, useState } from "react";

type Report = { id: string; sent: string; page: string; quote: string; said: string };

/** For those who look after the site: what readers have reported. It is shown as plain words, whatever it holds. */
export function Reports() {
  const [reports, set] = useState<Report[] | null>(null);
  const [told, setTold] = useState("");
  useEffect(() => {
    void fetch("/api/report")
      .then(async (r) => (r.ok ? set(((await r.json()) as { reports: Report[] }).reports) : setTold("Only those who look after the site can read this. Sign in first.")))
      .catch(() => setTold("There is no connection."));
  }, []);
  const done = async (id: string) => {
    const r = await fetch(`/api/report?id=${id}`, { method: "PATCH" }).catch(() => null);
    if (r?.ok) set((all) => all!.filter((x) => x.id !== id));
    else setTold("That did not work. Try again.");
  };
  return (
    <>
      <p role="status">{told}</p>
      {reports && !reports.length && <p>Nothing is open.</p>}
      {reports?.map((r) => (
        <article key={r.id} className="report">
          <p>
            <time className="quiet">{new Date(r.sent).toLocaleDateString("en-GB", { day: "numeric", month: "long" })}</time>{" "}
            <Link href={r.page} prefetch={false}>
              {r.page}
            </Link>
          </p>
          {r.quote && <blockquote>{r.quote}</blockquote>}
          <p style={{ whiteSpace: "pre-wrap" }}>{r.said}</p>
          <p className="acts">
            <button type="button" className="btn" onClick={() => void done(r.id)}>
              Dealt with
            </button>
          </p>
        </article>
      ))}
    </>
  );
}
