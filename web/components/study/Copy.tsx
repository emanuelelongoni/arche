"use client";

import { useRef, useState } from "react";
import { fromFile, toFile } from "../../lib/study/backup";
import { reader, restore, type Paper } from "../../lib/study/store";

async function hand(text: string) {
  const d = new Date();
  const two = (n: number) => String(n).padStart(2, "0");
  const file = new File([text], `arche-${d.getFullYear()}-${two(d.getMonth() + 1)}-${two(d.getDate())}.json`, { type: "application/json" });
  // Opened from the home screen of an iPad there is no list of downloads: the file goes through the share sheet.
  if (matchMedia("(display-mode: standalone)").matches && navigator.canShare?.({ files: [file] })) return navigator.share({ files: [file] });
  const a = document.createElement("a");
  a.href = URL.createObjectURL(file);
  a.download = file.name;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 60_000);
}

/** At the foot of the desk: everything on it as a file, and back. */
export function Copy({ papers }: { papers: Paper[] }) {
  const [told, setTold] = useState("");
  const box = useRef<HTMLInputElement>(null);
  const bring = async (file: File) => {
    setTold("");
    try {
      const read = fromFile(await file.text());
      if ("fault" in read) return setTold(read.fault);
      const n = await restore(read.papers);
      const lost = read.lost ? ` ${read.lost === 1 ? "One part of it was" : `${read.lost} parts of it were`} damaged and left out.` : "";
      setTold((n ? "Your copy is back on this desk." : "Everything in this copy was here already.") + lost);
    } catch {
      setTold("The copy could not be brought back. Nothing here has changed.");
    }
  };
  return (
    <section className="copy">
      <h2 className="t-h2">A copy of your work</h2>
      <p>{reader ? "All of this is in your account. A copy is yours to keep wherever you like." : "The browser may clear what is kept in it only, so download a copy now and then."}</p>
      <p>Bringing a copy back replaces nothing you have written since. What you had taken away since then returns with it.</p>
      <p className="copy__acts">
        <button type="button" className="btn" disabled={!papers.length} onClick={() => void hand(toFile(papers)).catch(() => {})}>
          Download a copy
        </button>
        <button type="button" className="btn" onClick={() => box.current?.click()}>
          Bring back a copy
        </button>
        <input
          ref={box}
          type="file"
          hidden
          accept=".json,application/json"
          aria-label="The file of your copy"
          onChange={(e) => {
            const file = e.target.files?.[0];
            e.target.value = "";
            if (file) void bring(file);
          }}
        />
      </p>
      <p role="status">{told}</p>
    </section>
  );
}
