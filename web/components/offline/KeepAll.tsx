"use client";

import { useEffect, useState } from "react";
import { everything } from "../study/parts";
import { filesHere, letters } from "./Keeper";

/** Has several pages kept at once, for a journey. */
export function KeepAll({ paths }: { paths: string[] }) {
  const [can, setCan] = useState(false);
  const [told, setTold] = useState("");
  useEffect(() => setCan("serviceWorker" in navigator && process.env.NODE_ENV === "production"), []);
  useEffect(() => {
    if (!can) return;
    const hear = (e: MessageEvent) => {
      const { kept, of, failed } = (e.data ?? {}) as { kept?: number; of?: number; failed?: number };
      if (!kept || of !== paths.length) return;
      if (kept < of) setTold(`${kept} of ${of} …`);
      else setTold(failed ? `${failed} of ${of} could not be fetched. Try again with a better connection.` : "They are on this device now, and open without a connection.");
    };
    navigator.serviceWorker.addEventListener("message", hear);
    return () => navigator.serviceWorker.removeEventListener("message", hear);
  }, [can, paths.length]);
  if (!can || paths.length < 2) return null;
  return (
    <p className="acts keepall">
      <button
        type="button"
        className="btn"
        onClick={() => {
          setTold("Fetching …");
          // For writing on them too.
          void everything().then(() => navigator.serviceWorker.ready.then((r) => r.active?.postMessage({ keep: paths, files: [...filesHere(), ...letters()] })));
        }}
      >
        Keep these readings on this device
      </button>
      <span role="status">{told}</span>
    </p>
  );
}
