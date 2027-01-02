"use client";

import { useEffect, useRef, useState } from "react";
import { draw } from "../inquiry";

/** Something to work with in an inquiry. It is drawn by plain scripts in library/inquiries. */
export function Piece({ inquiry, name, said }: { inquiry: string; name: string; said?: string }) {
  const host = useRef<HTMLDivElement>(null);
  const [failed, setFailed] = useState(false);
  useEffect(() => {
    draw(host.current!, inquiry, name).catch(() => setFailed(true));
  }, [inquiry, name]);
  return (
    <>
      <div ref={host} className="inq__piece light-day" data-piece={name} data-said={said || undefined} />
      {failed && <p className="inq__failed">Something to work with belongs here and could not be fetched. Load the page again to try once more.</p>}
      <noscript>
        <p className="inq__failed">Something to work with belongs here. It needs JavaScript.</p>
      </noscript>
    </>
  );
}
