"use client";

import Link from "next/link";
import { usePathname } from "next/navigation";
import { useEffect, useId, useRef, useState, type FormEvent } from "react";
import "./foot.css";

/** The pages that hold mathematics, and those about the site itself. */
const HOLDS = /^\/(read|guide|atom|inquiry|drill|family|library|plan)\//;
const ABOUT = /^\/(about|account|privacy)$/;

/** What was selected on the page, in one line. A press on the button would clear it, so it is remembered as it is made. */
function useSelected() {
  const last = useRef("");
  useEffect(() => {
    const look = () => {
      const s = getSelection();
      if (s && !s.isCollapsed && s.anchorNode?.parentElement?.closest("main")) last.current = s.toString().replace(/\s+/g, " ").trim().slice(0, 1000);
    };
    document.addEventListener("selectionchange", look);
    return () => document.removeEventListener("selectionchange", look);
  }, []);
  return last;
}

function Mistake({ page }: { page: string }) {
  const [open, setOpen] = useState(false);
  const [quote, setQuote] = useState("");
  const [said, setSaid] = useState("");
  const [told, setTold] = useState("");
  const [busy, setBusy] = useState(false);
  const selected = useSelected();
  const id = useId();
  const send = async (e: FormEvent) => {
    e.preventDefault();
    setBusy(true);
    setTold("");
    const r = await fetch("/api/report", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ page, quote, said }) }).catch(() => null);
    setBusy(false);
    if (r?.ok) {
      setOpen(false);
      setSaid("");
      selected.current = "";
      setTold("Thank you. It has arrived and will be looked at.");
    } else setTold(r?.status === 429 ? "That is a lot for one day. Try again tomorrow." : "It could not be sent now. What you wrote is still here, so try again later.");
  };
  return (
    <>
      {open ? (
        <form className="mistake" onSubmit={(e) => void send(e)}>
          {quote && (
            <p>
              About <q>{quote}</q>{" "}
              <button type="button" className="foot__plain" onClick={() => setQuote("")}>
                About the page as a whole
              </button>
            </p>
          )}
          <label htmlFor={id}>What is wrong?</label>
          <textarea id={id} className="input" rows={4} maxLength={4000} required autoFocus value={said} onChange={(e) => setSaid(e.target.value)} />
          <p className="quiet">Your name is not sent with it. If you want an answer, say how to reach you.</p>
          <p className="acts">
            <button className="btn btn--primary" disabled={busy}>
              Send
            </button>
            <button type="button" className="btn" onClick={() => (setOpen(false), setTold(""))}>
              Cancel
            </button>
          </p>
        </form>
      ) : (
        <button type="button" className="foot__plain" onClick={() => (setQuote(selected.current), setTold(""), setOpen(true))}>
          Report a mistake
        </button>
      )}
      <span role="status">{told}</span>
    </>
  );
}

/** Under every page that is read: a word to us, and who we are. */
export function Foot() {
  const path = usePathname();
  if (!HOLDS.test(path) && !ABOUT.test(path)) return null;
  return (
    <footer className="foot">
      <Mistake key={path} page={path} />
      <nav aria-label="About the site">
        {HOLDS.test(path) && path !== "/guide/reading-a-proof" && (
          <Link href="/guide/reading-a-proof" prefetch={false}>
            How to read a proof
          </Link>
        )}
        {HOLDS.test(path) && (
          <Link href="/techniques" prefetch={false}>
            What to try in a proof
          </Link>
        )}
        <Link href="/about" prefetch={false}>
          What Archē is
        </Link>
        <Link href="/privacy" prefetch={false}>
          Privacy
        </Link>
      </nav>
    </footer>
  );
}
