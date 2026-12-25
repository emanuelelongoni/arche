"use client";

import Link from "next/link";
import { useEffect, useState } from "react";
import { useSync, type State } from "../../lib/account/sync";
import { before, moveIn, reader, type Paper } from "../../lib/study/store";

const WORDS: Record<State, string> = {
  start: "Looking for what you wrote elsewhere …",
  same: "Everything here is in your account.",
  ahead: "Sending what you wrote …",
  away: "Your account cannot be reached now. What you write is kept here and sent later.",
  signin: "You were signed out. What you write is kept here until you sign in again.",
  full: "Your account is full. What you write now is kept in this browser only.",
  old: "This page is older than the site. Load it again to go on sending what you write.",
  bad: "Something written here could not be stored in your account. It is kept in this browser only, so download a copy.",
};

/** How what is here stands to what is in the account. */
export function Standing({ link = false }: { link?: boolean }) {
  const state = useSync();
  if (!reader)
    return (
      <p className="standing">
        This is kept in this browser only. <Link href="/account">Sign in</Link> to have it on all your devices.
      </p>
    );
  return (
    <p className="standing" data-state={state}>
      <span role="status">{WORDS[state]}</span> {link && <Link href="/account">{state === "signin" ? "Sign in" : "Your account"}</Link>}
    </p>
  );
}

const count = (n: number, one: string, many: string) => (n ? [`${n} ${n === 1 ? one : many}`] : []);
function listOf(papers: Paper[]) {
  const n = (kind: string) => papers.filter((p) => p.id.startsWith(kind)).length;
  const parts = [
    ...count(n("page:"), "page you wrote on", "pages you wrote on"),
    ...count(n("board:"), "whiteboard", "whiteboards"),
    ...count(n("answer:"), "answer", "answers"),
    ...count(n("kept:"), "kept place", "kept places"),
    ...(n("done:") ? ["your answers to exercises"] : []),
    ...(n("set:") ? ["how you set up the front page"] : []),
  ];
  return parts.length > 1 ? `${parts.slice(0, -1).join(", ")} and ${parts.at(-1)}` : parts.join("");
}

/** What was written here before signing in is offered to the account, and stays where it is until its reader says so. */
export function Before() {
  const [papers, set] = useState<Paper[]>([]);
  const [told, setTold] = useState("");
  useEffect(() => void before().then(set, () => {}), []);
  const move = async () => {
    try {
      await moveIn(papers);
      set([]);
      setTold("It is in your account now.");
    } catch {
      setTold("It could not be moved. Nothing has changed.");
    }
  };
  if (!papers.length) return told ? <p role="status">{told}</p> : null;
  return (
    <section className="before">
      <h2 className="t-h2">From before you signed in</h2>
      <p>This browser also holds {listOf(papers)}, made while nobody was signed in. If that was you, move it into your account.</p>
      <p className="acts">
        <button type="button" className="btn btn--primary" onClick={() => void move()}>
          Move it into my account
        </button>
      </p>
      <p role="status">{told}</p>
    </section>
  );
}
