"use client";

import { useEffect, useId, useRef, useState } from "react";
import { usePathname } from "next/navigation";
import { useHasGoal, useJourney } from "./useJourney";

function PathPreview() {
  const value = useJourney();
  const saved = value && typeof value === "object" ? value : null;
  const host = useRef<HTMLDivElement>(null);
  const path = usePathname();
  useEffect(() => {
    const node = host.current;
    if (!saved || !node) return;
    const controller = new AbortController();
    void saved.mountTree(node, controller.signal).catch(() => {
      if (!controller.signal.aborted) node.textContent = "Open your journey to see the tree.";
    });
    return () => controller.abort();
  }, [saved, path]);
  return (
    <>
      <div className="profile__links">
        <a href="/way#journey">Your journey <span aria-hidden="true">→</span></a>
        <a href="/account">Your account</a>
      </div>
      {saved && (
        <>
          <div className="profile__goals">
            {saved.goals.map((goal, i) => (
              <div key={i}>
                <em dangerouslySetInnerHTML={{ __html: goal.title }} />
                {goal.rest ? <small>Resting</small> : goal.total ? <small>{goal.done} of {goal.total}</small> : null}
              </div>
            ))}
          </div>
          <div ref={host} className="profile__tree" role="group" aria-label="Journey tree">Drawing your journey…</div>
        </>
      )}
    </>
  );
}

/** Without a path, go straight to the account. Otherwise let the reader see
 * their progress and return to the tree without losing their place first. */
export function AccountAccess({ slot }: { slot?: string }) {
  const hasGoal = useHasGoal();
  const [open, setOpen] = useState(false);
  const control = useRef<HTMLButtonElement>(null);
  const box = useRef<HTMLDivElement>(null);
  const id = useId();
  useEffect(() => {
    if (!open) return;
    const away = (event: Event) => {
      if (!box.current || !event.composedPath().includes(box.current)) setOpen(false);
    };
    const close = (e: KeyboardEvent) => {
      if (e.key !== "Escape") return;
      e.preventDefault();
      setOpen(false);
      control.current?.focus();
    };
    document.addEventListener("pointerdown", away);
    document.addEventListener("focusin", away);
    document.addEventListener("keydown", close);
    return () => {
      document.removeEventListener("pointerdown", away);
      document.removeEventListener("focusin", away);
      document.removeEventListener("keydown", close);
    };
  }, [open]);
  const icon = (
    <svg aria-hidden="true" width="26" height="26" viewBox="0 0 28 28" fill="none" stroke="currentColor" strokeWidth="1.8" strokeLinecap="round">
      <circle cx="14" cy="14" r="12" />
      <circle cx="14" cy="10.5" r="4" />
      <path d="M5.5 22.4c1.2-3.4 4.4-5.3 8.5-5.3s7.3 1.9 8.5 5.3" />
    </svg>
  );
  return (
    <div slot={slot} className="profile" ref={box}>
      {hasGoal ? (
        <button ref={control} type="button" className="top__account" aria-label="Your journey and account"
          title="Your journey and account" aria-expanded={open} aria-controls={open ? id : undefined} onClick={() => setOpen(!open)}>
          {icon}
        </button>
      ) : (
        <a href="/account" className="top__account" aria-label="Your account" title="Your account">{icon}</a>
      )}
      {open && hasGoal && (
        <nav id={id} className="profile__panel" aria-label="Journey and account" onClick={(event) => {
          if (event.nativeEvent.composedPath().some((el) => el instanceof HTMLAnchorElement)) setOpen(false);
        }}>
          <PathPreview />
        </nav>
      )}
    </div>
  );
}

/** The account page is also a way back after signing in on another device. */
export function AccountJourney() {
  return useHasGoal() ? <p><a href="/way#journey">Your journey</a></p> : null;
}
