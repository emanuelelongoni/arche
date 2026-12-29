"use client";

import Link from "next/link";
import { usePathname } from "next/navigation";
import { useEffect, useRef, useState, useSyncExternalStore } from "react";
import type { TextLink } from "../../app/way/resume";
import { said, say } from "../../lib/study/next";
import { useJourney, watchProgress } from "./useJourney";
import styles from "./ReadingBar.module.css";

function Neighbour({ text, back = false }: { text: TextLink; back?: boolean }) {
  const word = back ? "Previous" : "Next";
  const label = `${text.kind} · ${text.title}`;
  const caption = <span className={styles.caption}>{word}<small>{label}</small></span>;
  return (
    <Link data-leave="" prefetch={false} className={styles.turn} href={text.href} aria-label={`${word} in your journey, ${label}`} title={label}>
      {!back && caption}
      <svg width="22" height="22" viewBox="0 0 24 24" aria-hidden="true">
        <path d={back ? "M20 12H4m7-7-7 7 7 7" : "M4 12h16m-7-7 7 7-7 7"} />
      </svg>
      {back && caption}
    </Link>
  );
}

/** Leave the text alone on the way down. Show the controls on a deliberate
 * upward scroll and from the last paragraph onwards, before related links. */
function useReadingEnd(path: string) {
  const end = useRef<HTMLDivElement>(null);
  const [shown, show] = useState(false);
  useEffect(() => {
    let edge = scrollY;
    let up = false;
    let frame = 0;
    const measure = () => {
      frame = 0;
      const y = Math.max(0, Math.min(scrollY, document.documentElement.scrollHeight - innerHeight));
      if (Math.abs(y - edge) >= 16) up = y < edge;
      edge = up ? Math.min(edge, y) : Math.max(edge, y);
      const bottom = document.documentElement.scrollHeight - y - innerHeight < 72;
      show(up || bottom || (end.current?.getBoundingClientRect().top ?? Infinity) < innerHeight - 24);
    };
    const soon = () => (frame ||= requestAnimationFrame(measure));
    const observer = new ResizeObserver(soon);
    observer.observe(document.body);
    measure();
    addEventListener("scroll", soon, { passive: true });
    addEventListener("resize", soon);
    return () => {
      cancelAnimationFrame(frame);
      observer.disconnect();
      removeEventListener("scroll", soon);
      removeEventListener("resize", soon);
    };
  }, [path]);
  return { end, shown };
}

export function ReadingBar({ text, subject, onlyStep = false }: { text?: string; subject?: string; onlyStep?: boolean }) {
  const path = usePathname();
  const { end, shown } = useReadingEnd(path);
  const plan = useJourney(path);
  const saved = plan && typeof plan === "object" ? plan : null;
  const step = saved?.step;
  // Overviews have their own mark. Reading one is not a claim about all its children.
  const id = step?.id ?? text ?? "page:" + path;
  const tree = step?.subject ?? subject;
  const complete = useSyncExternalStore(watchProgress, () => {
    const s = said();
    const mark = s.says[id];
    return !!mark?.has && (!tree || mark.at >= (s.fresh?.[tree] ?? 0));
  }, () => false);
  const toggle = () => {
    say((s) => {
      s.says[id] = { has: !complete, at: Date.now() };
    });
  };
  // A reference sheet borrows the server-rendered main element of a text.
  // Its controls belong to the full page only.
  if (onlyStep && !step) return null;
  if (plan === "loading") return <div ref={end} />;
  return (
    <>
      {step?.aim && (
        <div className={styles.recall}>
          <em>Before you move on</em>
          <p>Without looking back, can you <span dangerouslySetInnerHTML={{ __html: step.aim }} />?</p>
        </div>
      )}
      <div ref={end} />
      {step && (step.previous || step.next) && (
        <div className={styles.neighbours} data-study="">
          {step.previous && <Link data-leave="" prefetch={false} href={step.previous.href}><small>Previous · {step.previous.kind}</small>{step.previous.title}</Link>}
          {step.next && <Link data-leave="" prefetch={false} href={step.next.href}><small>Next · {step.next.kind}</small>{step.next.title}</Link>}
        </div>
      )}
      <nav className={styles.bar} data-shown={shown} data-study="" aria-label="Reading controls">
        {saved && (
          <a className={styles.path} href="/way#journey" title="Your journey"
            aria-label={step ? `Your journey, step ${step.number} of ${step.total}` : "Your journey"}>
            <svg width="23" height="23" viewBox="0 0 24 24" aria-hidden="true">
              <path d="M12 21V8m0 9c0-5-7-3-7-8m7 6c0-5 7-3 7-8" />
              <circle cx="12" cy="5" r="2" /><circle cx="5" cy="7" r="2" /><circle cx="19" cy="5" r="2" />
            </svg>
            <span>
              <em>{saved.goals.length === 1 ? <span dangerouslySetInnerHTML={{ __html: saved.goals[0].title }} /> : "Your journeys"}</em>
              {step && <small>{step.number} of {step.total}</small>}
            </span>
          </a>
        )}
        {step?.previous && <Neighbour text={step.previous} back />}
        <button type="button" onClick={toggle} aria-pressed={complete} aria-label="Mark complete" title={complete ? "Mark incomplete" : "Mark complete"}>
          <svg width="20" height="20" viewBox="0 0 24 24" aria-hidden="true"><path d="m5 12 4 4L19 6" /></svg>
          <span>{complete ? "Completed" : <><span className={styles.prefix}>Mark </span>complete</>}</span>
        </button>
        {step?.next && <Neighbour text={step.next} />}
      </nav>
    </>
  );
}

/** A family, a chapter in the catalogue or another place outside the text
 * routes gets controls only when explicitly added from Search. */
export function OtherStep() {
  const path = usePathname();
  const here = useSyncExternalStore(watchProgress, () => {
    if (path === "/library" || /^\/(?:read|atom|inquiry|treatise|subject|arc|atlas|guide)\//.test(path)) return false;
    const s = said();
    return !!s.goal && !!(s.places?.[path] || s.places?.[path + location.hash]);
  }, () => false);
  return here ? <ReadingBar onlyStep /> : null;
}
