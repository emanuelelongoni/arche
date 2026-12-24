"use client";

import { useId, useRef, useState, type MouseEvent, type KeyboardEvent } from "react";
import { asTex, isRight, type CheckView } from "../lib/check";
import { keep, type Result } from "../lib/study/drilled";
import { Html } from "./Html";

/**
 * A check. The form arrives as HTML with its mathematics already set; this only reads it and marks
 * it, so nothing about the answer is asked of a server. In a pile of drills it is `plain`, without a
 * frame and a number of its own, and tells how the first try went.
 */
export function Check({ check, plain, onDone }: { check: CheckView; plain?: boolean; onDone?: (r: Result) => void }) {
  const form = useRef<HTMLDivElement>(null);
  const [verdict, setVerdict] = useState<Result | null>(null);
  const name = useId();
  const { key } = check;

  const mark = () => {
    const box = form.current;
    if (!box || !key) return;
    const value = (k: string) => box.querySelector<HTMLInputElement | HTMLSelectElement>(`[data-k="${k}"]`)?.value ?? "";
    const picked =
      key.form === "locate"
        ? [...box.querySelectorAll<HTMLElement>('[data-step][aria-pressed="true"]')].map((e) => e.dataset.step ?? "")
        : [...box.querySelectorAll<HTMLInputElement>("input:checked")].map((e) => e.value);
    const v = isRight(key, value, picked) ? "right" : "wrong";
    // Only the first try says something about the reader.
    if (!verdict && !plain) keep((k) => k.log.push({ drill: check.id, result: v, given: null, at: Date.now() }));
    setVerdict(v);
    onDone?.(v);
  };

  const preview = async () => {
    const input = form.current?.querySelector<HTMLInputElement>(".expr");
    const out = form.current?.querySelector(".preview");
    if (!input || !out) return;
    const { default: katex } = await import("katex");
    out.innerHTML = input.value.trim() ? katex.renderToString(asTex(input.value), { throwOnError: false, strict: "ignore" }) : "";
  };

  const press = (e: MouseEvent | KeyboardEvent) => {
    const at = e.target as HTMLElement;
    const step = at.closest<HTMLElement>("[data-step]");
    if (step && !at.closest("a")) {
      step.setAttribute("aria-pressed", String(step.getAttribute("aria-pressed") !== "true"));
      e.preventDefault();
      return;
    }
    const symbol = at.closest<HTMLElement>("[data-key]")?.dataset.key;
    const input = form.current?.querySelector<HTMLInputElement>(".expr");
    if (symbol && input && e.type === "click") {
      input.setRangeText(symbol, input.selectionStart ?? input.value.length, input.selectionEnd ?? input.value.length, "end");
      input.focus();
      void preview();
    }
  };

  return (
    <section className={plain ? "check check--plain" : "check"} id={check.id} aria-labelledby={plain ? undefined : name} data-verdict={verdict ?? undefined}>
      {!plain && (
        <span className="atom__kind" id={name}>
          Exercise {check.n}
        </span>
      )}
      <Html className="check__question" html={check.question} />
      <Html
        ref={form}
        className="check__form"
        html={check.form}
        onClick={press}
        onKeyDown={(e) => {
          const at = e.target as HTMLElement;
          if ((e.key === " " || e.key === "Enter") && at.matches("[data-step]")) press(e);
          else if (e.key === "Enter" && at.matches("input:not([type=radio]):not([type=checkbox])")) mark();
        }}
        onInput={(e) => (e.target as HTMLElement).matches(".expr") && void preview()}
      />
      {key && (
        <button type="button" className="btn btn--primary" onClick={mark}>
          Check answer
        </button>
      )}
      {key && plain && !verdict && (
        <button
          type="button"
          className="drill__link"
          onClick={() => {
            setVerdict("helped");
            onDone?.("helped");
          }}
        >
          Show me
        </button>
      )}
      <div aria-live="polite">
        {verdict && (
          <div className="check__answer">
            <p className="check__verdict">
              {verdict === "right" ? <span className="chip-ok">Right</span> : verdict === "wrong" ? <span className="chip-miss">Not right</span> : <span className="drill__shown">The answer</span>}
              {verdict === "wrong" && <span>You may change your answer and check again.</span>}
            </p>
            <Html className="check__why" html={check.explanation} />
          </div>
        )}
      </div>
    </section>
  );
}
