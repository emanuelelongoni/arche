"use client";

import Link from "next/link";
import { useEffect, useState, type FormEvent } from "react";
import { deleteAccount, deleteAll, enterCode, Refused, sendCode, signOut } from "../../lib/account/client";
import { sync, useSync } from "../../lib/account/sync";
import { reader } from "../../lib/study/store";
import { Assistants } from "./Connect";
import { Before, Standing } from "./Standing";

const WAITING = "arche-code";
export const wordsOf = (e: unknown) => (e instanceof Refused ? e.message : "Something went wrong here. Load the page again and try once more.");

/** An address, then the code sent to it. */
export function SignIn({ email: known = "", done }: { email?: string; done: () => void }) {
  const [email, setEmail] = useState(known);
  const [sent, setSent] = useState(false);
  const [code, setCode] = useState("");
  const [busy, setBusy] = useState(false);
  const [told, setTold] = useState("");
  // A tablet may drop this page while its reader looks for the code in their mail.
  useEffect(() => {
    try {
      const w = JSON.parse(sessionStorage.getItem(WAITING) ?? "null") as { email: string; at: number } | null;
      if (w && Date.now() - w.at < 600_000) (setEmail(w.email), setSent(true));
    } catch {}
  }, []);
  const act = async (f: () => Promise<void>) => {
    setBusy(true);
    setTold("");
    try {
      await f();
    } catch (e) {
      setTold(wordsOf(e));
    }
    setBusy(false);
  };
  const send = () =>
    act(async () => {
      await sendCode(email.trim());
      sessionStorage.setItem(WAITING, JSON.stringify({ email: email.trim(), at: Date.now() }));
      setSent(true);
      setCode("");
    });
  const submit = (e: FormEvent) => {
    e.preventDefault();
    if (busy) return;
    if (!sent) return void send();
    void act(async () => {
      await enterCode(email.trim(), code.replace(/\s/g, ""));
      sessionStorage.removeItem(WAITING);
      done();
    });
  };
  return (
    <form className="signin" onSubmit={submit}>
      {sent ? (
        <>
          <label htmlFor="code">The code we sent to {email.trim()}</label>
          <input key="code" id="code" className="input signin__code" inputMode="numeric" autoComplete="one-time-code" autoFocus required value={code} onChange={(e) => setCode(e.target.value)} />
        </>
      ) : (
        <>
          <label htmlFor="email">Your email address</label>
          <input key="email" id="email" className="input" type="email" autoComplete="email" required value={email} onChange={(e) => setEmail(e.target.value)} />
        </>
      )}
      <p className="acts">
        <button className="btn btn--primary" disabled={busy}>
          {sent ? "Sign in" : "Send me a code"}
        </button>
        {sent && (
          <>
            <button type="button" className="btn" disabled={busy} onClick={() => void send()}>
              Send a new code
            </button>
            <button type="button" className="btn" disabled={busy} onClick={() => (sessionStorage.removeItem(WAITING), setSent(false), setTold(""))}>
              Another address
            </button>
          </>
        )}
      </p>
      <p role="status">{told}</p>
    </form>
  );
}

function SignedIn() {
  const state = useSync();
  const [ask, setAsk] = useState<"out" | "delete" | "account" | null>(null);
  const [busy, setBusy] = useState(false);
  const [told, setTold] = useState("");
  const act = async (f: () => Promise<void>) => {
    setBusy(true);
    setTold("");
    try {
      await f();
    } catch (e) {
      setTold(wordsOf(e));
      setAsk(null);
    }
    setBusy(false);
  };
  const out = (anyway: boolean) => act(async () => ((await signOut(anyway)) ? location.reload() : setAsk("out")));
  return (
    <>
      <p>
        You are signed in as <strong>{reader!.email}</strong>.
      </p>
      {state === "signin" && (
        <section>
          <h2 className="t-h2">Sign in again</h2>
          <p>You were signed out after a long time. What you write stays in this browser until you are back.</p>
          <SignIn email={reader!.email} done={() => location.reload()} />
        </section>
      )}
      <Standing />
      <Before />
      <Assistants />
      <section>
        <h2 className="t-h2">Signing out</h2>
        <p>Your work stays in your account and is taken off this browser.</p>
        {ask === "out" ? (
          <>
            <p>Something you wrote here could not be sent to your account yet. If you sign out now it stays in this browser, and is sent when you sign in here again.</p>
            <p className="acts">
              <button type="button" className="btn" disabled={busy} onClick={() => void out(true)}>
                Sign out all the same
              </button>
              <button type="button" className="btn" disabled={busy} onClick={() => setAsk(null)}>
                Stay
              </button>
            </p>
          </>
        ) : (
          <p className="acts">
            <button type="button" className="btn" disabled={busy} onClick={() => void out(false)}>
              Sign out
            </button>
          </p>
        )}
      </section>
      <section>
        <h2 className="t-h2">Taking it with you, or deleting it</h2>
        <p>
          You can download a copy of everything at the foot of <Link href="/desk">your desk</Link>.
        </p>
        {ask === "delete" ? (
          <>
            <p>This deletes every page, whiteboard, answer, review, exercise and kept place in your account, here and on your other devices. It cannot be undone.</p>
            <p className="acts">
              <button
                type="button"
                className="btn"
                disabled={busy}
                onClick={() =>
                  void act(async () => {
                    await deleteAll();
                    location.reload();
                  })
                }
              >
                Delete all of it for good
              </button>
              <button type="button" className="btn" disabled={busy} onClick={() => setAsk(null)}>
                Keep it
              </button>
            </p>
          </>
        ) : (
          <p className="acts">
            <button type="button" className="btn" disabled={busy} onClick={() => setAsk("delete")}>
              Delete everything I have written
            </button>
          </p>
        )}
        {ask === "account" ? (
          <>
            <p>This deletes your account: your email address and everything named above, for good. The nightly copies that protect all accounts against accidents still hold it for 30 days, and nothing is taken from them unless the whole site has to be restored. On another device where you are signed in, what you wrote stays in its browser until you sign out there.</p>
            <p className="acts">
              <button type="button" className="btn" disabled={busy} onClick={() => void act(async () => (await deleteAccount(), location.reload()))}>
                Delete my account for good
              </button>
              <button type="button" className="btn" disabled={busy} onClick={() => setAsk(null)}>
                Keep my account
              </button>
            </p>
          </>
        ) : (
          <p className="acts">
            <button type="button" className="btn" disabled={busy} onClick={() => setAsk("account")}>
              Delete my account
            </button>
          </p>
        )}
        <p role="status">{told}</p>
      </section>
    </>
  );
}

export function Account() {
  const [here, setHere] = useState(false);
  useEffect(() => {
    setHere(true);
    void sync();
  }, []);
  if (!here) return null;
  return (
    <div className="account">
      {reader ? (
        <SignedIn />
      ) : (
        <>
          <p>With an account, what you write on one device is there on the others. Everything can be read without one.</p>
          <SignIn done={() => location.reload()} />
          <p className="quiet">There is no password. Your address is used to sign you in and for nothing else. What you write is stored with your account, and you can take it out or delete it at any time. <Link href="/privacy">More on privacy</Link>.</p>
        </>
      )}
    </div>
  );
}
