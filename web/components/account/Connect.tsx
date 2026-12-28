"use client";

import Link from "next/link";
import { useCallback, useEffect, useRef, useState } from "react";
import type { Assistant } from "../../lib/account/assistants";
import { reader } from "../../lib/study/store";
import { SignIn } from "./Account";

type Told = { on: boolean; address?: string; assistants?: Assistant[]; name?: string | null };
const look = async (client = ""): Promise<Told> => {
  const r = await fetch(`/api/connector${client && `?client=${encodeURIComponent(client)}`}`);
  if (!r.ok) throw new Error(String(r.status));
  return (await r.json()) as Told;
};
const OVER = "This request has run out. Go back to your assistant and connect again.";
const LATER = "That did not work. Try again in a moment.";
/** Leads on to where Neon says; otherwise says in words why not. */
async function send(body: object): Promise<string | null> {
  const r = await fetch("/api/connector", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body) }).catch(() => null);
  const { url, why } = ((await r?.json().catch(() => null)) ?? {}) as { url?: string; why?: string };
  if (url) return (location.assign(url), null);
  return why === "over" ? OVER : why === "signin" ? "Sign in again first." : LATER;
}
const day = (t: string) => new Date(t).toLocaleDateString("en-GB", { day: "numeric", month: "long" });

/** What an assistant is given. Whoever changes lib/mcp/study.ts changes this too. */
function Sees() {
  return (
    <>
      <p>It will be able to see:</p>
      <ul>
        <li>your answers to exercises, and when you last worked here</li>
        <li>what Archē proposes to you next, and when questions come back</li>
        <li>your aim, and what you seem to know</li>
        <li>the last things you wrote, in your own words</li>
        <li>what reviews said about your answers</li>
      </ul>
      <p>It cannot change or delete anything, and it is not given your name or email address. What it sees goes to the company behind the assistant, under that company’s terms. You can end this at any time in your account.</p>
    </>
  );
}

/** Where a reader lands from their assistant, to sign in. Without a request it says how to connect. */
export function Connect() {
  const [state, set] = useState<"wait" | "signin" | "how" | "off">("wait");
  const [address, setAddress] = useState("");
  const [told, setTold] = useState("");
  const on = useCallback(async () => setTold((await send({ query: location.search.slice(1) })) ?? ""), []);
  useEffect(() => {
    look().then(
      (t) => {
        if (!t.on) return set("off");
        setAddress(t.address!);
        if (!new URLSearchParams(location.search).has("client_id")) return set("how");
        if (!reader) return set("signin");
        void on();
      },
      () => setTold(LATER),
    );
  }, [on]);
  return (
    <div className="account">
      {state === "off" && <p>Assistants cannot be connected yet.</p>}
      {state === "signin" && !told && (
        <>
          <p>An assistant wants to see your study on Archē. Sign in first. Then you are asked whether you allow it.</p>
          <SignIn done={() => (set("wait"), void on())} />
        </>
      )}
      {state === "how" && (
        <>
          <p>An assistant such as Claude can look things up in Archē for you, and, if you allow it, see your study. Then you can ask it to find time for a reading in your calendar, or to remind you when a question comes back.</p>
          <p>Add a connector in its settings, with this address:</p>
          <p>
            <code>{address}</code>
          </p>
          <p>The library needs no account. The first time you ask about your own study, the assistant leads you here to sign in.</p>
          <Assistants here />
        </>
      )}
      <p role="status">{told}</p>
    </div>
  );
}

/** Whether the reader allows it. */
export function Allow() {
  const [name, setName] = useState<string | null>(null);
  const [to, setTo] = useState<{ host: string; here: boolean } | null>(null);
  const [busy, setBusy] = useState(false);
  const [told, setTold] = useState("");
  const [over, setOver] = useState(false);
  const query = useRef("");
  useEffect(() => {
    query.current = location.search.slice(1);
    const asked = new URLSearchParams(query.current);
    const back = asked.get("redirect_uri") ?? "";
    if (!asked.has("client_id") || !URL.canParse(back)) return (setTold(OVER), setOver(true));
    const { host, hostname, protocol } = new URL(back);
    setTo({ host: host || protocol, here: ["localhost", "127.0.0.1", "[::1]"].includes(hostname) });
    look(asked.get("client_id")!).then((t) => setName(t.name ?? null), () => {});
  }, []);
  const answer = async (accept: boolean) => {
    setBusy(true);
    const why = await send({ query: query.current, accept });
    if (!why) return;
    setBusy(false);
    setTold(why);
    setOver(why === OVER);
  };
  return (
    <div className="account">
      {to && !over && (
        <>
          <p>
            {name ? <>An assistant that calls itself <strong>{name}</strong></> : "An assistant"} wants to see your study on Archē.{reader && <> You are signed in as <strong>{reader.email}</strong>.</>}
          </p>
          <Sees />
          <p>
            {to.here ? "The answer goes to a program on this device. Allow it only if you have just started it yourself." : <>The answer goes to <strong>{to.host}</strong>. Allow it only if you came here from there.</>}
          </p>
          <p className="acts">
            <button type="button" className="btn btn--primary" disabled={busy} onClick={() => void answer(true)}>
              Allow
            </button>
            <button type="button" className="btn" disabled={busy} onClick={() => void answer(false)}>
              Do not allow
            </button>
          </p>
        </>
      )}
      <p role="status">{told}</p>
    </div>
  );
}

/** Those that were let in, in the account. */
export function Assistants({ here = false }: { here?: boolean }) {
  const [all, set] = useState<Told | null>(null);
  const [told, setTold] = useState("");
  useEffect(() => void look().then(set, () => {}), []);
  if (!all?.on || !reader || (here && !all.assistants!.length && !told)) return null;
  const end = async (client: string) => {
    const r = await fetch(`/api/connector?client=${encodeURIComponent(client)}`, { method: "DELETE" }).catch(() => null);
    setTold(r?.ok ? "It can no longer see your study. To let it in again, remove Archē there and add it anew." : LATER);
    if (r?.ok) set((x) => x && { ...x, assistants: x.assistants!.filter((a) => a.client !== client) });
  };
  return (
    <section>
      <h2 className="t-h2">Assistants that see your study</h2>
      {all.assistants!.length ? (
        <ul className="rows">
          {all.assistants!.map((a) => (
            <li key={a.client}>
              {a.name}{" "}
              <span className="tag">
                since {day(a.since)}, {a.seen ? `last looked on ${day(a.seen)}` : "has not looked yet"}
              </span>{" "}
              <button type="button" className="rows__let" aria-label={`End the access of ${a.name}`} onClick={() => void end(a.client)}>
                End its access
              </button>
            </li>
          ))}
        </ul>
      ) : (
        <p>
          None.{!here && <> <Link href="/connect">How to connect one</Link>.</>}
        </p>
      )}
      <p role="status">{told}</p>
    </section>
  );
}
