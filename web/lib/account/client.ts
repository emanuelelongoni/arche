"use client";
// Signing in with a code sent by email, and signing out. Neon keeps the accounts and sends the codes.
import { become, empty, owes, reader, type Reader } from "../study/store";
import { sync } from "./sync";

/** What went wrong, in words for the reader. */
export class Refused extends Error {}
const said: Record<string, string> = {
  INVALID_EMAIL: "That is not an email address.",
  INVALID_OTP: "That code is not right. Check it, or ask for a new one.",
  OTP_EXPIRED: "That code has run out. Ask for a new one.",
  TOO_MANY_ATTEMPTS: "That was tried too often. Ask for a new code.",
};

async function call(path: string, body: object) {
  let r: Response;
  try {
    r = await fetch(`/api/auth/${path}`, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body) });
  } catch {
    throw new Refused("There is no connection. Try again when there is.");
  }
  if (r.ok) return;
  const { code = "" } = (await r.json().catch(() => ({}))) as { code?: string };
  throw new Refused(said[code] ?? (r.status === 429 ? "That was asked for too often. Wait a minute and try again." : `Signing in does not work at the moment (${code || r.status}). Try again later.`));
}

export const sendCode = (email: string) => call("email-otp/send-verification-otp", { email, type: "sign-in" });

export async function enterCode(email: string, otp: string) {
  await call("sign-in/email-otp", { email, otp });
  const { reader: r } = (await fetch("/api/account").then((x) => x.json())) as { reader?: Reader | null };
  if (!r) throw new Refused("The code was right, but this browser did not keep you signed in. Does it refuse cookies?");
  // Whether this is an editor is asked anew (lib/editorialClient.ts), since a sign-in that ran out was answered with no.
  try {
    localStorage.removeItem(`arche-editor.${r.id}`);
  } catch {}
  await become(r);
}

/** Sends what is left, signs out, and takes away here what is safe in the account. Without `anyway` it stops when something could not be sent. */
export async function signOut(anyway = false): Promise<boolean> {
  await sync();
  const left = await owes();
  if (left && !anyway) return false;
  await call("sign-out", {}).catch((e: unknown) => {
    if (!anyway) throw e;
  });
  await become(null, !left);
  return true;
}

export async function deleteAll() {
  const r = await fetch(`/api/papers?reader=${encodeURIComponent(reader!.id)}`, { method: "DELETE" }).catch(() => null);
  if (!r?.ok) throw new Refused(r?.status === 401 || r?.status === 409 ? "Sign in again first." : "It could not be deleted now. Nothing has changed. Try again when there is a connection.");
  await empty();
}

/** Deletes the account with all that is in it, and what this browser holds of it. */
export async function deleteAccount() {
  const r = await fetch(`/api/account?reader=${encodeURIComponent(reader!.id)}`, { method: "DELETE" }).catch(() => null);
  if (!r?.ok) throw new Refused(r?.status === 401 || r?.status === 409 ? "Sign in again first." : "The account could not be deleted completely. Try again when there is a connection.");
  await call("sign-out", {}).catch(() => {});
  await become(null, true);
}
