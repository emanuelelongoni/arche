// Neon's sign-in for assistants, while testing: the same provider that Neon runs, Better Auth's, on tables in memory. Neon's own
// settings of it are not known in detail, so this says how our pages and Better Auth fit, not that Neon is set up as here.
import { createHmac } from "node:crypto";
import { oauthProvider } from "@better-auth/oauth-provider";
import { betterAuth } from "better-auth";
import { memoryAdapter } from "better-auth/adapters/memory";
import { jwt } from "better-auth/plugins";

const SECRET = "a secret of the stand-in for Neon, only for tests";
const SCOPES = ["openid", "profile", "email", "offline_access"];

export function provider(neon, site) {
  const db = Object.fromEntries(["user", "session", "account", "verification", "jwks", "oauthClient", "oauthResource", "oauthClientResource", "oauthAccessToken", "oauthRefreshToken", "oauthConsent", "oauthClientAssertion"].map((t) => [t, []]));
  const auth = betterAuth({
    baseURL: neon,
    basePath: "/auth",
    secret: SECRET,
    database: memoryAdapter(db),
    trustedOrigins: [site],
    rateLimit: { enabled: false },
    telemetry: { enabled: false },
    plugins: [
      jwt({ jwks: { keyPairConfig: { alg: "EdDSA", crv: "Ed25519" } }, disableSettingJwtHeader: true }),
      oauthProvider({ loginPage: `${site}/connect`, consentPage: `${site}/connect/allow`, scopes: SCOPES, resources: [{ identifier: `${site}/mcp` }], enforcePerClientResources: false, allowDynamicClientRegistration: true, allowUnauthenticatedClientRegistration: true, silenceWarnings: { oauthAuthServerConfig: true, openidConfig: true } }),
    ],
  });
  return {
    db,
    signedIn({ user, session }) {
      const date = (x) => Object.fromEntries(Object.entries(x).map(([k, v]) => [k, k.endsWith("At") ? new Date(v) : v]));
      if (!db.user.some((u) => u.id === user.id)) db.user.push(date(user));
      db.session.push(date(session));
    },
    gone(id) {
      for (const [name, rows] of Object.entries(db)) db[name] = rows.filter((r) => (name === "user" ? r.id : r.userId) !== id);
    },
    /** `token`: the session, only when our server asks. A browser at Neon's own address is not signed in there. */
    async ask(q, url, raw, token) {
      const headers = new Headers(Object.entries(q.headers).filter(([k]) => !["host", "cookie", "content-length", "connection", "transfer-encoding"].includes(k)));
      if (token) headers.set("cookie", `better-auth.session_token=${encodeURIComponent(`${token}.${createHmac("sha256", SECRET).update(token).digest("base64")}`)}`);
      const r = await auth.handler(new Request(new URL(url.pathname + url.search, neon), { method: q.method, headers, body: raw.length ? raw : undefined, redirect: "manual" }));
      return [r.status, await r.text(), Object.fromEntries(r.headers)];
    },
  };
}
