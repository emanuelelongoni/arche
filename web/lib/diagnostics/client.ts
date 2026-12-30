// Opt in only on a loopback host, before hydration. Nothing in a URL can enable this.
export const loopback = () => typeof window !== "undefined" && ["localhost", "127.0.0.1", "[::1]"].includes(location.hostname);

let mounted: (() => void) | undefined;
export const onMount = () => { try { mounted?.(); } catch {} };

export function arm() {
  try {
    if (!loopback() || sessionStorage.getItem("arche:diagnostics") !== "local") return;
    // Keep only counts while the optional chunk arrives. Do not retain events or delay hydration.
    const early = { javascript: 0, rejection: 0, hydrated: false };
    const stop = new AbortController();
    mounted = () => { early.hydrated = true; };
    addEventListener("error", () => early.javascript++, { signal: stop.signal });
    addEventListener("unhandledrejection", () => early.rejection++, { signal: stop.signal });
    void import("./browser").then(({ watch }) => {
      stop.abort();
      mounted = watch(early);
    }).catch(() => { stop.abort(); mounted = undefined; });
  } catch { /* Storage or the observer itself may be unavailable. */ }
}
