// An error as it may leave a reader's browser: which kind, and where in our own code. Never its message, which can
// quote what the reader wrote, and nothing about errors of others, such as the browser's extensions.
const KINDS = ["TypeError", "ReferenceError", "RangeError", "SyntaxError", "ChunkLoadError", "QuotaExceededError", "InvalidStateError", "NotFoundError", "DataError", "SecurityError", "NotAllowedError", "NetworkError", "TimeoutError", "ParseError", "Error"];

export interface Failed {
  what: string;
  /** The file, line and column that the browser ran. `node scripts/live.mjs where <this>` says which line of ours that is. */
  where: string;
}

export function failed(thrown: unknown, origin: string): Failed | null {
  try {
    const { name, message, stack } = thrown as { name?: unknown; message?: unknown; stack?: unknown };
    if (typeof stack !== "string" || name === "AbortError") return null;
    // Chrome writes the message above the places, and a message can name a place of its own.
    const said = typeof message === "string" && message ? stack.indexOf(message) : -1;
    const below = said < 0 ? stack : stack.slice(said + (message as string).length);
    const places = /^[ \t]+at /m.test(stack) ? (below.match(/^[ \t]+at .*$/gm) ?? []).join("\n") : stack.startsWith(`${String(name)}: `) ? below : stack;
    // The first place decides: an extension can also call what is ours, and be called by it.
    const at = /(?:[a-z][a-z-]*:\/\/|user-script:)[^\s()]*/i.exec(places)?.[0];
    if (!at?.startsWith(`${origin}/`)) return null;
    const file = /^\/_next\/static\/((?:[\w~.-]+\/)*[\w~.-]+\.js)(?:\?[^\s:]*)?(:\d+:\d+)$/.exec(at.slice(origin.length));
    const react = typeof message === "string" ? /^Minified React error #(\d{1,4});/.exec(message)?.[1] : undefined;
    return { what: react ? `React ${react}` : KINDS.includes(name as string) ? (name as string) : "other", where: file ? file[1] + file[2] : "in the page" };
  } catch {
    // What was thrown can itself throw when it is looked at.
    return null;
  }
}
