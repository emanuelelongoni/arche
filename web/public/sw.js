// Lets what was opened once be read again without a connection. README.md, "Without a connection".
// With a connection nothing changes: every page comes from the network, and only what never changes
// under its name (/_next/static) comes from here. What a reader writes is not here but in store.ts.
const PAGES = "arche-pages-1";
const FILES = "arche-files-1";
/** Pages kept, the last opened. A reading takes about 1.3 MB. */
const MOST = 120;
const MOST_FILES = 1500;
/** After this long without an answer the page that was kept is shown, if there is one. */
const PATIENCE = 8000;
/** Always kept. A whiteboard has a page of its own for each id, so one stands in for all, with their name put in. */
const SHELL = "/board/kept-for-all";
const FIRST = ["/offline", "/desk", "/account", SHELL];

const isPage = (r) => r?.ok && !r.redirected && r.headers.get("content-type")?.startsWith("text/html");
const drop = async (name, most, stay = []) => {
  const cache = await caches.open(name);
  const keys = (await cache.keys()).filter((k) => !stay.includes(new URL(k.url).pathname));
  await Promise.all(keys.slice(0, Math.max(0, keys.length - most)).map((k) => cache.delete(k)));
};

/** Puts a page away with its title and the time, and as the newest. */
async function putPage(path, response) {
  const html = await response.text();
  const title = html.match(/<title>([^<]*)<\/title>/)?.[1] ?? path;
  const cache = await caches.open(PAGES);
  await cache.delete(path);
  await cache.put(path, new Response(html, { headers: { "content-type": "text/html; charset=utf-8", "x-title": encodeURIComponent(title), "x-kept": String(Date.now()) } }));
  await drop(PAGES, MOST, FIRST);
  return html;
}

async function putFile(cache, address) {
  const url = new URL(address, location.origin);
  if (url.origin !== location.origin || (await cache.match(url.href))) return;
  const r = await fetch(url.href).catch(() => null);
  if (r?.ok) await cache.put(url.href, r);
}
/** The files a page needs. The browser mostly has them already and does not ask the server again. */
async function putFiles(html) {
  const cache = await caches.open(FILES);
  const named = [...html.matchAll(/(?:src|href)="(\/[^"]+\.(?:js|css|woff2|svg|png|jpe?g|webp|avif)(?:\?[^"]*)?)"/g)].map((m) => m[1].replaceAll("&amp;", "&"));
  await Promise.all([...new Set(named)].map((f) => putFile(cache, f)));
  await drop(FILES, MOST_FILES);
}

async function keep(path) {
  const kept = await (await caches.open(PAGES)).match(path);
  // Opened by its address a moment ago: it is here already, but perhaps not its files.
  const fresh = kept && Date.now() - Number(kept.headers.get("x-kept")) < 3_600_000;
  if (fresh) return putFiles(await kept.text());
  const r = await fetch(path, { headers: { accept: "text/html" } });
  if (isPage(r)) await putFiles(await putPage(path, r));
}

self.addEventListener("install", (e) => {
  self.skipWaiting();
  // One that fails must not stop the others.
  e.waitUntil(Promise.allSettled(FIRST.map(keep)));
});
self.addEventListener("activate", (e) =>
  e.waitUntil(
    (async () => {
      for (const name of await caches.keys()) if (name.startsWith("arche-") && ![PAGES, FILES].includes(name)) await caches.delete(name);
      await self.clients.claim();
    })(),
  ),
);

self.addEventListener("message", (e) => {
  const paths = [e.data?.keep].flat().filter((p) => typeof p === "string" && /^\/(?!\/|api\/|mcp)/.test(p));
  const files = [e.data?.files].flat().filter((f) => typeof f === "string" && f.startsWith(`${location.origin}/`));
  if (files.length) e.waitUntil(caches.open(FILES).then((cache) => Promise.all(files.map((f) => putFile(cache, f)))));
  if (!paths.length) return;
  e.waitUntil(
    (async () => {
      let done = 0;
      let failed = 0;
      for (const p of paths) {
        await keep(p).catch(() => failed++);
        e.source?.postMessage({ kept: ++done, of: paths.length, failed });
      }
    })(),
  );
});

async function openPage(e, path) {
  const cache = await caches.open(PAGES);
  const asked = fetch(e.request);
  e.waitUntil(
    asked.then(
      (r) => (isPage(r) ? putPage(path, r.clone()) : null),
      () => {},
    ),
  );
  const kept = await cache.match(path);
  try {
    return await (kept ? Promise.race([asked, new Promise((_, no) => setTimeout(no, PATIENCE))]) : asked);
  } catch {
    if (kept) return kept;
    const id = path.match(/^\/board\/([\w-]+)$/)?.[1];
    const shell = id && (await cache.match(SHELL));
    if (shell) return new Response((await shell.text()).replaceAll(SHELL.slice(7), id), { headers: { "content-type": "text/html; charset=utf-8" } });
    // Under its own address, since a page finds out from the address what it is.
    return path !== "/offline" && (await cache.match("/offline")) ? Response.redirect("/offline") : Response.error();
  }
}
async function fromHere(request) {
  const cache = await caches.open(FILES);
  const kept = await cache.match(request.url);
  if (kept) return kept;
  const r = await fetch(request);
  if (r.ok) await cache.put(request.url, r.clone());
  return r;
}
async function fromThere(e) {
  try {
    const r = await fetch(e.request);
    if (r.ok) {
      const copy = r.clone();
      e.waitUntil(caches.open(FILES).then((c) => c.put(e.request.url, copy)));
    }
    return r;
  } catch {
    return (await caches.match(e.request.url)) ?? Response.error();
  }
}

self.addEventListener("fetch", (e) => {
  const { request } = e;
  const url = new URL(request.url);
  if (request.method !== "GET" || url.origin !== location.origin || /^\/(api|mcp|_vercel)(\/|$)/.test(url.pathname) || request.headers.has("range")) return;
  // A link that finds no connection is opened by its address instead, and then the page kept is shown.
  if (request.headers.has("rsc") || url.searchParams.has("_rsc")) return;
  if (request.mode === "navigate") return e.respondWith(openPage(e, url.pathname));
  if (url.pathname.startsWith("/_next/static/")) return e.respondWith(fromHere(request));
  if (request.destination === "document") return;
  e.respondWith(fromThere(e));
});
