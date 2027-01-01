# What we learn of the site at work

Two things, with one vocabulary (`lib/diagnostics/`):

- **On the site**, a page says how fast it was and which part of our code broke. Vercel's Web Analytics counts it. [docs/agents/live-findings.md](../docs/agents/live-findings.md) says how it is read and becomes work.
- **On your own computer**, nothing is observed unless a tab asks for it, and nothing is ever sent.

The local part is by GPT-6.3 Astra (#3336, 30 December 2026). The part for the site is by Opus 5.6, after Davide decided on 31 December 2026 that Vercel is used for it.

## On the site

`lib/diagnostics/live.ts` sends two kinds of events. This is all that is in them, besides what Vercel notes with every visit (the page, the time, country and city, kind of device and browser):

| Event | When | Fields |
|---|---|---|
| `page` | Once for each page loaded from the server, when it is first hidden | `from`: the kind of page that was loaded, from a list in `live.ts` (`read`, `atom`, `home`). `answer`, `shown`: its time to the first byte and its LCP, in steps (`<=1000ms`). `touch`, `jumps`: INP and CLS, in steps, over that page and all that the reader went on to without loading anew. `slow`: only if a touch took over 200 ms, the element and its first style name (`button.goto`), also if an extension put it there. |
| `failed` | At most five for each page loaded, each only once | `what`: the kind of error from a list in `failed.ts`, `React <number>`, or the work that failed (`save`, `progress`, `load`, `placement`, `sync`, `recovery`). `sync` is told only when the account was not reached three times in a row on one page, or refused something. `where`: file, line and column in our own scripts, `in the page`, or `failed`, `timeout` or `refused` for work. |

Both have `build`, the first nine signs of the commit that is online.

**What is never in an event:** the message of an error, since it can quote what somebody wrote; errors of code that is not ours, such as extensions; a question typed into the search; the name of a whiteboard; any number that belongs to one reader. The tests plant the word CANARY in all these places and look for it in what is sent (`tests/unit/diagnostics-live.test.ts`, `tests/browser/diagnostics-live.spec.ts`). Whoever adds a field adds it to this table, to the tests and to the privacy page.

**Who is not counted at all:** readers whose browser sends Global Privacy Control or Do Not Track, and pages on `localhost`.

**What it costs a reader.** Every page carries only `start.ts` and `probe.ts`. The rest is fetched when the page has loaded and has nothing else to do, or at once when something breaks. Measured on 31 December 2026, compressed: 0.9 kB with the page and 5.8 kB when it is idle. Speed Insights, which this replaces, took 7.6 kB when idle. The browser goes on measuring after `page` was sent, because the library of the measurements cannot be stopped.

**What it does not see:** errors before our first script runs, a page whose scripts never come to life at all (Vercel's script comes only after that), a browser that crashes, readers who leave within the first seconds (no `page`), and what happens after a page was hidden for the first time. So a page without numbers is not a fast page.

**Off switch.** Take `start()` out of `instrumentation-client.ts` and deploy. The probes in the code then cost one look at an empty variable.

## On your own computer

Use a fresh browser profile, synthetic writing and the test account stand-in. Keep real accounts, backups, prompts and credentials out of the lab. Nothing here needs a production URL, database or API key.

### Run it

From `web/` in a clean checkout without service settings, use Node 24 or later and the locked dependencies. Building can download fonts and the search model. Set the opt-outs before any build or test, including when comparing an older revision.

```sh
export NEXT_TELEMETRY_DISABLED=1 ORT_DISABLE_TELEMETRY=1
npm ci
npx playwright install chromium
npm run build
npm start -- -H localhost -p 3189
```

In a second terminal in `web/` with the same exports, run one command at a time.

```sh
node scripts/observe-reader.mjs --off
node scripts/observe-reader.mjs
node scripts/observe-reader.mjs --actions
node scripts/speed.mjs http://localhost:3189 phone / /next /read/dev.grp.cosets.lagrange.equal-cosets
node scripts/observe-mcp.mjs --off
node scripts/observe-mcp.mjs
node scripts/observe-mcp.mjs --built --off
node scripts/observe-mcp.mjs --built
node scripts/observe-mcp.mjs --built --packed
node --test tests/unit/diagnostics*.test.ts
npm run test:browser -- tests/browser/diagnostics.spec.ts
```

**For early text and working controls, use `--actions`.** This separate synthetic check watches from document commit every 50 ms. It reports when the first target was visible to the browser (`textMs`), when the app observer was first accessible (`observerMs`) and when that observer reported text and controls (`readableMs`, `controlsMs`). It then follows the home action, starts a placement, opens the writing toolbar or tries journey search. These elapsed lab times stay outside the application aggregate. Server text can be visible well before JavaScript arrives. The cost comparison excludes these checks.

The browser script sets the opt-in only inside disposable contexts. For manual inspection, open `http://localhost:3189/next` and run the following lines separately in the console.

```js
sessionStorage.setItem("arche:diagnostics", "local")
location.reload()
```

Study the page, then use `console.table(window.__archeDiagnostics.snapshot().cells)`. Call `window.__archeDiagnostics.finish()` to close the sample, including the latest vitals. It is safe to call twice. `pagehide` also closes it. Read it before navigating away, since a new document starts empty.

**Kill switch.** Remove the flag in each enabled tab and reload, or close the disposable profile. Reloading also releases browser-library listeners. The MCP observer exists only inside an explicitly instrumented process. Use `--off` for a control, call `stop()` on a programmatic observer or exit the process.

```js
sessionStorage.removeItem("arche:diagnostics")
window.__archeDiagnostics?.finish()
location.reload()
```

The browser gate accepts only `localhost`, `127.0.0.1` and `[::1]`. A query string cannot turn it on. Vercel's count of visits is skipped on loopback. The model loader opts out of [ONNX Runtime telemetry](https://github.com/microsoft/onnxruntime/blob/v1.31.1/docs/Privacy.md#disabling-telemetry) before importing the native library, even for stdio children that inherit a filtered environment.

## Read the results

For example, one simulated phone completed a placement request in over 500 ms and at most one second. This line represents one aggregate cell.

```json
{"build":"built","route":"next","operation":"placement","outcome":"ok","phase":"none","device":"small","network":"fast","duration":"<=1000ms","size":"unknown","n":1}
```

Each bucket excludes the preceding upper limit. `size` holds a count or a CLS score. `unknown` also covers an inapplicable dimension. `small` means a viewport below 768 CSS pixels. `fast` and `slow` are coarse browser connection hints, which can disagree with the throttle. `built` means an optimised build, including one running locally.

### Browser support and denominators

| Signal | Evidence and limits |
| --- | --- |
| Home | Visible daily headline and reading link, or the returning reader's next item and action. The planner variant uses the same checks as `/way`. |
| `/way` | First heading and enabled action in the planner's open shadow root. The waiting shell does not qualify. Only run `node scripts/observe-reader.mjs --way` against a build that has this route. On a build without it, the regression test supplies a synthetic shadow surface. |
| `/next` | Loaded placement text and a usable select or button. A retry prompt alone does not count. A data request is a separate `placement` attempt. |
| `/read/…` | A visible passage or exercise and an enabled writing control. Deferred parts further down the page can still be loading. |
| Readiness | `readable` and `controls` are independent upper bounds. The optional module checks after a frame and every 100 ms while needed. Controls also require the client mount. The clock starts at navigation time for the document, or at the pathname effect for a soft navigation. This cannot prove a successful tap or measure time before that effect. An unfinished view becomes `cancelled` on a route change, `timeout` at the first check after 60 s or `unknown` on early exit. A missing observer module can leave unsupported signals. |
| LCP, INP, CLS | One latest candidate per document from Next's bundled Web Vitals library, assigned to the entry route. An unavailable API is `unsupported`. A supported metric with no observation is `unknown`. An idle visit or quick interaction may give no INP. An explicit early finish can miss later changes. |
| Errors | Counts window errors, unhandled rejections and the built-in Next global error document marker. Boundary detection depends on that marker. Handled errors, failures before startup, crashes and process kills can escape observation. |
| Offline | `connection` records browser transitions. Offline plus worker startup is `navigation / likely-fallback`. A worker can also serve a copy after eight seconds while online, so the page reports `unknown` then. Only the test confirms a worker response with the existing `x-kept` header. |

A **session** runs from opt-in startup until first finish or page hide, including any client-side route changes. A shared error seen through multiple signals fails the session once. Error-free share is `session.ok / (session.ok + session.failed)`. Success requires at least one usable view and no observed JavaScript, rejection or boundary failure. Report unknown exits, unsupported detectors and unmatched starts alongside it. A vanished in-memory session leaves no durable record. A failed task is measured separately.

For **task success**, count attempts per operation, including retries. For `placement`, `load`, `progress`, `save`, `sync`, `ack` and each MCP tool, divide `ok + recovered` by `ok + recovered + failed + refused + timeout + offline`. Report cancellations, explicit unknowns and starts without a terminal outcome separately. Exclude retry markers, gauge samples and stage counters. Use all phases and network classes together when reconciling starts with completions. A network class can change during an attempt. Do not compute rates from a snapshot with drops.

### Study and sync

- `save` finishes after the IndexedDB transaction for an ordinary edit, save, restore or deletion. `progress` covers localStorage writes for placement state and drill progress. `load` covers a single paper read. `recovery` counts handling a copy left behind by a departing page. Last-moment writes can outlive the observer.
- `pending` samples the whole todo count when sync reads the queue. `age` estimates the oldest last edit in the outgoing batch. The queue has no enqueue time. Refused items skipped for this batch and deletions have no measured age. A batch of only deletions or a future timestamp yields unknown.
- `ack` starts for a nonempty batch before compression and ends after decoding the reply or seeing a failure. Success requires at least one entry in `taken`. The size bucket counts accepted items. This can be partial. A poll cannot acknowledge a write. The delay excludes time spent waiting locally to send. There is no per-edit correlation.
- `settle` reports refused items and the divergent-edit merge branch. Conflict says a merge was needed, with no claim about which side won. `sync` measures an entire round inside the lock. A retry follows an unsuccessful state or a change of account generation. `recovered` means a subsequent round reached the same state on both sides. A connection event alone cannot establish that.

### MCP and search

`observe-mcp.mjs` uses the real SDK, one first find, three rounds of four synthetic queries, two reads and a deliberately missing read. Without `--built` it starts the real stdio server with a local test preload. The child prints a single lab summary to its error stream on exit, leaving the protocol untouched. With `--built` it dispatches HTTP messages directly to the built Next route. Neither mode measures a network hop, a platform cold start or a deployment. `--packed` hides the source library from the loader to isolate the packaged path. In a checkout the normal freshness check walks library files. Changing files after packing can trigger a rebuild.

Run each variant in at least six fresh processes for a local comparison. Report the first find separately from import and connection time (`connect`) and the median of each process's twelve warm finds (`warmMedian`). The external stopwatch outputs raw milliseconds for synthetic trials only. The observer retains buckets.

| Counter | Scope |
| --- | --- |
| `request` | Until the handler returns a response. A stream may still be open. A protocol error can use HTTP 200. |
| Tool name | Whole registered callback including answer construction. An unknown reading is a failed `read`. A valid search with no hits can be a successful `find`. |
| `search` | Search including index access, optional meaning and ranking. `skipped` means meaning was unnecessary. `fallback` means a lexical answer without the requested meaning signal. |
| `index`, `model` | Inside the real cache-miss paths only. Counts packed versus rebuilt index and model readiness, absence or failure. No startup import is added. |
| `lookup` | Resolving search hits to library titles and links after ranking. `empty` means no hits to resolve. |

`first` and `reused` describe the first observed start and later starts **per operation** in a process. Attach before the first request. A first tool call need not imply a cold model. Stage timings overlap, so do not sum them. `TimeoutError` and HTTP 408/504 are timeouts where observed. Aborts are cancellations. A host killing a process at the route's 30-second limit can leave no result.

## Check the cost and safety

Use separate clean builds of the base and candidate with the same dependencies, route, model files and throttle. Copy just the three `scripts/observe-*.mjs` files to the older build. Use `--off --baseline` for its browser control and `--off` for its MCP control. The older build can request the two existing Vercel scripts on localhost. The harness aborts them and reports the attempts. Compare the candidate with `--off` and with explicit local observation. All modes require visible text and an enabled control. For `--way`, build the planner's generated `public/way-data.json` in both copies and compare the reported `catalogueBytes`. A fast error shell invalidates the run.

`observe-reader.mjs` runs three fresh Chromium visits per route by default (`--runs N`). It uses 360 × 740 CSS pixels, 4× CPU slowdown, 1.6 Mbit/s, 150 ms latency and no service worker. It samples Chromium main-thread task and script time in thread ticks through load plus four seconds (20 seconds for the planner), then sends Tab. `jsBytes` and `decodedBytes` sum encoded and decoded JavaScript resource bodies. Use medians and ranges. Small CPU differences can be noise. The PR contains the measured comparison. In one six-visit local comparison on the three main surfaces, off added 2,520–2,587 encoded bytes per page. Local mode loaded 4,597 more. Median task CPU changed by −9 to +5.5 ms while off and −1 to +20.5 ms while on, relative to base. The ranges overlapped. The separate `speed.mjs` busy time counts long-task excess and its jumps sum is different from CLS.

Tests inject storage errors, a failed placement, delayed observers, offline and slow-worker fallback, sync timeout, retry, conflicting devices, an incomplete reply, a broken index, a missing model, canaries and throwing sinks. Only the tests inject a sync timeout and slow click. Browser checks use local Next and simulated account services. The synthetic browser harness blocks nonlocal URLs, sockets, non-GET traffic and Vercel analytics paths. The MCP harness rejects JavaScript fetches and socket connections. These checks cannot rule out traffic from native libraries or other system processes.

`lib/diagnostics/aggregate.ts` admits only fixed route, build, operation, outcome, phase, viewport and network classes, bucket labels and counts. Each document or process gets at most 256 distinct cells. New cells beyond that increment `dropped`. Existing cells keep counting. No event history, identifiers, text, URL, arguments, result bodies, error details or credentials enter a cell. Snapshots are copies. The local observer has no queue, replay, flush, persistent measurements or external collector.

## Suggested investigation thresholds

These are proposals, with no automated alerts.

- In repeatable lab trials, investigate any unexpected request, leaked canary, dropped cell, missing supported readiness signal, acknowledged poll or lost edit immediately. Check a sustained increase above 10% in main-thread time on repeated matched runs or 5 KiB of extra compressed JS while off.
- Investigate a first find above 15 seconds, a warm median above 200 ms, unexpected model fallback or an observed timeout. Keep checkout, packed and deployed measurements separate.
- For the site, the thresholds stand in [live-findings.md](../docs/agents/live-findings.md). They follow p75 LCP ≤ 2.5 s, INP ≤ 200 ms and CLS ≤ 0.1 by route and device class. Consider investigating usable controls above 4 s, error-free sessions below 99.5%, local save success below 99.9% or repeated pending-age samples over five minutes while connected. Require an agreed observation window, adequate denominators and missing-signal coverage first. Lab visits cannot establish field percentiles.
