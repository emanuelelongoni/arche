# A connector: Archē for the reader's own assistant

First version by Opus 5.6, 24 December 2026. It is the MCP server that ruling R9 of the [vision](../../vision/vision.md) allows as a supplement. The owner decided on the same day to put the four tools about the library online, without accounts. On 28 December 2026 they chose to have `my_study` built for the site too, behind a sign-in; it goes online with their yes and the settings in `web/SETUP.md`, part 2. `keep_note` is served on one computer only.

## Use it

The address is `https://www.arche.academy/mcp`. In Claude: Settings, Connectors, Add custom connector, and paste it. The library needs no sign-in. The first time an assistant asks for `my_study`, it leads the reader to a page of ours where they sign in and say yes or no. In Claude Code:

```sh
claude mcp add --transport http arche https://www.arche.academy/mcp
```

Then ask, for example: "What in Archē uses the same idea as Lagrange's theorem?"

## Try a change, or the tools about a reader

With Git, and Node 24 or later:

```sh
cd arche/web
npm install
claude mcp add arche-here -- node "$PWD/scripts/mcp.mjs"
```

To let the assistant see what you did, download a copy on [your desk](https://www.arche.academy/desk) and add `--copy <the file>` at the end of the last line. Notes that it keeps go into `arche-notes.json` beside the copy, which the desk can bring in. The copy is never changed. What the assistant reads goes to whoever runs it, as everything in a conversation does.

## What it holds

| Part | Where |
|---|---|
| The tools `find`, `read`, `connections`, `answer_key`, `my_study`, `keep_note` | `web/lib/mcp/server.ts` |
| The library as plain text, with solutions left out; an atom comes with the page that teaches it, where it has one | `web/lib/mcp/tell.ts` |
| The search, the same as on /find: names, words, formulas and meaning ("The search" in `web/README.md`) | `web/lib/search` |
| The reader's record, with the calculation of `/next` | `web/lib/mcp/study.ts` |
| How an assistant should help with an exercise, and how it should review an answer | `web/lib/mcp/skills/helping-with-an-exercise`, `web/lib/mcp/skills/reading-an-answer` |
| The address on the site | `web/app/mcp/route.ts` |
| The reader's yes, and its end | `web/lib/account/assistants.ts`, `web/components/account/Connect.tsx` |
| The program that serves it on one computer | `web/scripts/mcp.mjs` |

## Choices

- **Solutions are withheld** by `find` and `read`, so that no assistant gives one away while it talks of something else. At each exercise `read` says that the library has an answer. The assistant is told to fetch it with `answer_key` before it gives any help, also when the reader is only stuck, and then to guide without giving it away unless the reader asks for the solution (Davide, 31 December 2026). So its help rests on the library's answer and not on its own.
- **Every text says that it is a draft**, and gives its address on the site.
- **A review made by somebody's assistant is no evidence of mastery.** Nothing is recorded from it.
- **`keep_note` only adds**, and the note says that nobody at Archē has checked it.
- **Nothing in it is about mathematics alone**, so that other subjects can use the same tools.

- **An assistant only reads.** The site has no tool that changes a reader's work.
- **It is not told who the reader is**: neither the name nor the address.
- **It knows nothing of who asks** for the library, and keeps no question. One address may ask 600 times a minute of one server, which stops a runaway program and no attack.

## What was tested

`web/tests/unit/mcp.test.ts` asks the program on one computer over the protocol, and `web/tests/browser/mcp.spec.ts` asks the built site, by the newest and by an older form of the protocol. `web/tests/browser/assistants.spec.ts` goes the whole way of the sign-in with a stand-in for Neon. How well the search finds things is measured with `npm run eval:search` in `web/`. How well an assistant does with all this in a conversation has not been measured.

## Next

1. Try the sign-in against Neon itself, whose OAuth provider is in beta, and with Claude.
2. `keep_note` online, with a permission of its own.
3. A name and an address in the privacy notice, before a listing in Claude's directory.
