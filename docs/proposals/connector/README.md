# A connector: Archē for the reader's own assistant

First version by Opus 5.6, 24 December 2026. It is the MCP server that ruling R9 of the [vision](../../vision/vision.md) allows as a supplement. The owner decided on the same day to put the four tools about the library online, without accounts. The two about a reader, `my_study` and `keep_note`, are served on one computer only.

## Use it

The address is `https://www.arche.academy/mcp`. In Claude: Settings, Connectors, Add custom connector, and paste it. It needs no sign-in. In Claude Code:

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
| The library as plain text, with solutions left out | `web/lib/mcp/tell.ts` |
| Search by the words of an atom (BM25); /find looks at titles only | `web/lib/mcp/look.ts` |
| The reader's record, with the calculation of `/next` | `web/lib/mcp/study.ts` |
| How an assistant should review an answer | `web/lib/mcp/skills/reading-an-answer` |
| The address on the site | `web/app/mcp/route.ts` |
| The program that serves it on one computer | `web/scripts/mcp.mjs` |

## Choices

- **Solutions are withheld** by `find` and `read`. Only `answer_key` gives one, and says that it is for an answer already written. An assistant can still solve an exercise by itself.
- **Every text says that it is a draft**, and gives its address on the site.
- **A review made by somebody's assistant is no evidence of mastery.** Nothing is recorded from it.
- **`keep_note` only adds**, and the note says that nobody at Archē has checked it.
- **Nothing in it is about mathematics alone**, so that other subjects can use the same tools.

- **It knows nothing of who asks** at the public address, and keeps no question. One address may ask 600 times a minute of one server, which stops a runaway program and no attack.

## What was tested

`web/tests/unit/mcp.test.ts` asks the program on one computer over the protocol, and `web/tests/browser/mcp.spec.ts` asks the built site, by the newest and by an older form of the protocol. Search was tried on a handful of questions: it finds a theorem by its name, and can miss the same idea in other words. How well an assistant does with all this in a conversation has not been measured.

## Next

1. `my_study` and `keep_note` online: sign-in through Neon's OAuth provider, which is in beta, with a sign-in page and a consent page of ours.
2. Search by meaning.
3. A privacy policy, before a listing in Claude's directory.
