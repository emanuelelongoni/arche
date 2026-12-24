# A connector: Archē for the reader's own assistant

First version by Opus 5.6, 24 December 2026. **It runs on one computer only; the site does not serve it.** It is the MCP server that ruling R9 of the [vision](../../vision/vision.md) allows as a supplement. Whether it goes online, and in which steps, is for the owner to decide.

## Try it

You need Git, Node 24 or later, and an assistant that can start a program, such as Claude Code or the Claude desktop app.

```sh
cd arche/web
npm install
claude mcp add arche -- node "$PWD/scripts/mcp.mjs"
```

Then start `claude` and ask, for example: "What in Archē uses the same idea as Lagrange's theorem?" To let the assistant see what you did, save a copy on [your desk](https://www.arche.academy/desk) and add `--copy <the file>` at the end of the last line. Notes that it keeps go into `arche-notes.json` beside the copy, which the desk can bring in. The copy is never changed. What the assistant reads goes to whoever runs it, as everything in a conversation does.

`claude mcp remove arche` takes it away.

## What it holds

| Part | Where |
|---|---|
| The tools `find`, `read`, `connections`, `answer_key`, `my_study`, `keep_note` | `web/lib/mcp/server.ts` |
| The library as plain text, with solutions left out | `web/lib/mcp/tell.ts` |
| Search by the words of an atom (BM25); /find looks at titles only | `web/lib/mcp/look.ts` |
| The reader's record, with the calculation of `/next` | `web/lib/mcp/study.ts` |
| How an assistant should review an answer | `web/lib/mcp/skills/reading-an-answer` |
| The program that serves it on this computer | `web/scripts/mcp.mjs` |

## Choices

- **Solutions are withheld** by `find` and `read`. Only `answer_key` gives one, and says that it is for an answer already written. An assistant can still solve an exercise by itself.
- **Every text says that it is a draft**, and gives its address on the site.
- **A review made by somebody's assistant is no evidence of mastery.** Nothing is recorded from it.
- **`keep_note` only adds**, and the note says that nobody at Archē has checked it.
- **Nothing in it is about mathematics alone**, so that other subjects can use the same tools.

## What was tested

`web/tests/unit/mcp.test.ts` starts the program and asks it over the protocol. No assistant has used it in a conversation yet, so nothing is known about how well one does with it. Search was tried on a handful of questions: it finds a theorem by its name, and can miss the same idea in other words.

## Before it goes online

1. A route on the site, a limit on requests, and the search index made at build. Building it takes about two seconds, which is too long for the first request.
2. For `my_study` and `keep_note`: sign-in through Neon's OAuth provider, which is in beta, with a sign-in page and a consent page of ours.
3. A privacy policy, before others are invited.
