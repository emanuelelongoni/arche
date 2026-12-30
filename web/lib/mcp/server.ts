// Archē as an MCP server: what an assistant such as Claude or ChatGPT can ask of it. This file knows
// nothing of how it is reached or who asks; `desk` stands for the reader, if one is known.
// app/mcp/route.ts serves it on the site, scripts/mcp.mjs on one computer.
// About it: docs/proposals/connector/README.md.
import { McpServer, type ServerContext, type ServerExtension } from "@modelcontextprotocol/server";
import * as z from "zod/v4";
import type { Tool } from "../diagnostics/aggregate";
import { begin, failure } from "../diagnostics/probe";
import { KIND } from "../repo";
import { connections, find, key, open } from "./tell";

/** The reader who asks: study.ts says what they did, and makes a note into a record. */
export interface Desk {
  study(): Promise<string>;
  /** Keeps a note, and says where it is now. Not everywhere: the site only lets an assistant read. */
  keep?(title: string, text: string): Promise<string>;
}

const say = (text: string) => ({ content: [{ type: "text" as const, text }] });
const fail = (text: string) => ({ ...say(text), isError: true });
const NOT_THERE = "The library has nothing by that id. Use find to look for it; ids are never guessed.";
const id = z.string().describe("The id as find or another tool gave it, such as grp.cosets.lagrange");
const READ = { readOnlyHint: true, openWorldHint: false };

// Time the complete callback, including construction of the answer. Names come from the
// registration below. Neither protocol arguments nor the result go to the observer.
async function respond(tool: Tool, ctx: ServerContext, run: () => string | null | Promise<string>) {
  const end = begin(tool);
  try {
    const text = await run();
    const result = text === null ? fail(NOT_THERE) : say(text);
    if (end) {
      try { end(ctx.mcpReq?.signal?.aborted ? "cancelled" : text === null ? "failed" : "ok"); }
      catch { end("unknown"); }
    }
    return result;
  } catch (e) {
    end?.(failure(e));
    throw e;
  }
}

export function archeServer(desk: Desk | null, extensions: ServerExtension[] = []): McpServer {
  const server = new McpServer(
    { name: "arche", title: "Archē", version: "0.1.0" },
    {
      extensions,
      instructions:
        "Archē is a library of mathematics made of small linked records (atoms) and of readings built from them. Its texts are drafts. Tools give their text with ids and addresses, so that the person can go on reading on the site. The library is large but has gaps.",
    },
  );

  server.registerTool(
    "find",
    {
      title: "Find in the library",
      description: "Looks for statements, definitions, proofs, examples, problems, techniques and readings in Archē by their names, their words, their formulas and their meaning. Gives names, ids and addresses.",
      inputSchema: z.object({
        query: z.string().min(1).max(300).describe("What it is about, in English words, as a question or as a formula in LaTeX or plain text"),
        kind: z.enum(["reading", ...Object.keys(KIND).filter((k) => k !== "solution")]).optional().describe("Only this kind"),
        most: z.number().int().min(1).max(30).default(10),
      }),
      annotations: READ,
    },
    ({ query, kind, most }, ctx) => respond("find", ctx, () => find(query, kind, most)),
  );
  server.registerTool(
    "read",
    {
      title: "Read an atom or a reading",
      description: "Gives the text of one atom or one reading, in Markdown with LaTeX. Solutions to exercises are left out, and it says where.",
      inputSchema: z.object({ id }),
      annotations: READ,
    },
    (a, ctx) => respond("read", ctx, () => open(a.id)),
  );
  server.registerTool(
    "connections",
    {
      title: "See what an atom is connected with",
      description: "Gives what an atom needs and why, what uses it, the techniques in its proofs, comparisons, examples, false claims near it and problems about it.",
      inputSchema: z.object({ id }),
      annotations: READ,
    },
    (a, ctx) => respond("connections", ctx, () => connections(a.id)),
  );
  server.registerTool(
    "answer_key",
    {
      title: "Get what is needed to review an answer",
      description: "For reviewing an answer that the person has already written: the exercise, one good answer, what any correct answer must establish, what may be used without proof, and likely mistakes. It contains the solution.",
      inputSchema: z.object({ exercise: z.string().describe("The id of a problem, or <reading>/<name> as read gives it, such as grp.cosets.lagrange/below-six") }),
      annotations: READ,
    },
    ({ exercise }, ctx) => respond("answer_key", ctx, () => key(exercise)),
  );
  if (!desk) return server;

  server.registerTool(
    "my_study",
    {
      title: "See my study",
      description:
        "Gives what the person has done on Archē: when they last worked there, what is proposed next and how many minutes it takes, the way to their aim, what is due to be asked again now and on which days later, what they seem to have, what went wrong, what reviews said, and what they wrote last. Use it to plan study, to set reminders or to talk about their work.",
      inputSchema: z.object({}),
      annotations: READ,
    },
    (_, ctx) => respond("my_study", ctx, () => desk.study()),
  );
  const { keep } = desk;
  if (!keep) return server;
  server.registerTool(
    "keep_note",
    {
      title: "Keep a note on my desk",
      description: "Puts a note on the person's desk on Archē, such as a question left open, a correction or an idea. It only adds, and never changes what is there.",
      inputSchema: z.object({ title: z.string().min(1).max(120), text: z.string().min(1).max(20_000).describe("Markdown, with LaTeX between dollar signs") }),
      annotations: { readOnlyHint: false, destructiveHint: false, idempotentHint: false, openWorldHint: false },
    },
    ({ title, text }, ctx) => respond("keep_note", ctx, () => keep(title, text)),
  );
  return server;
}
