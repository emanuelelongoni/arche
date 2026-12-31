// Preload for the synthetic stdio trial only. Standard output belongs to the real MCP protocol.
import { writeSync } from "node:fs";
import { Socket } from "node:net";

let external = 0;
globalThis.fetch = Socket.prototype.connect = () => { external++; throw Error("No outbound requests"); };
const local = process.env.ARCHE_STDIO_LAB === "local" ? (await import("../lib/diagnostics/server.ts")).observeServer() : null;
process.once("exit", () => writeSync(2, "lab " + JSON.stringify({ external, diagnostics: local?.snapshot() }) + "\n"));
