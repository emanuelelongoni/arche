import type { NextConfig } from "next";
import path from "node:path";
import garden from "./data/garden.json";
import { hasPlan, readPlan } from "./lib/plan";
import { SEARCH_ENGINES_MAY_LIST } from "./lib/site";

const root = process.env.ARCHE_ROOT ?? path.join(import.meta.dirname, "..");
/** Addresses that lead on: those from before the plan, and those of planned readings that are now written. */
const moved = () => [
  ...Object.entries(garden.moved),
  ...(hasPlan(root) ? readPlan(root) : { trees: [] }).trees.flatMap((t) =>
    t.treatises.flatMap((s) => s.inquiries.flatMap((q) => q.readings.flatMap((r) => (r.exists ? [[`/read/${q.id}.${r.id}`, `/read/${r.exists}`]] : [])))),
  ),
];

/** What only a search reads. */
const SEARCH = [".pack/{search,meaning}*", "node_modules/onnxruntime-node/bin/napi-v6/linux/x64/*"];

const config: NextConfig = {
  // The design system and the library live beside this folder, not in it.
  turbopack: {
    root: path.join(import.meta.dirname, ".."),
    // The pieces of inquiries take their style as text into a shadow tree: inquiry/index.js.
    rules: { "*.css": { condition: { query: "?raw" }, type: "text" } },
  },
  outputFileTracingRoot: path.join(import.meta.dirname, ".."),
  // What the server reads at run time, for a deployment that has only the files it is given.
  // The atoms and the plan come from the pack that `npm run build` writes.
  outputFileTracingIncludes: {
    "/**": [".pack/{atoms.bin,index.json,plan.json,welcome.json,readings.json,drills.json}", "../library/developments/*.md", "../library/developments/*/figures/*", "../library/developments/*/checks/*", "../library/pages/*", "../library/pages/figures/*", "../library/placement/*", "../library/paths/*", "../library/inquiries/*.yaml", "../library/problems/*.yaml", "../library/problems/paths/*.yaml", "../library/inquiries/*/text.md", "../library/rubrics/*.yaml", "../library/drills/background.yaml", "../library/mistakes/*.yaml", "../library/drills/families/*", "../library/drills/figures/*", "../library/techniques/*.yaml", "../library/false-claims.yaml", "../library/index/**/*.json"],
    "/mcp": ["lib/mcp/skills/**/*", ...SEARCH],
    "/api/find": SEARCH,
    "/api/lean": [".pack/lean.br"],
  },
  async redirects() {
    return [
      // The crown was the first page once.
      ...["in", "at", "idea", "ask", "middle", "view"].map((key) => ({ source: "/", has: [{ type: "query" as const, key }], destination: "/map", permanent: false })),
      ...moved().map(([source, destination]) => ({ source, destination, permanent: false })),
    ];
  },
  async headers() {
    return [
      ...(SEARCH_ENGINES_MAY_LIST ? [] : [{ source: "/:path*", headers: [{ key: "X-Robots-Tag", value: "noindex" }] }]),
      // Nobody may lay these pages under a button of their own.
      { source: "/connect/:path*", headers: [{ key: "Content-Security-Policy", value: "frame-ancestors 'none'" }, { key: "Referrer-Policy", value: "same-origin" }] },
      // An atom, or a name, changes only with a deployment, and each deployment starts with an empty cache.
      ...["/atom/:id", "/api/find", "/api/lean", "/next/to/:id"].map((source) => ({ source, headers: [{ key: "Vercel-CDN-Cache-Control", value: "max-age=604800" }] })),
      // Letters keep their names for as long as they stay the same.
      ...["/fonts/:file", "/treatise/:file(.*\\.woff2)"].map((source) => ({ source, headers: [{ key: "Cache-Control", value: "public, max-age=31536000, immutable" }] })),
    ];
  },
  // So that the place of an error on the site can be read as a line of ours (scripts/live.mjs). The source is public anyway,
  // and a browser fetches these files only for whoever opens its tools for developers.
  productionBrowserSourceMaps: true,
  // Which release a report of an error or of the speed is about.
  env: { ARCHE_BUILD: (process.env.VERCEL_GIT_COMMIT_SHA ?? "").slice(0, 9) || "local" },
  devIndicators: false,
  // Next would otherwise write an AGENTS.md here.
  agentRules: false,
  experimental: { agentUpgrade: false },
};

export default config;
