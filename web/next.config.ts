import type { NextConfig } from "next";
import path from "node:path";
import { SEARCH_ENGINES_MAY_LIST } from "./lib/site";

const config: NextConfig = {
  // The design system and the library live beside this folder, not in it.
  turbopack: { root: path.join(import.meta.dirname, "..") },
  outputFileTracingRoot: path.join(import.meta.dirname, ".."),
  // What the server reads at run time, for a deployment that has only the files it is given.
  // The atoms come from the pack that `npm run build` writes.
  outputFileTracingIncludes: {
    "/**": [".pack/*", "../library/developments/*.md", "../library/index/**/*.json", "../docs/vision/level-2-map.md", "../docs/vision/maps/*.md"],
  },
  async headers() {
    return [
      ...(SEARCH_ENGINES_MAY_LIST ? [] : [{ source: "/:path*", headers: [{ key: "X-Robots-Tag", value: "noindex" }] }]),
      // An atom, or a name, changes only with a deployment, and each deployment starts with an empty cache.
      ...["/atom/:id", "/api/places"].map((source) => ({ source, headers: [{ key: "Vercel-CDN-Cache-Control", value: "max-age=604800" }] })),
    ];
  },
  devIndicators: false,
  // Next would otherwise write an AGENTS.md here.
  agentRules: false,
  experimental: { agentUpgrade: false },
};

export default config;
