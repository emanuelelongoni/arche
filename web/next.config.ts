import type { NextConfig } from "next";
import path from "node:path";

const config: NextConfig = {
  // The design system and the library live beside this folder, not in it.
  turbopack: { root: path.join(import.meta.dirname, "..") },
  devIndicators: false,
  // Next would otherwise write an AGENTS.md here.
  agentRules: false,
  experimental: { agentUpgrade: false },
};

export default config;
