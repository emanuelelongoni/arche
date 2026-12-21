import type { NextConfig } from "next";
import path from "node:path";

const config: NextConfig = {
  // The design system and the library live beside this folder, not in it.
  turbopack: { root: path.join(import.meta.dirname, "..") },
  devIndicators: false,
  agentRules: false,
};

export default config;
