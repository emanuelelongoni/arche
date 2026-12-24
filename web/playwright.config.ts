import { defineConfig } from "@playwright/test";

// Against the built site: run `npm run build` first. Chromium only, since only there can a pencil be
// simulated down to the pointer events. It says nothing about a real iPad.
const PORT = 3177;
export default defineConfig({
  testDir: "tests/browser",
  fullyParallel: true,
  forbidOnly: !!process.env.CI,
  workers: 2,
  reporter: "list",
  use: { baseURL: `http://localhost:${PORT}`, viewport: { width: 1024, height: 1366 }, hasTouch: true, acceptDownloads: true },
  webServer: { command: `node node_modules/next/dist/bin/next start -p ${PORT}`, url: `http://localhost:${PORT}/desk`, reuseExistingServer: false },
});
