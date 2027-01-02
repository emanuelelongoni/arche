import { defineConfig } from "@playwright/test";

// Against the built site: run `npm run build` first. Chromium only, since only there can a pencil be
// simulated down to the pointer events. It says nothing about a real iPad.
const PORT = 3177;
const NEON = `http://localhost:${PORT + 1}`;
export default defineConfig({
  testDir: "tests/browser",
  fullyParallel: true,
  forbidOnly: !!process.env.CI,
  workers: 2,
  reporter: "list",
  use: { baseURL: `http://localhost:${PORT}`, viewport: { width: 1024, height: 1366 }, hasTouch: true, acceptDownloads: true, serviceWorkers: "block" },
  webServer: [
    { command: `node tests/browser/neon.mjs ${PORT + 1}`, url: NEON, reuseExistingServer: false },
    {
      command: `node node_modules/next/dist/bin/next start -p ${PORT}`,
      url: `http://localhost:${PORT}/desk`,
      reuseExistingServer: false,
      env: { DATABASE_URL: "postgresql://reader:none@db.test.invalid/arche", NEON_AUTH_BASE_URL: `${NEON}/auth`, CONNECTOR_ADDRESS: `http://localhost:${PORT}/mcp`, ARCHE_TEST_SQL: `${NEON}/sql`, CRON_SECRET: "a secret for the tests", BLOB_READ_WRITE_TOKEN: "vercel_blob_rw_test_none", VERCEL_BLOB_API_URL: `${NEON}/blob`, ANTHROPIC_API_KEY: "none", ANTHROPIC_BASE_URL: NEON, EDITORS: "chief@example.org", EDITORIAL_KEY: "a key of thirty-two letters, for the tests", REVIEW_READERS: "other@example.org, Invited@example.org, writer@example.org" },
    },
  ],
});
