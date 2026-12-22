# Accounts and review: what the owner sets up

Written by Opus 5.6 from the documentation of Neon, Vercel and Anthropic as it stood on 22 December 2026. **Nobody has followed these steps yet, and the code that uses them is not written.** Today everything a reader writes stays in their browser, and `/api/review` answers 501.

Parts 1 to 3 are for the owner, because they need sign-ins, consent, payment details and secrets. They take one sitting. Part 4 is for the agent who writes the code afterwards.

**Secrets.** Copy each one straight from the page that shows it into Vercel. Never put one in a chat, an issue, a file in this repository or a screenshot. An agent needs only the *names* of the variables.

## 1. Vercel: a project that can build `web/`

1. In the Vercel dashboard open the project that belongs to this repository. If there is none, choose **Create New → Project** and import the repository. If the old one is paused, resume it.
2. **Settings → Build and Deployment → Root Directory**: enter `web`. Leave **Include files outside the root directory in the Build Step** on, because the pages are made from `library/`, `docs/` and `design/`, which lie beside `web/`.
3. On the same page set **Node.js Version** to 24.x.
4. Do not deploy yet. The app needs a change before it can find `library/` on Vercel (part 4).

## 2. Neon: the database and the accounts

1. Open **Neon** in the Vercel Marketplace and choose **Install**. For a new Neon account billed through Vercel, choose **Create New Neon Account**. (If you already have one you want to keep, use the other entry, under *Connectable Accounts*.)
2. Under **Configuration and Plan**:
   - **Region**: the one nearest to you. Note it, since the Vercel functions should run beside it.
   - **Auth**: leave it on. This is what gives user accounts.
   - **Realtime**: off.
   - **Plan**: Free is enough to begin. As of today it includes 1 GB per project, 100 compute hours a month and 60,000 active users a month.
3. **Create**, then connect it to the project of part 1:
   - **Environments**: Production and Preview.
   - **Create database branch for deployment**: tick **Preview**, leave Production unticked. Every pull request then gets its own copy of the database and its own users.
   - **Sensitive**: leave on.
4. In the project's **Settings → Environment Variables** you should now see, among others, `DATABASE_URL` and `NEON_AUTH_BASE_URL`.
5. Add one variable yourself, `NEON_AUTH_COOKIE_SECRET`, marked Sensitive. Make a separate value for Production and for Preview, each with this command, which copies it to the clipboard without showing it:

   ```bash
   openssl rand -base64 32 | tr -d '\n' | pbcopy
   ```

6. In the Neon Console, under **Settings → Better Auth**:
   - **Application Name**: Archē.
   - **Sign-up with Email** and **Verify at Sign-up**: on, with **codes** as the method. Codes work with Neon's own mail sender; links do not.
7. Under **Auth → Configuration → Domains** add the address of the site, with `https://` and no slash at the end. Without it sign-in fails with `Invalid origin`.

Before strangers can sign up, three more things: your own mail sender (**Custom SMTP provider**; the shared one is rate-limited), your own Google credentials if you want "Sign in with Google", and **Allow Localhost** off.

## 3. Claude: the review of written solutions

This is billed to a Claude Console account, separately from a claude.ai plan.

1. In the [Claude Console](https://platform.claude.com/settings/workspaces) choose **Create workspace** and name it `arche-review`. A workspace of its own keeps this spending apart from everything else.
2. On [Spend limits](https://platform.claude.com/spending/spend-limits), under **Workspace limits**, select it and set a **Monthly spend limit**. Do this before making the key. Twenty dollars is a sensible first limit; see the estimate below.
3. On [API keys](https://platform.claude.com/keys/api-keys) choose **Create key**. **Scope**: the workspace `arche-review`, not the organisation. **Linked account**: a service account if the page offers one, otherwise yourself. Choose an expiry and put it in your calendar.
4. The key is shown once. Paste it into Vercel as `ANTHROPIC_API_KEY`, marked Sensitive, for Production and Preview.

**What it may cost.** An estimate, not a measurement: a review reads some 6,000 to 8,000 tokens (the rules, the problem, the library's solution, the reader's text or a picture of their hand) and writes some 3,000 to 6,000, most of it thinking. With Claude Opus 5.6 at $4 and $20 per million tokens that is roughly 10 to 15 cents a review. The first real reviews will say what it is.

**What happens to a reader's work.** Claude Opus 5.6 requires that Anthropic keep requests for 30 days. Readers have to be told so where they press the button, and a request must carry nothing that says who they are.

## 4. When that is done

Tell the agent: "the three parts of `web/SETUP.md` are done", with the region and the address of the site. No values. The agent then has this to do, as the production ticket sets out:

- **Deploying.** The root `vercel.json` turns automatic deployments off, and is no longer read once the Root Directory is `web`: decide in `web/vercel.json` which branches deploy. Give the server the files it reads at run time with `outputFileTracingIncludes` in `next.config.ts` (`library/` is about 135 MB and a function may hold 250 MB, so leave out what no page reads, or build an index instead). Set the functions' region beside the database.
- **Accounts.** `@neon/auth` (0.9.0 today, for Next 16 or later; `@neondatabase/auth` is the older name): `lib/auth/server.ts`, `lib/auth/client.ts`, `app/api/auth/[...path]/route.ts`, pages to sign in and out. Reading never needs an account.
- **Keeping the work.** A table of papers by user and paper ID, with the time of the last change. `lib/study/store.ts` stays what the page talks to; the browser's copy remains, so that everything works offline, and is sent when there is a connection. On the first sign-in, what is in the browser is offered to the account, never dropped. A reader can take everything out and delete everything.
- **Review.** `app/api/review/route.ts` with `@anthropic-ai/sdk`, `claude-opus-5-6`, an explicit effort, structured output in the shape of `lib/study/review.ts`, and server-side fallbacks. Only for someone signed in, with a number of reviews per day and a limit on size. Handle a refusal, a reply that was cut off and one that breaks the schema as "no review this time". The page keeps saying that a machine wrote it.
- **Judging the reviewer** before readers have it: some thirty solutions whose faults are known (right, right by another route, a gap, an error, illegible), written by us and checked by GPT-6.3 Astra. The worst fault is to praise a wrong proof; the next is to reject a right one because it is not the library's.

## Sources

- Neon: [Vercel-managed integration](https://neon.com/docs/guides/vercel-managed-integration), [quick start for Next.js](https://neon.com/docs/auth/quick-start/nextjs), [domains](https://neon.com/docs/auth/guides/configure-domains), [email verification](https://neon.com/docs/auth/guides/email-verification), [production checklist](https://neon.com/docs/auth/production-checklist), [plans](https://neon.com/docs/introduction/plans)
- Vercel: [configuring a build](https://vercel.com/docs/builds/configure-a-build), [limits of functions](https://vercel.com/docs/functions/limitations)
- Anthropic: [workspaces and limits](https://platform.claude.com/docs/en/manage-claude/workspaces), [API key](https://platform.claude.com/docs/en/get-api-key)
