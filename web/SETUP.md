# Accounts and review: what the owner sets up

Written by Opus 5.6 from the documentation of Neon, Vercel and Anthropic as it stood on 22 December 2026. **Parts 1 and 2 were done on 24 December 2026: the site is online with accounts (see "Online" and "Accounts" in [README.md](README.md)). Nobody has followed part 3 yet**, and until then `/api/review` answers 501.

Parts 1 to 3 are for the owner, because they need sign-ins, consent, payment details and secrets. They take one sitting. Part 4 is for the agent who writes the code afterwards.

**Secrets.** Copy each one straight from the page that shows it into Vercel. Never put one in a chat, an issue, a file in this repository or a screenshot. An agent needs only the *names* of the variables.

## 1. Vercel: a project that can build `web/`

Done. The project is `arche`. In **Settings → Build and Deployment**:

1. **Root Directory**: `web`, with files outside it included in the build step.
2. **Ignored Build Step**: only build production. Older branches have no `web/vercel.json` to say so.

## 2. Neon: the database and the accounts

Done. `https://www.arche.academy/api/account` answers `"on":true` when both settings are there and the database answers, and otherwise names what is missing.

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
5. `NEON_AUTH_COOKIE_SECRET` need not be set: without it the server derives the key that signs the session cookie from `DATABASE_URL`.
6. In the Neon Console, under **Settings → Better Auth**:
   - **Application Name**: Archē.
   - **Sign-up with Email** and **Verify at Sign-up**: on, with **codes** as the method. Codes work with Neon's own mail sender; links do not.
7. Under **Auth → Configuration → Domains** add the address of the site, with `https://` and no slash at the end. Without it sign-in fails with `Invalid origin`.

**The nightly copy of all accounts.** The code is written and waits for two settings ("The nightly copy" in [README.md](README.md)):

1. In the Vercel project under **Storage**, choose **Create Database**, then **Blob**. **Access: Private**, region Frankfurt (fra1), and connect it to the project `arche` for Production only. This adds `BLOB_STORE_ID` by itself.
2. Under **Settings → Environment Variables** add `CRON_SECRET`: at least 16 random characters, for instance from a password manager, marked Sensitive, for Production. Nobody has to know it afterwards.

They take effect with the next deployment. The morning after, the store should hold a file `nightly/<date>.jsonl.gz`.

**Editors, who comment on the live site.** The code is written and waits for one setting:

1. In Vercel under **Settings → Environment Variables** add `EDITORS`: the email address of the first editor, the one they sign in with, marked Sensitive, for Production. Several addresses stand with commas between them. It takes effect with the next deployment. Do not write an address of an editor into this repository, which is public.
2. That editor signs in and finds a green button at the bottom left of every page. Under *All comments* (`/editorial`) they can tag further editors by address, at once and without a deployment.

**Claude, who works on the comments.** The code is written and waits for one key, saved in two places. Without it the comments are only read on the site:

1. Make a random key of at least 32 characters, for instance in a password manager. Nobody has to know it afterwards, and it belongs in no chat and no file.
2. In Vercel under **Settings → Environment Variables** add it as `EDITORIAL_KEY`, marked Sensitive, for Production. It takes effect with the next deployment.
3. In the cloud environment in which Claude works, add it as a network secret for `www.arche.academy`, sent as the header `Authorization` with the value `Bearer ` and then the key.

To stop Claude's access at once, delete the network secret. To change the key, change both.

**Assistants that see a reader's study.** The code is written and waits for you ("The connector" in [README.md](README.md)). Do it in this order, once the release with it is online:

1. In the Neon Console, on the branch `main` (production), under **Settings → Better Auth → OAuth provider**, switch it on. **Login page URL**: `https://www.arche.academy/connect`. **Consent page URL**: `https://www.arche.academy/connect/allow`. **MCP Server URL**: `https://www.arche.academy/mcp`. Leave dynamic client registration off: Claude does not need it.
2. In Vercel under **Settings → Environment Variables** add `CONNECTOR_ADDRESS` with the value `https://www.arche.academy/mcp`, letter for letter as in Neon, for Production only. It takes effect with the next deployment.
3. Ask your assistant "What should I study next on Archē?". It should offer to sign in, lead you to a page that asks for your yes, and then answer. If it was connected before, it may have to be removed and added once.

To switch it off, delete `CONNECTOR_ADDRESS` and deploy again.

Before strangers can sign up, four more things: a name and an address for the privacy notice (`ANSWERS_FOR_IT` in `lib/site.ts`), your own mail sender (**Custom SMTP provider**; the shared one is rate-limited), your own Google credentials if you want "Sign in with Google", and **Allow Localhost** off.

## 3. Claude: the review of written answers

The code is written and waits for two settings. This is billed to an organisation in the Claude Console. A subscriber's monthly API credits can pay for it once they are claimed, on claude.ai under **Settings → Billing → API credits**. Choose the Console organisation with care: it can be changed later only through support.

1. In that organisation, in the [Claude Console](https://platform.claude.com/settings/workspaces), choose **Create workspace** and name it `arche-review`. A workspace of its own keeps this spending apart from everything else.
2. On [Spend limits](https://platform.claude.com/spending/spend-limits), under **Workspace limits**, select it and set a **Monthly spend limit**. Do this before making the key. Twenty dollars is a sensible first limit.
3. On [API keys](https://platform.claude.com/keys/api-keys) choose **Create key**. **Scope**: the workspace `arche-review`, not the organisation. **Linked account**: a service account if the page offers one, otherwise yourself. Choose an expiry and put it in your calendar.
4. The key is shown once. In Vercel, under **Settings → Environment Variables**, paste it as `ANTHROPIC_API_KEY`, marked Sensitive, for Production.
5. There too, add `REVIEW_READERS`: the email addresses of the accounts that may ask for reviews, with commas between them. Begin with your own, the one you sign in with.
6. Redeploy (**Deployments**, the newest one, **Redeploy**): settings reach only deployments made after them. Then sign in, type an answer and press *Ask for a review*.

**What it costs.** With Claude Sonnet 5.6, at $2 and $10 per million tokens, 0.7 cents a review, measured on 93 short answers on 25 December 2026. Longer and harder answers cost more.

**What happens to a reader's work.** What was typed goes to Anthropic with the exercise and without the reader's name or address, and the page says so at the button. Handwriting goes there as a picture when the reader has it read, about 2 cents each time by our estimate. How long Anthropic keeps it has to be looked up and told to readers before anyone but the owner has reviews.

## 4. When that is done

Tell the agent: "the three parts of `web/SETUP.md` are done", with the region and the address of the site. No values. The agent then has this to do, as the production ticket sets out:

- **Deploying.** Done. `regions` in `web/vercel.json` should be the region beside the database; it is Frankfurt now, and nobody has checked it against Neon's.
- **Accounts** and **keeping the work.** Done; see "Accounts" in [README.md](README.md). Open: the sender and limits named at the end of part 2.
- **Reviews.** Done, for typed and handwritten answers and the readers named in the settings; see "Reviews" and "Handwriting" in [README.md](README.md). Open: measuring how well handwriting is read, and opening them to more readers once the reviewer has passed the test in [docs/proposals/ai-review](../docs/proposals/ai-review/README.md).

## Sources

- Neon: [Vercel-managed integration](https://neon.com/docs/guides/vercel-managed-integration), [quick start for Next.js](https://neon.com/docs/auth/quick-start/nextjs), [domains](https://neon.com/docs/auth/guides/configure-domains), [email verification](https://neon.com/docs/auth/guides/email-verification), [production checklist](https://neon.com/docs/auth/production-checklist), [plans](https://neon.com/docs/introduction/plans)
- Vercel: [private Blob stores](https://vercel.com/docs/vercel-blob/private-storage), [schedules](https://vercel.com/docs/schedules/configuration), [configuring a build](https://vercel.com/docs/builds/configure-a-build), [limits of functions](https://vercel.com/docs/functions/limitations)
- Anthropic: [workspaces and limits](https://platform.claude.com/docs/en/manage-claude/workspaces), [API key](https://platform.claude.com/docs/en/get-api-key)
