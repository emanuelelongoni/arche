# web

An empty Next.js scaffold for the future reader of Archē. It renders one page and nothing else.

Run it locally with Node 24 or later:

```sh
cd web
npm install
npm run dev      # http://localhost:3000
npm run build    # production build
```

For Vercel to deploy it, the Vercel project's Root Directory must be set to `web`. The root `vercel.json` currently turns off automatic Git deployments; remove it to turn them back on.
