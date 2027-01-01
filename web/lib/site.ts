/**
 * Whether search engines may list the site. While this is false, every answer of the server carries
 * `X-Robots-Tag: noindex` and every page the same as a meta tag. To be listed, set it to true and deploy.
 *
 * Do not add a robots.txt that keeps crawlers out: one that may not open a page never sees that it
 * must not list it, and may then list the bare address.
 */
export const SEARCH_ENGINES_MAY_LIST: boolean = false;

/**
 * Who answers for what readers entrust to the site, as the law wants it named (GDPR, Article 13), and the
 * address for questions. Only the owner fills this in, since it is public. While it is null the notice says that it is missing.
 */
export const ANSWERS_FOR_IT: { name: string; contact: string } | null = null;

/** A file of the library in its public repository, as it was when this site was built. */
export const fileAt = (path: string) => `https://github.com/emanuelelongoni/arche/blob/${process.env.VERCEL_GIT_COMMIT_SHA || "online"}/${path}`;
