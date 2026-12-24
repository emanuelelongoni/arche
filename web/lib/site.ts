/**
 * Whether search engines may list the site. While this is false, every answer of the server carries
 * `X-Robots-Tag: noindex` and every page the same as a meta tag. To be listed, set it to true and deploy.
 *
 * Do not add a robots.txt that keeps crawlers out: one that may not open a page never sees that it
 * must not list it, and may then list the bare address.
 */
export const SEARCH_ENGINES_MAY_LIST: boolean = false;
