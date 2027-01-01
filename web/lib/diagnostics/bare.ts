/** Pages whose address holds a name that belongs to one reader. */
const OWN = /^(\/board)\/.+$/;

/** An address as it may be counted: without what follows `?` or `#`, such as what somebody searched for, and without the names of a reader's own things. */
export function bare(url: string): string {
  const u = new URL(url);
  return u.origin + u.pathname.replace(OWN, "$1/_");
}

/** Everything passes through here before it is sent, whoever sends it first. */
export const clean = <E extends { url: string }>(e: E): E => ({ ...e, url: bare(e.url) });
