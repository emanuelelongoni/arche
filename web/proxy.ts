import { NEON_AUTH_SESSION_COOKIE_NAME } from "@neon/auth/server";
import { NextResponse, type NextRequest } from "next/server";
import { reader } from "./lib/account/server";
import { dateAt } from "./lib/days/days";

/** Choose a public page, never a reader's data. The journey itself stays in their own browser and account. */
export async function proxy(request: NextRequest) {
  const url = request.nextUrl.clone();
  // The front page of a date that has not come yet is not for asking.
  if (url.pathname.startsWith("/front")) return NextResponse.redirect(new URL("/", url));
  // Guests need no round trip to accounts. An expired cookie alone is not a sign-in.
  if (url.pathname === "/" && request.cookies.has(NEON_AUTH_SESSION_COOKIE_NAME) && await reader().catch(() => null)) {
    url.pathname = "/way";
    return NextResponse.rewrite(url);
  }
  // Vercel says where a request comes from. The browser puts it right if that was a wrong guess.
  const date = dateAt(Date.now(), request.headers.get("x-vercel-ip-timezone") ?? "Europe/Rome");
  url.pathname = url.pathname === "/day" ? `/day/${date}` : `/front/${date}`;
  return NextResponse.rewrite(url);
}

export const config = { matcher: ["/", "/day", "/front/:path*"] };
