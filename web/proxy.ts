import { NextResponse, type NextRequest } from "next/server";
import { dateAt } from "./lib/days/date";

/** The front page of the date where the reader is, from app/front/[date]. */
export function proxy(request: NextRequest) {
  const url = request.nextUrl.clone();
  // The front page of a date that has not come yet is not for asking.
  if (url.pathname !== "/") return NextResponse.redirect(new URL("/", url));
  // Vercel says where a request comes from. The browser puts it right if that was a wrong guess.
  url.pathname = `/front/${dateAt(Date.now(), request.headers.get("x-vercel-ip-timezone") ?? "Europe/Rome")}`;
  return NextResponse.rewrite(url);
}

export const config = { matcher: ["/", "/front/:path*"] };
