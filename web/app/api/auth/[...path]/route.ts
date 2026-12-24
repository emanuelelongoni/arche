import { auth, missing } from "../../../../lib/account/server";

type Context = { params: Promise<{ path: string[] }> };
/** Hands sign-in and sign-out on to Neon, which keeps the accounts. */
const pass = (method: "GET" | "POST") => async (request: Request, context: Context) => {
  if (missing().length) return Response.json({ message: "Accounts are not set up here." }, { status: 503 });
  const r = await auth().handler()[method](request, context);
  // It arrives unpacked, but still says how it was packed.
  r.headers.delete("content-encoding");
  return r;
};
export const GET = pass("GET");
export const POST = pass("POST");
