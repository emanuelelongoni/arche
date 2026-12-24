import { auth, missing } from "../../../../lib/account/server";

type Context = { params: Promise<{ path: string[] }> };
/** Hands sign-in and sign-out on to Neon, which keeps the accounts. */
const pass = (method: "GET" | "POST") => (request: Request, context: Context) =>
  missing().length ? Response.json({ message: "Accounts are not set up here." }, { status: 503 }) : auth().handler()[method](request, context);
export const GET = pass("GET");
export const POST = pass("POST");
