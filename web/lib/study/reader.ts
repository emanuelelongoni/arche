// Who uses this browser. Alone in its file, so that everything kept for a reader can ask for it.
export interface Reader {
  id: string;
  email: string;
}
export const WHO = "arche-reader";
/** Who is signed in here, as this browser remembers it, also without a connection. Fixed until the page is loaded again. */
export const reader: Reader | null = (() => {
  if (typeof window === "undefined") return null;
  try {
    const r = JSON.parse(localStorage.getItem(WHO) ?? "null") as Reader | null;
    return r && typeof r.id === "string" && typeof r.email === "string" ? r : null;
  } catch {
    return null;
  }
})();
/** Each reader has a drawer of their own, and what nobody in particular did has another. */
export const drawer = (name: string, r: Reader | null) => (r ? `${name}.${r.id}` : name);
