// The light of the hour. The site has four lights where others have a light and a dark mode, and the clock of the reader
// chooses among them. What each looks like is in design/lights.css. There is no switch and nothing is stored.

export type Light = "morning" | "day" | "evening" | "night";
export const LIGHTS: Record<Light, { from: number; top: string }> = {
  morning: { from: 6, top: "#fdf8ee" },
  day: { from: 10, top: "#fafcf7" },
  evening: { from: 17, top: "#f8ebdf" },
  night: { from: 21, top: "#101d25" },
};

/** The light that belongs to an hour of the day, 0 to 23. */
export const lightAt = (hour: number): Light =>
  (Object.keys(LIGHTS) as Light[]).findLast((l) => LIGHTS[l].from <= hour) ?? "night";

/** The light the page has now. Day where nothing was said, as without scripts. */
export const lightNow = (): Light => (document.documentElement.dataset.light as Light | undefined) ?? "day";

/** What stays light at night, so that ink on it has to be the dark ink of the day: pictures whose words call something
 * black or white, and work with a paper of its own that is neither dark nor turned dark. */
export const STAYS_LIGHT = "[data-said~='shade'], .light-day:not(path, .light-turns, .light-dark, .inq__piece:not([data-said~='shade']))";

/** Calls back whenever the light of the page changes. */
export function onLight(call: (l: Light) => void, signal?: AbortSignal) {
  if (signal?.aborted) return;
  addEventListener("arche-light", () => call(lightNow()), { signal });
}

/** Runs in the head, before anything is painted, so that no page flashes in the wrong light. Afterwards it looks again at
 * the next full hour, whenever the reader comes back to the page, and when React has made the page anew and the light is gone from it. The colour of the browser's own bar is a tag of this script and not of React. */
export const LIGHT_SCRIPT = `(()=>{const L=${JSON.stringify(Object.entries(LIGHTS).map(([l, x]) => [l, x.from, x.top]))},h=()=>document.documentElement,m=document.createElement("meta");m.name="theme-color";document.head.append(m);let t;const s=()=>{const d=new Date(),l=[...L].reverse().find(x=>x[1]<=d.getHours())||L[3],o=h().dataset.light;h().dataset.light=l[0];m.content=l[2];m.isConnected||document.head.append(m);clearTimeout(t);t=setTimeout(s,36e5-(d.getMinutes()*6e4+d.getSeconds()*1e3)+500);if(o&&o!==l[0])dispatchEvent(new Event("arche-light"))};s();for(const x of[{childList:true},{attributes:true,subtree:true,attributeFilter:["data-light"]}])new MutationObserver(()=>h()&&(h().dataset.light||s())).observe(document,x);document.addEventListener("visibilitychange",()=>document.hidden||s());addEventListener("focus",s);addEventListener("pageshow",s)})()`;
