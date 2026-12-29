import type { Order } from "../order";
import type { Scene } from "../space";
import type { OrderIn, ViewName } from "../types";
import { hall, mobiles } from "./mobiles";
import { mountain } from "./mountain";
import { night } from "./night";
import { storeys } from "./storeys";

export type SceneName = Exclude<ViewName, "is-proved-by">;
/** `subject` and `wanted` say which mobiles hang; the other scenes show everything. */
export function sceneOf(view: SceneName, data: OrderIn, order: Order, subject: number | null, wanted: number | null): Scene {
  switch (view) {
    case "rests-on":
      return mountain(data, order);
    case "throws-light-on":
      return night(data, order);
    case "is-a-case-of":
      return mobiles(data, order, hall(data, order, subject, wanted));
    case "is-made-of":
      return storeys(data, order);
  }
}
