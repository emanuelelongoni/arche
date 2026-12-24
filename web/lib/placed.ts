// The readings that can be placed, from library/placement and the plan. Imports only types of ours, so that
// the simulation reads it with the same code.
import { readFileSync } from "node:fs";
import path from "node:path";
import { parse } from "yaml";
import type { Plan, PlanInquiry, PlanReading } from "./plan";

export interface Asked {
  drill?: string;
  check?: string;
  say?: string;
  needs?: string[];
}
export interface Placed {
  /** `inquiry/reading`. */
  id: string;
  inquiry: PlanInquiry;
  reading: PlanReading;
  needs: number[];
  questions: Asked[];
}

/** Every reading that has questions, each after the readings it needs. */
export function placed(root: string, plan: Plan): Placed[] {
  const file = parse(readFileSync(path.join(root, "library", "placement", "groups.yaml"), "utf8")) as { readings: Record<string, Asked[]> };
  const all = new Map<string, { inquiry: PlanInquiry; reading: PlanReading }>(plan.trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries.flatMap((inquiry) => inquiry.readings.map((reading) => [`${inquiry.id}/${reading.id}`, { inquiry, reading }] as const)))));
  const out: Placed[] = [];
  const add = (id: string): number => {
    const at = out.findIndex((p) => p.id === id);
    if (at >= 0) return at;
    const r = all.get(id);
    if (!r) throw new Error(`library/placement: the plan has no reading ${id}`);
    const needs = Object.keys(r.reading.needs).filter((n) => file.readings[n]).map(add);
    return out.push({ id, ...r, needs, questions: file.readings[id] }) - 1;
  };
  Object.keys(file.readings).forEach(add);
  return out;
}
