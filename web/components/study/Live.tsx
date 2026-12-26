"use client";

import dynamic from "next/dynamic";
import { useEffect, useState, type ComponentType } from "react";
import { Html } from "../Html";
import { OBJECTS } from "./objects";

const walks = (name: "Walks" | "TwoWalkers" | "OwnStep" | "StepsLaid" | "Hole") => dynamic(() => import("./hands/Walks").then((m) => m[name]));
const pairings = (name: "Remainders" | "Refute" | "ThereAndBack") => dynamic(() => import("./hands/Pairings").then((m) => m[name]));

/** Large things in a reading that the reader takes in hand. Each is made for one text, so none is offered for a whiteboard. */
const HANDS: Record<string, ComponentType> = {
  walks: walks("Walks"),
  "two-walkers": walks("TwoWalkers"),
  "own-step": walks("OwnStep"),
  "steps-laid": walks("StepsLaid"),
  hole: walks("Hole"),
  remainders: pairings("Remainders"),
  refute: pairings("Refute"),
  "there-and-back": pairings("ThereAndBack"),
};
/** Sentences with numbers that the reader may change. */
const WalkSaid = dynamic(() => import("./hands/Walks").then((m) => m.WalkSaid));
const SAID: Record<string, ComponentType> = {
  "walk-said": () => <WalkSaid step={0} />,
  "walk-away-said": () => <WalkSaid step={1} />,
};

/** A live object in a reading. What the reader does with it there is not kept. */
export function Live({ name, state }: { name: string; state: Record<string, unknown> }) {
  const Hand = HANDS[name];
  if (Hand)
    return (
      <div className="plate" data-study="">
        <Hand />
      </div>
    );
  const o = OBJECTS[name];
  return <div className="live">{o.show({ ...(o.first as object), ...state }, () => {})}</div>;
}

/** Sentences as they are written in the text, until the page has come alive and their numbers can be taken in hand. */
export function LiveText({ name, html }: { name: string; html: string }) {
  const [alive, set] = useState(false);
  useEffect(() => set(true), []);
  const Said = SAID[name];
  return alive && Said ? (
    <div className="prose" data-study="">
      <Said />
    </div>
  ) : (
    <Html className="prose" html={html} />
  );
}
