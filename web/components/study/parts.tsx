"use client";
// What one writes with, fetched when somebody writes and not with every page: the fields, KaTeX, the things on a page.
import { hasPencil } from "../../lib/study/tool";
import { later } from "../later";

const field = <div className="typed typed--wait" />;
export const Typed = later(() => import("./Typed").then((m) => m.default), field);
export const AnswerPlace = later(() => import("./AnswerPlace").then((m) => m.default), field);
export const Layer = later(() => import("./Layer").then((m) => m.Layer));
export const Card = later(() => import("./Card").then((m) => m.Card));
export const Marks = later(() => import("./Marks").then((m) => m.Marks));
export const Remark = later(() => import("./Remark").then((m) => m.Remark), field);
export const ObjectMenu = later(() => import("./ObjectMenu").then((m) => m.default));

/** Somebody is about to answer. */
export const answering = () => {
  void AnswerPlace.ahead();
  if (!hasPencil()) void Typed.ahead();
};
/** Everything, so that one can also write without a connection. */
export const everything = () => Promise.all([Layer, Typed, AnswerPlace, Card, ObjectMenu, Marks, Remark].map((x) => x.ahead()));
