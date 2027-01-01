import { kept } from "../kit";

/** The diameter with which the reader played last. */
export const own = kept<{ m: number | null }>({ m: null });
