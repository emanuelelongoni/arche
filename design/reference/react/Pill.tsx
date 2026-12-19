import type { CSSProperties, ReactNode } from "react";
import { SUBJECT_KEYS, type SubjectId } from "./tokens";

type Tone = "neutral" | "accent" | "key";

interface Props {
  tone?: Tone;
  subject?: SubjectId;
  children: ReactNode;
}

export function Pill({ tone = "neutral", subject, children }: Props) {
  const classes = ["pill"];
  if (tone === "accent") classes.push("pill--accent");
  else if (tone === "key") classes.push("pill--key");

  let style: CSSProperties | undefined;
  if (tone === "key" && subject) {
    const key = SUBJECT_KEYS[subject];
    style = { color: key.color, background: key.soft };
  }

  return (
    <span className={classes.join(" ")} style={style}>
      {children}
    </span>
  );
}
