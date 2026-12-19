import type { CSSProperties, ReactNode } from "react";

interface Props {
  children: ReactNode;
  glass?: boolean;
  frozen?: boolean;
  padding?: number | string;
  style?: CSSProperties;
  className?: string;
}

export function Pane({
  children,
  glass = false,
  frozen = false,
  padding,
  style,
  className,
}: Props) {
  const classes = ["pane"];
  if (!glass) classes.push("pane--solid");
  if (frozen) classes.push("pane--frozen");
  if (className) classes.push(className);

  const inline: CSSProperties = { ...style };
  if (padding !== undefined) inline.padding = padding;

  return (
    <div className={classes.join(" ")} style={inline}>
      {children}
    </div>
  );
}
