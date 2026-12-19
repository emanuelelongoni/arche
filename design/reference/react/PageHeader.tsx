import type { CSSProperties, ReactNode } from "react";

export function Eyebrow({
  children,
  color,
}: {
  children: ReactNode;
  color?: string;
}) {
  const style: CSSProperties | undefined = color ? { color } : undefined;
  return (
    <div className="t-eyebrow" style={style}>
      {children}
    </div>
  );
}

export function H1({ children }: { children: ReactNode }) {
  return <h1 className="t-h1">{children}</h1>;
}

export function Numeral({
  children,
  color,
}: {
  children: ReactNode;
  color?: string;
}) {
  const style: CSSProperties = {
    fontFamily: "var(--font-mono)",
    fontSize: 13,
    fontWeight: 500,
    color: color ?? "var(--ink-4)",
    letterSpacing: 0,
  };
  return <span style={style}>{children}</span>;
}

export function Keyline({ color = "var(--canopy)" }: { color?: string }) {
  return (
    <span
      className="keyline"
      style={{ background: color }}
      aria-hidden
    />
  );
}

interface PageHeaderProps {
  eyebrow?: ReactNode;
  title: ReactNode;
  numeral?: ReactNode;
  keyColor?: string;
  right?: ReactNode;
}

export function PageHeader({
  eyebrow,
  title,
  numeral,
  keyColor,
  right,
}: PageHeaderProps) {
  return (
    <header
      style={{
        display: "flex",
        justifyContent: "space-between",
        alignItems: "flex-start",
        gap: 16,
        marginBottom: 32,
      }}
    >
      <div style={{ flex: 1, minWidth: 0 }}>
        {numeral ? (
          <div style={{ marginBottom: 6 }}>
            <Numeral>{numeral}</Numeral>
          </div>
        ) : null}
        {eyebrow ? <Eyebrow color={keyColor}>{eyebrow}</Eyebrow> : null}
        <H1>{title}</H1>
      </div>
      {right}
    </header>
  );
}
