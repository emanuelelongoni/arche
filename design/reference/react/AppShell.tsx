import Link from "next/link";
import type { CSSProperties, ReactNode } from "react";

export interface BreadcrumbItem {
  label: string;
  href?: string;
}

interface Props {
  children: ReactNode;
  breadcrumb?: BreadcrumbItem[];
  hero?: boolean;
  contour?: boolean;
  todayHref?: string;
}

export function AppShell({
  children,
  breadcrumb,
  hero = false,
  contour = false,
  todayHref = "/",
}: Props) {
  const rootStyle: CSSProperties = {
    minHeight: "100vh",
    background: "var(--air)",
    position: "relative",
  };

  const headerStyle: CSSProperties = {
    position: "sticky",
    top: 0,
    zIndex: 5,
    backdropFilter: "blur(18px) saturate(1.04)",
    WebkitBackdropFilter: "blur(18px) saturate(1.04)",
    background: "var(--glass-fill-warm)",
    borderBottom: "0.5px solid var(--glass-stroke)",
    padding: "14px 28px",
    display: "flex",
    alignItems: "center",
    gap: 24,
    fontFamily: "var(--font-display)",
  };

  const wordmarkStyle: CSSProperties = {
    fontFamily: "var(--font-display)",
    fontStyle: "italic",
    fontSize: 22,
    color: "var(--ink)",
    letterSpacing: "-0.02em",
    textDecoration: "none",
  };

  const crumbWrapStyle: CSSProperties = {
    display: "flex",
    gap: 12,
    alignItems: "baseline",
    fontSize: 14,
    color: "var(--ink-3)",
  };

  const todayLinkStyle: CSSProperties = {
    fontFamily: "inherit",
    fontStyle: "italic",
    color: "var(--ink-3)",
    fontSize: 14,
    textDecoration: "none",
  };

  const bodyStyle: CSSProperties = {
    position: "relative",
    zIndex: 1,
    padding: "40px 24px 96px",
    display: "flex",
    justifyContent: "center",
  };

  const inner: CSSProperties = {
    width: "100%",
    maxWidth: 960,
    display: "flex",
    flexDirection: "column",
    gap: 24,
  };

  return (
    <div className={contour ? "contour-bg" : undefined} style={rootStyle}>
      {hero ? (
        <div
          aria-hidden
          style={{
            position: "absolute",
            inset: "0 0 auto 0",
            height: 360,
            background: "var(--daylight)",
            pointerEvents: "none",
            zIndex: 0,
          }}
        />
      ) : null}

      <header style={headerStyle}>
        <Link href="/" style={wordmarkStyle}>
          Στοιχεῖα
        </Link>

        {breadcrumb && breadcrumb.length > 0 ? (
          <nav style={crumbWrapStyle} aria-label="Breadcrumb">
            {breadcrumb.map((c, i) => (
              <span
                key={`${c.label}-${i}`}
                style={{ display: "inline-flex", gap: 12, alignItems: "baseline" }}
              >
                {i > 0 ? (
                  <span style={{ color: "var(--ink-5)" }}>/</span>
                ) : null}
                {c.href ? (
                  <Link
                    href={c.href}
                    style={{
                      fontStyle: "italic",
                      color: "var(--ink-3)",
                      textDecoration: "none",
                    }}
                  >
                    {c.label}
                  </Link>
                ) : (
                  <span style={{ fontStyle: "italic", color: "var(--ink)" }}>
                    {c.label}
                  </span>
                )}
              </span>
            ))}
          </nav>
        ) : null}

        <div
          style={{
            marginLeft: "auto",
            display: "flex",
            gap: 14,
            alignItems: "center",
          }}
        >
          <Link href={todayHref} style={todayLinkStyle}>
            Today
          </Link>
        </div>
      </header>

      <div style={bodyStyle}>
        <div style={inner}>{children}</div>
      </div>
    </div>
  );
}
