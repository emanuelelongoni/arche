"use client";

import type { CSSProperties, ReactNode } from "react";

interface Props {
  percentage: number;
  size?: number;
  stroke?: number;
  color?: string;
  trackColor?: string;
  ariaLabel?: string;
  children?: ReactNode;
}

export function ProgressCircle({
  percentage,
  size = 76,
  stroke = 2,
  color = "var(--canopy)",
  trackColor = "var(--rule)",
  ariaLabel,
  children,
}: Props) {
  const safe = Math.max(0, Math.min(100, Math.round(percentage)));
  const radius = (size - stroke) / 2;
  const circumference = 2 * Math.PI * radius;
  const dashOffset = circumference * (1 - safe / 100);

  const wrapperStyle: CSSProperties = {
    position: "relative",
    display: "inline-flex",
    alignItems: "center",
    justifyContent: "center",
    width: size,
    height: size,
  };

  const labelStyle: CSSProperties = {
    position: "absolute",
    fontFamily: "var(--font-display)",
    fontStyle: "italic",
    fontSize: 17,
    fontWeight: 400,
    color: "var(--ink)",
  };

  return (
    <span
      role="img"
      aria-label={ariaLabel ?? `${safe}% complete`}
      style={wrapperStyle}
    >
      <svg
        width={size}
        height={size}
        viewBox={`0 0 ${size} ${size}`}
        style={{ transform: "rotate(-90deg)" }}
        aria-hidden
      >
        <circle
          cx={size / 2}
          cy={size / 2}
          r={radius}
          fill="none"
          stroke={trackColor}
          strokeWidth={stroke}
        />
        <circle
          cx={size / 2}
          cy={size / 2}
          r={radius}
          fill="none"
          stroke={color}
          strokeWidth={stroke}
          strokeLinecap="round"
          strokeDasharray={circumference}
          strokeDashoffset={dashOffset}
          style={{
            transition: "stroke-dashoffset 480ms cubic-bezier(.22,.36,.16,1)",
          }}
        />
      </svg>
      <span style={labelStyle}>{children ?? safe}</span>
    </span>
  );
}
