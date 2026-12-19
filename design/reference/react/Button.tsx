import Link from "next/link";
import type { ButtonHTMLAttributes, ReactNode } from "react";

type Kind = "primary" | "secondary" | "quiet" | "link";

interface CommonProps {
  kind?: Kind;
  children: ReactNode;
  className?: string;
}

type ButtonProps = CommonProps &
  Omit<ButtonHTMLAttributes<HTMLButtonElement>, "className" | "children"> & {
    href?: undefined;
  };

type LinkProps = CommonProps & {
  href: string;
};

function classFor(kind: Kind, extra?: string) {
  const base = ["btn"];
  if (kind === "primary") base.push("btn--primary");
  else if (kind === "quiet") base.push("btn--quiet");
  else if (kind === "link") base.push("btn--link");
  if (extra) base.push(extra);
  return base.join(" ");
}

export function Button(props: ButtonProps | LinkProps) {
  const { kind = "secondary", children, className } = props;
  const klass = classFor(kind, className);

  if ("href" in props && props.href !== undefined) {
    return (
      <Link href={props.href} className={klass}>
        {children}
      </Link>
    );
  }

  const { kind: _ignored, children: _c, className: _cn, ...rest } = props as ButtonProps;
  void _ignored;
  void _c;
  void _cn;
  return (
    <button className={klass} {...rest}>
      {children}
    </button>
  );
}
