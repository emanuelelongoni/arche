"use client";

import Link from "next/link";
import type { ReactNode } from "react";
import type { Post } from "../../lib/days/days";
import { sheet } from "../../lib/sheets";

/** What all posts have in common: the picture, and beside it the words, what there is to do, and the way to the reading. */
export function Stage({ post, art, children, className = "" }: { post: Post; art: ReactNode; children?: ReactNode; className?: string }) {
  return (
    <section className={`stage stage--${post.id} ${sheet("day", post.id)} ${className}`} data-style={post.id} aria-labelledby="of-the-day">
      <div className="stage__art">{art}</div>
      <div className="stage__say">
        <h1 id="of-the-day">{post.title}</h1>
        <p>{post.say}</p>
        {children}
        <Link href={post.read.href} prefetch={false} className="stage__read">
          {post.read.text}
        </Link>
      </div>
    </section>
  );
}

export interface PostProps {
  post: Post;
}
