import { memo, type HTMLAttributes, type Ref } from "react";

/** Rendered Markdown. Memoised on its text, so that what a reader has typed into it stays. */
export const Html = memo(
  function Html({ html, ref, ...rest }: { html: string; ref?: Ref<HTMLDivElement> } & HTMLAttributes<HTMLDivElement>) {
    return <div ref={ref} {...rest} dangerouslySetInnerHTML={{ __html: html }} />;
  },
  (a, b) => a.html === b.html,
);
