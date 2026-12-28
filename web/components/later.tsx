"use client";

import { useCallback, useEffect, useState, type ComponentType, type ReactNode } from "react";

/**
 * A part of a page that is fetched when it is needed. Unlike next/dynamic it can be asked for ahead, and where the
 * connection fails it says so and tries again, instead of taking the page down with it.
 */
export function later<P extends object>(load: () => Promise<ComponentType<P>>, wait: ReactNode = null) {
  let got: ComponentType<P> | null = null;
  let going: Promise<ComponentType<P>> | null = null;
  const fetch = () =>
    (going ??= load().then(
      (c) => (got = c),
      (e: unknown) => {
        going = null;
        throw e;
      },
    ));
  /** Fetches it because it is likely to be needed. */
  const ahead = () => fetch().then(() => {}, () => {});
  /** Whether it is here. It is fetched as soon as `needed`, and again when a lost connection comes back. */
  const useHere = (needed: boolean) => {
    const [here, set] = useState(!!got);
    const [failed, fail] = useState(false);
    const again = useCallback(() => {
      fail(false);
      fetch().then(() => set(true), () => fail(true));
    }, []);
    useEffect(() => {
      if (needed && !here) again();
    }, [needed, here, again]);
    useEffect(() => {
      if (!failed) return;
      addEventListener("online", again);
      return () => removeEventListener("online", again);
    }, [failed, again]);
    return { here, failed, again };
  };
  function Show(props: P) {
    const { here, failed, again } = useHere(true);
    const Part = here ? got : null;
    if (Part) return <Part {...props} />;
    if (!failed) return wait;
    return (
      <p className="quiet" role="status">
        This part could not be fetched.{" "}
        <button type="button" className="drill__link" onClick={again}>
          Try again
        </button>
      </p>
    );
  }
  return { Show, ahead, useHere };
}
