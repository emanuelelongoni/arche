/** The height of a magnetic bump, times c, that each law asks for if an electric bump of the height 1 runs with the speed v, in units of c. */
export const asked = (v: number) => ({ third: 1 / v, fourth: v });
/** A bump that is 0 outside of −1 and 1. */
export const bump = (x: number) => (Math.abs(x) < 1 ? (1 - x * x) ** 3 : 0);
