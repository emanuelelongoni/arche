// Who has what a model does for readers: the review of an answer and the reading of handwriting.

/** Until the reviewer has been measured, only the readers whose addresses stand in REVIEW_READERS have it. */
export const invited = (email: string) => (process.env.REVIEW_READERS ?? "").toLowerCase().split(/[\s,]+/).includes(email.toLowerCase());
export const connected = () => !!process.env.ANTHROPIC_API_KEY;
