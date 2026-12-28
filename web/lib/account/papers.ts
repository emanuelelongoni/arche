// What a browser and the account say to each other: POST /api/papers.
import type { Paper } from "../study/store";

/** A record to be kept, or null for one thrown away, and the version it was made from (0 for none). */
export interface Sent {
  id: string;
  version: number;
  paper: Paper | null;
}
export interface Question {
  /** Who the browser believes is signed in. */
  reader: string;
  /** The form of its records, VERSION of backup.ts. */
  form: number;
  /** The last version it has read. */
  since: number;
  /** Which life of the account that was in. It has a new one when a nightly copy was brought back. */
  life?: number;
  send: Sent[];
}
export interface Reply {
  /** What is now kept, and as which version. What was changed elsewhere in the meantime is not, and comes under papers. */
  taken: { id: string; version: number }[];
  /** Ids of records that could not be read. */
  bad: string[];
  /** What has changed since, in the order of the versions. */
  papers: Sent[];
  cursor: number;
  /** There is more to read than fits in one answer. */
  more: boolean;
}
