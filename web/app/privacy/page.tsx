import type { Metadata } from "next";
import Link from "next/link";
import { Header } from "../../components/Mark";
import { ANSWERS_FOR_IT } from "../../lib/site";

export const metadata: Metadata = { title: "Privacy" };

/** What GDPR, Article 13, asks to be told, in the order in which a reader would ask. Whoever changes what is stored, sent or kept changes this too. */
export default function PrivacyPage() {
  return (
    <>
      <Header />
      <main className="page">
        <h1 className="t-h1">Privacy</h1>
        <div className="prose">
          <p>You can read everything here without telling us who you are. There is no advertising, nothing is sold, and no cookie follows you.</p>

          <h2>If you only read</h2>
          <p>
            What you write or answer without an account stays in your browser and is not sent to us, unless you ask for something that needs the server. Our host, Vercel, sees the address of your connection, as every host must to send you a page. It also counts visits and measures speed for us, without cookies: which page, when, from which country and city, with what kind of device and browser, and which site led to it. With a page it notes how fast it came and answered to a touch, in steps such as “under a second”, and if something broke, which part of our program it was, never what you wrote. None of that is tied to you, and what recognises you as the same visitor is thrown away after 24 hours. If your browser tells sites not to track you (Global Privacy Control or Do Not Track), nothing of this is counted. What you type into the search goes to our server to be answered, and we do not store it.
          </p>

          <h2>If you have an account</h2>
          <p>
            We keep your email address, to sign you in, and what you write, answer and keep, so that you have it on all your devices. One cookie remembers that you are signed in. We need these to give you the account, and you are free not to have one. The people who run the site can technically reach the database, and look at what you wrote only if you ask for help or something is broken. That holds for your comments and highlights too: no other reader sees them, and neither do those who edit the texts, unless they also run the site.
          </p>
          <p>It stays until you delete it. Every night a copy of all accounts is put away in case of an accident, and each copy is thrown away after 30 days, so what you delete is gone from those too by then. If you delete only what you wrote, a list of which pages and whiteboards there were stays with the account, without what was on them, so that your other devices delete them too.</p>

          <h2>If you ask for a review, or have your handwriting read</h2>
          <p>
            Then, and only then, your answer, or a picture of your handwriting, goes to Anthropic, whose model reads it. Your name and address are not sent, so do not write them into the answer. Anthropic does not train models on it, and deletes it within 30 days, except where it must keep it longer by law or to enforce its rules against misuse. We keep the review with your account.
          </p>

          <h2>If you let an assistant see your study</h2>
          <p>
            Only if you connect an assistant of your choice, such as Claude, and allow it, does it get what you did here when it asks: your answers and when you gave them, what is proposed to you, your aim, what you seem to know, the last things you wrote, and what reviews said. It does not get your comments and highlights on a page. We do not give it your name or address. We keep which assistants you let in, since when, and when each last asked. What it gets goes to the company behind it, which is then responsible for it under its own terms. You can end the access at any time in <Link href="/account">your account</Link>, but what the assistant has already seen stays with that company.
          </p>

          <h2>If you report a mistake</h2>
          <p>We keep what you write, the passage and the page, but not who you are. A code made from your connection's address stops floods of reports and is taken away with the first report of the next day.</p>

          <h2>If you are an editor</h2>
          <p>Editors are the few people who have been asked to comment on the texts. We keep that you are one, and your comments with the passage and the page. The other editors see them with your address. They are given to an AI model of Anthropic, which works on the texts, without your address. It notes for itself what it did: the number of the comment, the page and in a few words what was asked, not who asked. Deleting your account deletes the comments, and these notes stay.</p>

          <h2>Who works for us</h2>
          <ul>
            <li>Vercel: the site, the counting of visits, the nightly copies.</li>
            <li>Neon, a company of Databricks: the accounts, the database, and the emails with the codes.</li>
            <li>Anthropic: the reviews, the reading of handwriting, and the work on the comments of editors.</li>
          </ul>
          <p>They act on our instructions. They or companies behind them are in the United States, and data that goes there does so under the contract terms that the European Commission has approved for it.</p>

          <h2>Your rights</h2>
          <p>
            <Link href="/account">Your account</Link> lets you delete what you wrote, or the whole account, at once. <Link href="/desk">Your desk</Link> gives you a copy of what you wrote as a file. You can also ask us what we have about you, to correct it, to delete it, to use it less, or to hand it over, and you can object to its use. If you think we do wrong, you can complain to the data protection authority of your country. No decision about you is left to a machine.
          </p>
          <p className="quiet">For those who want the law: accounts and reviews rest on Article 6(1)(b) of the GDPR, the service you ask for. Running the site safely, counting visits, reports and the nightly copies rest on Article 6(1)(f), our interest in a site that works and keeps your work.</p>

          <h2>Who we are</h2>
          {ANSWERS_FOR_IT ? (
            <p>
              {ANSWERS_FOR_IT.name} is responsible for this site. Write to <a href={`mailto:${ANSWERS_FOR_IT.contact}`}>{ANSWERS_FOR_IT.contact}</a>.
            </p>
          ) : (
            <p>The name and the address of whoever is responsible are still to be put here. Until they are, accounts are meant only for the people who are building Archē.</p>
          )}
        </div>
      </main>
    </>
  );
}
