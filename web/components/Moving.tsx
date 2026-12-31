import { sheet } from "../lib/sheets";
import type { Treatise } from "../lib/treatises";
import { ReadingBar } from "./study/ReadingBar";
import { Header } from "./Mark";
import { Scene, Signs } from "./Scene";

/** A page of the higher levels: one argument, or one history, beside one scene that the text moves. */
export function Moving({ t, kind }: { t: Treatise; kind: "treatise" | "subject" | "arc" | "turn" }) {
  return (
    <div className={`treatise ${sheet("treatise", t.name)}`} data-style={t.name}>
      <Header immersive />
      <main>
        <Signs>
          <Scene name={t.name}>
            <section className="part">
              <div className="words">
                <p className="inq">{kind === "arc" ? "An arc" : kind === "turn" ? "A turn of the atlas" : `A ${kind}`}</p>
                <h1>{t.title}</h1>
                <p className="ask">{t.question}</p>
                <div dangerouslySetInnerHTML={{ __html: t.opening }} />
              </div>
            </section>
            {t.sections.map((s) => (
              <section key={s.title} className="part">
                <div className="words">
                  {s.question && <p className="inq">{s.question}</p>}
                  <h2>{s.title}</h2>
                  <div dangerouslySetInnerHTML={{ __html: s.html }} />
                </div>
              </section>
            ))}
          </Scene>
        </Signs>
        <ReadingBar />
      </main>
    </div>
  );
}
