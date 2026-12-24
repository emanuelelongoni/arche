"use client";
// The typed half of the field: a text in which every formula is set where it stands, and shows its
// source while the caret is in it. Loaded when a field is opened, since most pages have none open.
import { defaultKeymap, history, historyKeymap } from "@codemirror/commands";
import { EditorState, StateEffect, StateField, type Extension, type Range } from "@codemirror/state";
import { Decoration, EditorView, keymap, placeholder, WidgetType, type DecorationSet } from "@codemirror/view";
import { useEffect, useLayoutEffect, useRef, type RefObject } from "react";
import { asTyped, piecesOf, pieceToHtml, type Piece } from "../../lib/study/words";

const done = new Map<string, string | null>();
function htmlOf(p: Piece): string | null {
  const key = `${p.display}${p.tex}`;
  let html = done.get(key);
  if (html === undefined) {
    if (done.size > 500) done.clear();
    done.set(key, (html = pieceToHtml(p)));
  }
  return html;
}
class Formula extends WidgetType {
  html: string;
  display: boolean;
  constructor(html: string, display: boolean) {
    super();
    this.html = html;
    this.display = display;
  }
  eq(o: Formula) {
    return o.html === this.html;
  }
  toDOM() {
    const el = document.createElement("span");
    el.className = this.display ? "typed__formula typed__formula--display" : "typed__formula";
    el.innerHTML = this.html;
    return el;
  }
  // A press on a formula puts the caret in it, which opens it.
  ignoreEvent() {
    return false;
  }
}

const focused = StateEffect.define<boolean>();
interface Set {
  on: boolean;
  shown: DecorationSet;
}
function decorate(state: EditorState, on: boolean): DecorationSet {
  const marks: Range<Decoration>[] = [];
  const { from, to } = state.selection.main;
  for (const p of piecesOf(state.doc.toString())) {
    if (on && from <= p.to && to >= p.from) {
      marks.push(Decoration.mark({ class: "typed__open" }).range(p.from, p.to));
      continue;
    }
    const html = htmlOf(p);
    if (html) marks.push(Decoration.replace({ widget: new Formula(html, p.display) }).range(p.from, p.to));
  }
  return Decoration.set(marks);
}
const formulas = StateField.define<Set>({
  create: (state) => ({ on: false, shown: decorate(state, false) }),
  update(was, tr) {
    let on = was.on;
    for (const e of tr.effects) if (e.is(focused)) on = e.value;
    return tr.docChanged || tr.selection || on !== was.on ? { on, shown: decorate(tr.state, on) } : was;
  },
  provide: (f) => EditorView.decorations.from(f, (s) => s.shown),
});

/** Inside marked mathematics, Tab goes to the next empty place, and then out of it. Anywhere else it leaves the field, as it should. */
function nextPlace(view: EditorView): boolean {
  const { state } = view;
  const at = state.selection.main.head;
  const text = state.doc.toString();
  const p = piecesOf(text).find((q) => q.from < at && at < q.to && /^[$\\]/.test(text.slice(q.from)));
  if (!p) return false;
  const end = p.to - (/^(\$\$|\\)/.test(text.slice(p.from)) ? 2 : 1);
  const empty = /\{\}|&\s*(?=[&\\])/g;
  empty.lastIndex = at;
  const m = empty.exec(text.slice(0, end));
  view.dispatch({ selection: { anchor: m ? m.index + 1 : p.to }, scrollIntoView: true });
  return true;
}

export interface TypedHandle {
  /** Puts a sign at the caret. */
  sign: (s: string) => void;
  /** Puts a form there, with the caret in its first place, and dollars around it where there are none. */
  form: (tex: string) => void;
}
interface Props {
  value: string;
  onChange: (s: string) => void;
  onDone?: () => void;
  placeholder: string;
  label: string;
  focus?: boolean;
  lines: number;
  hold: RefObject<TypedHandle | null>;
}

export default function Typed(props: Props) {
  const box = useRef<HTMLDivElement>(null);
  const view = useRef<EditorView | null>(null);
  const now = useRef(props);
  useLayoutEffect(() => {
    now.current = props;
  });
  useEffect(() => {
    const p = now.current;
    const leave = () => (now.current.onDone ? (now.current.onDone(), true) : false);
    const extensions: Extension[] = [
      formulas,
      history(),
      keymap.of([{ key: "Escape", run: leave, stopPropagation: true }, { key: "Mod-Enter", run: leave }, { key: "Tab", run: nextPlace }, ...historyKeymap, ...defaultKeymap]),
      EditorView.lineWrapping,
      placeholder(p.placeholder),
      EditorView.contentAttributes.of({ "aria-label": p.label, "aria-multiline": "true", spellcheck: "false", autocorrect: "off", autocapitalize: "off", style: `min-height: ${p.lines * 1.5}em` }),
      EditorView.focusChangeEffect.of((_, on) => focused.of(on)),
      EditorView.updateListener.of((u) => {
        if (!u.docChanged) return;
        const text = u.state.doc.toString();
        if (u.transactions.some((t) => t.isUserEvent("input.type")) && !u.view.composing) {
          const caret = u.state.selection.main.head;
          const turned = asTyped(text, caret);
          if (turned) {
            let from = 0;
            while (from < caret && text[from] === turned.text[from]) from++;
            u.view.dispatch({ changes: { from, to: caret, insert: turned.text.slice(from, turned.caret) }, selection: { anchor: turned.caret }, userEvent: "input.complete" });
            return;
          }
        }
        if (text !== now.current.value) now.current.onChange(text);
      }),
    ];
    const v = new EditorView({ parent: box.current!, state: EditorState.create({ doc: p.value, selection: { anchor: p.value.length }, extensions }) });
    view.current = v;
    if (p.focus) v.focus();
    p.hold.current = {
      sign(s) {
        v.dispatch(v.state.replaceSelection(s), { userEvent: "input", scrollIntoView: true });
        v.focus();
      },
      form(tex) {
        const { from, to } = v.state.selection.main;
        const text = v.state.doc.toString();
        const inside = (text.slice(0, from).match(/\$/g)?.length ?? 0) % 2 === 1;
        // What is selected fills the first place.
        const [a, b] = tex.split("|");
        const start = (inside ? "" : "$") + a + text.slice(from, to);
        v.dispatch({ changes: { from, to, insert: `${start}${b}${inside ? "" : "$"}` }, selection: { anchor: from + start.length }, userEvent: "input", scrollIntoView: true });
        v.focus();
      },
    };
    return () => {
      p.hold.current = null;
      view.current = null;
      v.destroy();
    };
  }, []);
  // What was changed elsewhere, in another window or by bringing back a copy.
  useEffect(() => {
    const v = view.current;
    if (v && v.state.doc.toString() !== props.value) v.dispatch({ changes: { from: 0, to: v.state.doc.length, insert: props.value } });
  }, [props.value]);
  return <div ref={box} className="typed" />;
}
