import Mathlib.Computability.RE
import Mathlib.Tactic

/-!
# Searching through all proofs

Words are finite lists of letters of an alphabet `α`. "A program" is a computable or a partial
computable function in the sense of Mathlib, which needs a coding of the letters by numbers
(`Primcodable α`). Every alphabet `Fin q` has one; that the alphabet is finite is not used.
-/

namespace Arche.Lessons.Next.N8Truth.Listing

open Encodable

variable {α : Type} [Primcodable α]

/-- The word `s` is a sentence that has a proof. -/
def Provable (Sent : List α → Prop) (IsProof : List α → List α → Prop) (s : List α) : Prop :=
  Sent s ∧ ∃ d, IsProof d s

/-- Step 1. For the `n`-th pair `(d, s)`, check whether `s` is a sentence and `d` a proof of it. If so,
write down `s`. -/
def write (sent : List α → Bool) (proof : List α × List α → Bool) (n : ℕ) : Option (List α) :=
  (decode (α := List α × List α) n).bind fun x => bif sent x.2 && proof x then some x.2 else none

theorem write_computable {sent : List α → Bool} {proof : List α × List α → Bool}
    (hs : Computable sent) (hp : Computable proof) : Computable (write sent proof) := by
  have h2 : Computable fun y : ℕ × (List α × List α) => y.2.2 := Computable.snd.comp Computable.snd
  have h : Computable fun y : ℕ × (List α × List α) => sent y.2.2 && proof y.2 :=
    Primrec.and.to_comp.comp (hs.comp h2) (hp.comp Computable.snd)
  exact Computable.option_bind Computable.decode
    (Computable.cond h (Computable.option_some.comp h2) (Computable.const none)).to₂

/-- Each provable sentence is written down at some time, and nothing else is. -/
theorem write_iff {sent : List α → Bool} {proof : List α × List α → Bool} (s : List α) :
    (∃ n, write sent proof n = some s) ↔
      Provable (fun s => sent s = true) (fun d s => proof (d, s) = true) s := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨⟨d, t⟩, -, h⟩ := Option.bind_eq_some_iff.mp hn
    cases hc : sent t && proof (d, t) with
    | false => simp [hc] at h
    | true =>
      obtain rfl : t = s := by simpa [hc] using h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      exact ⟨h1, d, h2⟩
  · rintro ⟨hs, d, hd⟩
    exact ⟨encode (d, s), by simp [write, hs, hd]⟩

/-- Step 2, one check: whether the `n`-th word is a proof of `s` or a proof of `t`. -/
def check (proof : List α × List α → Bool) (x : List α × List α) (n : ℕ) : Option Bool :=
  (decode (α := List α) n).bind fun d =>
    bif proof (d, x.1) then some true else bif proof (d, x.2) then some false else none

theorem check_computable {proof : List α × List α → Bool} (hp : Computable proof) :
    Computable₂ (check proof) := by
  have hd : Computable fun y : ((List α × List α) × ℕ) × List α => y.2 := Computable.snd
  have hx : Computable fun y : ((List α × List α) × ℕ) × List α => y.1.1 :=
    Computable.fst.comp Computable.fst
  exact Computable.option_bind (Computable.decode.comp Computable.snd)
    (Computable.cond (hp.comp (hd.pair (Computable.fst.comp hx))) (Computable.const (some true))
      (Computable.cond (hp.comp (hd.pair (Computable.snd.comp hx))) (Computable.const (some false))
        (Computable.const none))).to₂

/-- Step 2, the search through all words `d`. -/
def search (proof : List α × List α → Bool) (x : List α × List α) : Part Bool :=
  Nat.rfindOpt (check proof x)

/-- What the search answers is based on a proof that it has found. -/
theorem search_sound {proof : List α × List α → Bool} {s t : List α} {b : Bool}
    (h : b ∈ search proof (s, t)) :
    (b = true ∧ ∃ d, proof (d, s) = true) ∨ (b = false ∧ ∃ d, proof (d, t) = true) := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec h
  obtain ⟨d, -, hd⟩ := Option.bind_eq_some_iff.mp hn
  cases h1 : proof (d, s) with
  | true => exact Or.inl ⟨by simpa [h1] using hd.symm, d, h1⟩
  | false =>
    cases h2 : proof (d, t) with
    | true => exact Or.inr ⟨by simpa [h1, h2] using hd.symm, d, h2⟩
    | false => simp [h1, h2] at hd

/-- The search ends if and only if one of the two has a proof. -/
theorem search_ends {proof : List α × List α → Bool} {s t : List α} :
    (search proof (s, t)).Dom ↔ (∃ d, proof (d, s) = true) ∨ ∃ d, proof (d, t) = true := by
  constructor
  · intro h
    exact (search_sound (Part.get_mem h)).imp And.right And.right
  · intro h
    refine Nat.rfindOpt_dom.mpr ?_
    rcases h with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact ⟨encode d, true, by simp [check, hd]⟩
    · cases h1 : proof (d, s) with
      | true => exact ⟨encode d, true, by simp [check, h1]⟩
      | false => exact ⟨encode d, false, by simp [check, h1, hd]⟩

/-- Step 2, the whole program: for a sentence `s` compute the denial `t` and search. A word that is no
sentence has no proof. -/
def answer (sent : List α → Bool) (proof : List α × List α → Bool) (bar : List α →. List α)
    (s : List α) : Part Bool :=
  bif sent s then (bar s).bind fun t => search proof (s, t) else Part.some false

theorem answer_partrec {sent : List α → Bool} {proof : List α × List α → Bool}
    {bar : List α →. List α} (hs : Computable sent) (hp : Computable proof) (hb : Partrec bar) :
    Partrec (answer sent proof bar) :=
  Partrec.cond hs (hb.bind (Partrec.rfindOpt (check_computable hp)).to₂)
    (Computable.const false).partrec

/-- **logic.truth.listing.proof.** Let programs decide which words are sentences, compute for each
sentence `s` a sentence `bar s` (on other words this program need not stop), and decide for two words
`d`, `s` whether `d` is a proof of `s`.

(a) A program goes through `n = 0, 1, 2, …` and writes down some words: exactly the sentences with a
proof. In particular this set is recursively enumerable.

(b) If for every sentence `s` exactly one of `s` and `bar s` has a proof, a program decides which words
are sentences that have a proof. -/
theorem listing (Sent : List α → Prop) (IsProof : List α → List α → Prop) (bar : List α →. List α)
    (hSent : ComputablePred Sent) (hbar : Partrec bar)
    (hdenial : ∀ s, Sent s → ∃ t ∈ bar s, Sent t)
    (hProof : ComputablePred fun x : List α × List α => IsProof x.1 x.2) :
    ((∃ f : ℕ → Option (List α), Computable f ∧
        ∀ s, (∃ n, f n = some s) ↔ Provable Sent IsProof s) ∧
      REPred (Provable Sent IsProof)) ∧
    ((∀ s, Sent s → ∀ t ∈ bar s,
        (Provable Sent IsProof s ∧ ¬ Provable Sent IsProof t) ∨
          (Provable Sent IsProof t ∧ ¬ Provable Sent IsProof s)) →
      ComputablePred (Provable Sent IsProof)) := by
  classical
  obtain ⟨sent, hs, rfl⟩ := ComputablePred.computable_iff.mp hSent
  obtain ⟨proof, hp, hpe⟩ := ComputablePred.computable_iff.mp hProof
  obtain rfl : IsProof = fun d s => proof (d, s) = true := by
    funext d s
    exact congrFun hpe (d, s)
  have hw := write_computable hs hp
  refine ⟨⟨⟨_, hw, write_iff⟩, ?_⟩, fun hone => ?_⟩
  · -- wait until `s` is written down
    have hf : Computable₂ fun (s : List α) (n : ℕ) =>
        (write sent proof n).bind fun t => bif decide (t = s) then some () else none := by
      have he : Computable fun y : (List α × ℕ) × List α => decide (y.2 = y.1.1) :=
        (Primrec.eq (α := List α)).decide.to_comp.comp Computable.snd
          (Computable.fst.comp Computable.fst)
      exact Computable.option_bind (hw.comp Computable.snd) (Computable.cond he
        (Computable.const (some ())) (Computable.const none)).to₂
    refine (Partrec.rfindOpt hf).dom_re.of_eq fun s => ?_
    rw [Nat.rfindOpt_dom, ← write_iff]
    refine exists_congr fun n => ⟨?_, fun h => ⟨(), by simp [h]⟩⟩
    rintro ⟨_, h⟩
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    by_cases e : t = s
    · rw [ht, e]
    · simp [e] at h
  · refine ComputablePred.computable_iff.mpr ⟨fun s => decide
      (Provable (fun s => sent s = true) (fun d s => proof (d, s) = true) s),
      (answer_partrec hs hp hbar).of_eq_tot fun s => ?_, by simp⟩
    cases hc : sent s with
    | false =>
      have hno : ¬ Provable (fun s => sent s = true) (fun d s => proof (d, s) = true) s :=
        fun h => absurd h.1 (by simp [hc])
      simp [answer, hc, hno]
    | true =>
      obtain ⟨t, ht, hst⟩ := hdenial s hc
      have h1 := hone s hc t ht
      -- one of the two has a proof, so the search ends
      have hends : (search proof (s, t)).Dom := search_ends.mpr (h1.imp (·.1.2) (·.1.2))
      have hans : (search proof (s, t)).get hends ∈ answer sent proof bar s := by
        simp only [answer, hc, Bool.cond_true]
        exact Part.mem_bind ht (Part.get_mem hends)
      convert hans using 1
      rcases search_sound (Part.get_mem hends) with ⟨hb, hd⟩ | ⟨hb, hd⟩
      · -- the proof found is one of `s`
        rw [hb]
        exact decide_eq_true ⟨hc, hd⟩
      · -- the proof found is one of the denial, so `s` has none
        rw [hb]
        refine decide_eq_false fun h => ?_
        rcases h1 with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact h2 ⟨hst, hd⟩
        · exact h2 h

end Arche.Lessons.Next.N8Truth.Listing
