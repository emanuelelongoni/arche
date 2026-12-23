import Mathlib

namespace Arche.Lessons.Undecidable.Universal
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable Encodable Computable


def φ (e : ℕ) := eval (ofNat Code e)

/-- logic.diagonal.universal.proof, step 1. -/
theorem indexOfPart {f : ℕ →. ℕ} (h : Partrec f) : ∃ e, φ e = f := by
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp h)
  exact ⟨encode c, by simpa [φ] using hc⟩

def clock (p : (ℕ × ℕ) × ℕ) :=
  encode (evaln p.2 (ofNat Code p.1.1) p.1.2)

/-- logic.diagonal.universal.proof, step 2. Zero denotes a timeout. -/
theorem timed : Primrec clock ∧
    (∀ e x y, y ∈ φ e x → ∃ k, ∀ t ≥ k, clock ((e,x),t) = y+1) ∧
    (∀ e x, ¬(φ e x).Dom → ∀ t, clock ((e,x),t) = 0) ∧
    (∀ e x t y, clock ((e,x),t) = y+1 → y ∈ φ e x) ∧ Partrec₂ φ := by
  have hp : Primrec clock := Primrec.encode.comp (primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.snd.comp Primrec.fst)))
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · intro e x y h
    obtain ⟨k,hk⟩ := evaln_complete.mp h
    refine ⟨k, fun t ht => ?_⟩
    unfold clock
    rw [show evaln t (ofNat Code e) x = some y from evaln_mono ht hk]
    rfl
  · intro e x h t
    unfold clock
    cases he : evaln t (ofNat Code e) x with
    | none => rfl
    | some y => exact (h (evaln_sound (show y ∈ evaln t (ofNat Code e) x from he)).fst).elim
  · intro e x t y h
    apply evaln_sound (k := t)
    exact encode_injective (show encode (evaln t (ofNat Code e) x) = encode (some y) from h)
  · exact (Partrec.rfindOpt (primrec_evaln.to_comp.comp
      ((snd.pair ((Computable.ofNat Code).comp (fst.comp fst))).pair
        (snd.comp fst))).to₂).of_eq fun p => (eval_eq_rfindOpt (ofNat Code p.1) p.2).symm

theorem universal : Partrec₂ φ := timed.2.2.2.2

/-- logic.diagonal.universal.proof, step 3. Curry pairs a constant with the identity. -/
theorem specializeInput {g : ℕ → ℕ →. ℕ} (h : Partrec₂ g) :
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ x y, φ (s x) y = g x y := by
  obtain ⟨a,ha⟩ := exists_code.mp (Partrec₂.unpaired'.mpr h)
  refine ⟨fun x => encode (a.curry x), Computable.encode.comp
    (primrec₂_curry.comp (Primrec.const a) Primrec.id).to_comp, ?_⟩
  intro x y
  simp [φ, eval_curry, ha, Nat.unpaired]


/-- logic.diagonal.universal.proof. Both properties for the same numbering. -/
theorem numbering :
    (∀ f : ℕ →. ℕ, Partrec f ↔ ∃ e, φ e = f) ∧
    Primrec clock ∧
    (∀ e x y, y ∈ φ e x → ∃ k, ∀ t ≥ k, clock ((e,x),t) = y+1) ∧
    (∀ e x, ¬(φ e x).Dom → ∀ t, clock ((e,x),t) = 0) ∧
    (∀ e x t y, clock ((e,x),t) = y+1 → y ∈ φ e x) ∧ Partrec₂ φ ∧
    (∀ g : ℕ → ℕ →. ℕ, Partrec₂ g →
      ∃ s : ℕ → ℕ, Computable s ∧ ∀ x y, φ (s x) y = g x y) := by
  obtain ⟨a,b,c,d,e⟩ := timed
  refine ⟨fun f => ⟨indexOfPart,?_⟩,a,b,c,d,e,fun _ => specializeInput⟩
  rintro ⟨i,rfl⟩
  exact universal.comp (Computable.const i) Computable.id

end Arche.Lessons.Undecidable.Universal
