import Arche.Lessons.Undecidable.Listable

/-! Honest testers for the halting problem and their blind spots. -/

namespace Arche.Lessons.Next.N8Self.BlindSpot

open Arche.Lessons.Undecidable
open Universal Halting Listable Computable

/-- A tester `h` is honest if `h x = 0` holds only for `x` for which `φ x x` is not defined. -/
def Honest (h : ℕ →. ℕ) : Prop := ∀ x, 0 ∈ h x → ¬ (φ x x).Dom

/-- Step 1. The partial function `g (i, x)`: run `φ i x`; if the value is `0`, answer `0`,
and otherwise run for ever. -/
def g (i x : ℕ) : Part ℕ := (φ i x).bind fun v => cond (decide (v = 0)) (Part.some 0) Part.none

theorem g_partrec : Partrec₂ g :=
  universal.bind (Partrec.cond (Primrec.eq.decide.to_comp.comp snd (Computable.const 0))
    (Computable.const 0).partrec Partrec.none).to₂

theorem g_dom (i x : ℕ) : (g i x).Dom ↔ 0 ∈ φ i x := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨v, hv, h⟩ := Part.mem_bind_iff.mp hy
    by_cases h0 : v = 0
    · exact h0 ▸ hv
    · simp [h0] at h
  · intro h
    exact ⟨0, Part.mem_bind_iff.mpr ⟨0, h, by simp⟩⟩

/-- Step 1. The number of the program `g (i, ·)` can be computed from `i`. -/
theorem exists_b : ∃ b : ℕ → ℕ, Computable b ∧ ∀ i x, φ (b i) x = g i x :=
  specializeInput g_partrec

variable {b : ℕ → ℕ}

/-- Step 2. The value of `φ v` at `v = b i` is defined exactly if `φ i v = 0`. -/
theorem dom_iff (hb : ∀ i x, φ (b i) x = g i x) (i : ℕ) :
    (φ (b i) (b i)).Dom ↔ 0 ∈ φ i (b i) := by
  rw [hb]; exact g_dom i (b i)

/-- Step 2, part (a). -/
theorem blind (hb : ∀ i x, φ (b i) x = g i x) (i : ℕ) (hi : Honest (φ i)) :
    ¬ (φ (b i) (b i)).Dom ∧ 0 ∉ φ i (b i) := by
  have no : 0 ∉ φ i (b i) := fun h => hi _ h ((dom_iff hb i).mpr h)
  exact ⟨fun d => no ((dom_iff hb i).mp d), no⟩

/-- The tester `h` with the new answer `0` at the one place `v`. -/
def improve (h : ℕ →. ℕ) (v : ℕ) : ℕ →. ℕ := fun x => if x = v then Part.some 0 else h x

theorem improve_self (h : ℕ →. ℕ) (v : ℕ) : improve h v v = Part.some 0 := by simp [improve]

theorem improve_of_ne (h : ℕ →. ℕ) {v x : ℕ} (e : x ≠ v) : improve h v x = h x := by
  simp [improve, e]

/-- Step 3. One value of a computable partial function is changed. -/
theorem improve_partrec {h : ℕ →. ℕ} (hh : Partrec h) (v : ℕ) :
    Partrec (improve h v) := by
  refine (Partrec.cond (Primrec.eq.decide.to_comp.comp Computable.id (Computable.const v))
    (Computable.const 0).partrec hh).of_eq fun x => ?_
  by_cases hx : x = v <;> simp [improve, hx]

/-- Step 3. If the new answer is right, the improved tester is honest. -/
theorem improve_honest {h : ℕ →. ℕ} (hh : Honest h) {v : ℕ} (hv : ¬ (φ v v).Dom) :
    Honest (improve h v) := by
  intro x hx
  by_cases e : x = v
  · exact e ▸ hv
  · rw [improve_of_ne h e] at hx
    exact hh x hx

/-- logic.self.blind-spot.proof. One total computable `b` serves all honest testers `h = φ i`.
(a) `φ v v` is not defined for `v = b i`, and `h v` is not `0`. (b) The tester `h'` with the
answer `0` at `v` is a computable partial function and honest, and for each of its numbers `i'`
the blind spot `b i'` is different from `v`. -/
theorem blind_spot : ∃ b : ℕ → ℕ, Computable b ∧
    ∀ (h : ℕ →. ℕ) (i : ℕ), φ i = h → Honest h →
      (¬ (φ (b i) (b i)).Dom ∧ 0 ∉ h (b i)) ∧
      ∀ h' : ℕ →. ℕ, 0 ∈ h' (b i) → (∀ x, x ≠ b i → h' x = h x) →
        Partrec h' ∧ Honest h' ∧
        ∀ i', φ i' = h' → (¬ (φ (b i') (b i')).Dom ∧ 0 ∉ h' (b i')) ∧ b i' ≠ b i := by
  obtain ⟨b, cb, hb⟩ := exists_b
  refine ⟨b, cb, ?_⟩
  rintro _ i rfl hi
  have a := blind hb i hi
  refine ⟨a, fun h' h0 hne => ?_⟩
  have eq : h' = improve (φ i) (b i) := by
    funext x
    by_cases e : x = b i
    · rw [e, improve_self]; exact Part.eq_some_iff.mpr h0
    · rw [hne x e, improve_of_ne _ e]
  have honest : Honest h' := eq ▸ improve_honest hi a.1
  refine ⟨eq ▸ improve_partrec (universal.comp (Computable.const i) Computable.id) _, honest, ?_⟩
  rintro i' rfl
  have a' := blind hb i' honest
  exact ⟨a', fun e => a'.2 (e ▸ h0)⟩

/-- The remark: a second proof that the complement of `K` is not listable. A tester that says `0`
exactly for its members would be honest and have no blind spot. -/
theorem complement_not_listed : ¬ Listed (fun x => ¬ K x) := by
  intro l
  obtain ⟨d, hd, H⟩ := searchDomain l
  let h : ℕ →. ℕ := fun x => (d x).map fun _ => 0
  have ph : Partrec h := hd.map (Computable.const 0).to₂
  have zero : ∀ x, 0 ∈ h x ↔ ¬ K x := by
    intro x
    refine Iff.trans ?_ ((H x).trans Part.dom_iff_mem).symm
    simp [h]
  obtain ⟨i, hi⟩ := indexOfPart ph
  obtain ⟨b, -, hb⟩ := exists_b
  have honest : Honest (φ i) := by
    intro x hx
    rw [hi] at hx
    exact (zero x).mp hx
  have a := blind hb i honest
  exact a.2 (by rw [hi]; exact (zero _).mpr a.1)

end Arche.Lessons.Next.N8Self.BlindSpot
