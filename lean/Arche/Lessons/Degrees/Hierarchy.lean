import Arche.Lessons.Degrees.Shared2

/-! # An oracle answers one block of quantifiers (logic.degrees.hierarchy.proof) -/

noncomputable section
open TauCeti.Oracle.Single Encodable Denumerable
open scoped Classical
namespace Arche.Lessons.Degrees.Hierarchy
open Shared Shared2 Oracle Jump

/-- `B` is `Σ_n`: `x ∈ B ↔ ∃ y₁ ∀ y₂ ∃ y₃ ⋯ R(x, y₁, …, y_n)` for a decidable relation `R`. -/
def Sigma (n : ℕ) (B : Set ℕ) : Prop := Form true n (· ∈ B)

/-- `B` is `Π_n`: its complement is `Σ_n`. -/
def Pi (n : ℕ) (B : Set ℕ) : Prop := Sigma n Bᶜ

/-- `∅^(0) = ∅` and `∅^(n+1) = (∅^(n))'`. -/
def iter : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => jump (iter n)

/-! ### The case `n = 0` -/

/-- Part (a) for `n = 0`: the listable sets are the sets `{x : ∃ y, R(x, y)}` with decidable `R`. -/
lemma sigma_one_iff {B : Set ℕ} : Sigma 1 B ↔ Listable B ∅ := by
  constructor
  · intro h
    obtain ⟨Q, hQ, h⟩ := form_exists.1 h
    have := listable_exists (A := ∅) (form_zero hQ).decide.computableIn
    exact (Set.ext h : B = {x | ∃ y, Q (x, y)}) ▸ this
  · rintro ⟨e, he⟩
    refine form_exists.2 ⟨_, form_of_computable (decidable_comp decidable_stops
      (f := fun q : ℕ × ℕ => ((e, q.1), q.2)) ?_) 0, fun x => (he x).trans dom_phi_iff⟩
    exact ((Primrec.const e).pair .fst |>.pair .snd).to_comp

/-! ### Step 1: from quantifiers to lists -/

lemma red_compl {A B : Set ℕ} (h : Bᶜ ≤ₜ A) : B ≤ₜ A := by
  have := red_iff_listable.1 h
  rw [compl_compl] at this
  exact red_iff_listable.2 this.symm

/-- If the claim holds one level lower, a `Σ_{n+2}` set is listable in `∅^(n+1)`. -/
lemma listable_of_sigma {n : ℕ} (ih : ∀ B, Sigma (n + 1) B ↔ Listable B (iter n)) {B : Set ℕ}
    (h : Sigma (n + 2) B) : Listable B (iter (n + 1)) := by
  obtain ⟨Q, hQ, h⟩ := form_exists.1 h
  -- pairs are coded by numbers
  let P : Set ℕ := {m | Q m.unpair}
  have hP : Sigma (n + 1) Pᶜ := (hQ.comp Primrec.unpair.to_comp).not
  have hred : P ≤ₜ iter (n + 1) := red_compl (red_jump_of_listable ((ih _).1 hP))
  have hc : ComputableIn {(iter (n + 1)).oracle} fun q : ℕ × ℕ => decide (Q q) :=
    RecursiveIn.of_eq ((red_iff_computableIn.1 hred).comp Primrec₂.natPair.computableIn)
      fun q => by simp [chi, P]
  exact (Set.ext h : B = {x | ∃ y, Q (x, y)}) ▸ listable_exists hc

/-! ### Step 2: from lists to quantifiers -/

lemma begins_iff {σ : List Bool} {C : Set ℕ} : Begins σ C ↔
    (∀ i < σ.length, σ.getD i false = true → i ∈ C) ∧
      ∀ i < σ.length, σ.getD i true = false → i ∉ C := by
  constructor
  · refine fun h => ⟨fun i hi hb => ?_, fun i hi hb hC => ?_⟩
    · rw [List.getD_eq_getElem _ _ hi] at hb
      exact chi_iff.1 (h i _ (by rw [List.getElem?_eq_getElem hi, hb])).symm
    · rw [List.getD_eq_getElem _ _ hi] at hb
      have := h i _ (by rw [List.getElem?_eq_getElem hi, hb])
      rw [chi_iff.2 hC] at this
      exact absurd this (by simp)
  · rintro ⟨h1, h2⟩ i b hb
    obtain ⟨hi, hb⟩ := List.getElem?_eq_some_iff.1 hb
    cases b
    · have := h2 i hi (by rw [List.getD_eq_getElem _ _ hi, hb])
      simp [chi, this]
    · exact (chi_iff.2 (h1 i hi (by rw [List.getD_eq_getElem _ _ hi, hb]))).symm

/-- `x ∈ B` if and only if there is `σ` such that `φ_e^σ(x)` is defined, `i ∈ C` for all places `i`
with the entry `1`, and `i ∉ C` for all places with the entry `0`. If `C` is `Σ_n`, the second condition
is `Σ_n` and the third is `Π_n`. -/
lemma sigma_of_listable {n : ℕ} {B C : Set ℕ} (hC : Sigma (n + 1) C) (h : Listable B C) :
    Sigma (n + 2) B := by
  obtain ⟨e, he⟩ := h
  have hrun : ComputablePred fun q : ℕ × List Bool => (phiFin e q.2 q.1).isSome = true := by
    have : Primrec fun q : ℕ × List Bool => (phiFin e q.2 q.1).isSome :=
      Primrec.option_isSome.comp (primrec_phiFin.comp ((Primrec.const e).pair (.pair .snd .fst)))
    exact Computable.computablePred (this.to_comp.of_eq fun q => by simp)
  have hbit (d b : Bool) :
      ComputablePred fun q : (ℕ × List Bool) × ℕ => q.1.2.getD q.2 d = b :=
    (Primrec.eq.comp ((Primrec.list_getD d).comp (Primrec.snd.comp .fst) .snd)
      (.const b)).computablePred
  have htrue (b : Bool) : Form b (n + 1) fun _ : (ℕ × List Bool) × ℕ => True :=
    form_of_computable (Computable.computablePred (by simpa using Computable.const true)) _
  have hlen : Computable fun q : ℕ × List Bool => (q, q.2.length) :=
    (Primrec.id.pair (Primrec.list_length.comp .snd)).to_comp
  have hone : Form true (n + 1) fun q : ℕ × List Bool =>
      ∀ i < q.2.length, q.2.getD i false = true → i ∈ C :=
    (((hC.comp .snd).ite (htrue true) (hbit false true)).bounded.comp hlen).of_iff fun q =>
      forall₂_congr fun i _ => by
        dsimp only
        split_ifs with h
        exacts [⟨fun k => k h, fun k _ => k⟩, ⟨fun _ => trivial, fun _ k => absurd k h⟩]
  have hzero : Form false (n + 1) fun q : ℕ × List Bool =>
      ∀ i < q.2.length, q.2.getD i true = false → i ∉ C :=
    (((hC.not.comp .snd).ite (htrue false) (hbit true false)).bounded.comp hlen).of_iff fun q =>
      forall₂_congr fun i _ => by
        dsimp only
        split_ifs with h
        exacts [⟨fun k => k h, fun k _ => k⟩, ⟨fun _ => trivial, fun _ k => absurd k h⟩]
  refine ((form_of_computable hrun _).and (hone.succ.and hzero.succ')).exists_word.of_iff
    fun x => ?_
  rw [he]
  constructor
  · intro hd
    obtain ⟨k, hk⟩ := dom_phi_iff.1 hd
    exact ⟨_, hk, begins_iff.1 (begins_start C k)⟩
  · rintro ⟨σ, hs, hσ⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
    exact Part.dom_iff_mem.2 ⟨y, mem_phi_of_begins (begins_iff.2 hσ) hy⟩

/-- Part (a), by induction on `n`. -/
theorem sigma_iff (n : ℕ) : ∀ B, Sigma (n + 1) B ↔ Listable B (iter n) := by
  induction n with
  | zero => exact fun B => sigma_one_iff
  | succ n ih =>
    exact fun B => ⟨listable_of_sigma ih, sigma_of_listable ((ih _).2 (listable_jump _))⟩

/-! ### Step 3: the other parts -/

theorem delta_iff (n : ℕ) (B : Set ℕ) : Sigma (n + 1) B ∧ Pi (n + 1) B ↔ B ≤ₜ iter n := by
  rw [Pi, sigma_iff, sigma_iff, red_iff_listable]

theorem iter_strict (n : ℕ) : Sigma (n + 1) (iter (n + 1)) ∧ ¬ Pi (n + 1) (iter (n + 1)) :=
  have h : Sigma (n + 1) (iter (n + 1)) := (sigma_iff n _).2 (listable_jump _)
  ⟨h, fun h' => not_jump_red _ ((delta_iff n _).1 ⟨h, h'⟩)⟩

/-- logic.degrees.hierarchy.proof. (a) `B` is `Σ_{n+1}` if and only if `B` is listable in `∅^(n)`.
(b) `B` is both `Σ_{n+1}` and `Π_{n+1}` if and only if `B ≤_T ∅^(n)`. (c) `∅^(n+1)` is `Σ_{n+1}` but not
`Π_{n+1}`. -/
theorem hierarchy (n : ℕ) :
    (∀ B : Set ℕ, Sigma (n + 1) B ↔ Listable B (iter n)) ∧
    (∀ B : Set ℕ, Sigma (n + 1) B ∧ Pi (n + 1) B ↔ B ≤ₜ iter n) ∧
    Sigma (n + 1) (iter (n + 1)) ∧ ¬ Pi (n + 1) (iter (n + 1)) :=
  ⟨sigma_iff n, delta_iff n, iter_strict n⟩

end Arche.Lessons.Degrees.Hierarchy
