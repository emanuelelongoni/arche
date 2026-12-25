import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Arche.Lessons.First.W2Laws.Clone

/-! # Term operations on zero and one

The set `{0,1}` is `Fin 2`; for its elements `1 - xy` and `1 - x` have the usual values. Minimum
and maximum of maps `{0,1}ⁿ → {0,1}` are taken in each point. -/

namespace Arche.Lessons.First.W2Laws.Boolean
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Clone

/-- One symbol with two places. -/
def barSig : Signature := ⟨Unit, fun _ => 2⟩

/-- The algebra `{0,1}` with `x ∣ y = 1 - xy`. -/
def bar : Alg barSig := ⟨Fin 2, fun _ (a : Fin 2 → Fin 2) => 1 - a 0 * a 1⟩

/-- The symbols `∧` and `∨`. -/
inductive LatSym | meet | join

def latSig : Signature := ⟨LatSym, fun _ => 2⟩

/-- The lattice `{0,1}` with minimum and maximum. -/
def lat : Alg latSig where
  carrier := Fin 2
  op
    | .meet => fun a : Fin 2 → Fin 2 => min (a 0) (a 1)
    | .join => fun a : Fin 2 → Fin 2 => max (a 0) (a 1)

variable {n : ℕ}

/-- Maps `{0,1}ⁿ → {0,1}` are equal if they have the value `1` at the same places. -/
lemma ext_one {f g : Op (Fin 2) n} (h : ∀ x, f x = 1 ↔ g x = 1) : f = g := by
  funext x
  have := h x
  revert this
  generalize f x = a
  generalize g x = b
  revert a b
  decide

lemma one_le_iff (a : Fin 2) : 1 ≤ a ↔ a = 1 := by revert a; decide

/-- A minimum is `1` exactly if all entries are. -/
lemma inf'_eq_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → Op (Fin 2) n)
    (x : Fin n → Fin 2) : s.inf' hs g x = 1 ↔ ∀ i ∈ s, g i x = 1 := by
  rw [Finset.inf'_apply, ← one_le_iff, Finset.le_inf'_iff]
  simp only [one_le_iff]

/-- A maximum is `1` exactly if some entry is. -/
lemma sup'_eq_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → Op (Fin 2) n)
    (x : Fin n → Fin 2) : s.sup' hs g x = 1 ↔ ∃ i ∈ s, g i x = 1 := by
  rw [Finset.sup'_apply, ← one_le_iff, Finset.le_sup'_iff]
  simp only [one_le_iff]

/-- A binary member of a clone may be applied to two members. -/
lemma binary_mem {M : Type*} {C : ∀ n, Set (Op M n)} (hC : IsClone C) {f : Op M 2} (hf : f ∈ C 2)
    {g h : Op M n} (hg : g ∈ C n) (hh : h ∈ C n) : (fun a => f ![g a, h a]) ∈ C n := by
  have := hC.comp_mem 2 n f hf ![g, h] fun i => by fin_cases i <;> assumption
  convert this using 1
  funext a
  refine congrArg f (funext fun i => ?_)
  fin_cases i <;> rfl

/-! ## One operation -/

lemma bar_mem {g h : Op (Fin 2) n} (hg : g ∈ termOps bar n) (hh : h ∈ termOps bar n) :
    (fun a => 1 - g a * h a : Op (Fin 2) n) ∈ termOps bar n :=
  binary_mem (isClone_termOps bar) ((containsBasic_termOps bar).op_mem () (by decide)) hg hh

/-- Step 1. `x ∣ x = ¬x`. -/
lemma not_mem {g : Op (Fin 2) n} (hg : g ∈ termOps bar n) :
    (fun a => 1 - g a : Op (Fin 2) n) ∈ termOps bar n := by
  have e : ∀ x : Fin 2, 1 - x * x = 1 - x := by decide
  simpa only [e] using bar_mem hg hg

/-- Step 1. `¬(x ∣ y) = x ∧ y`. -/
lemma inf_mem {g h : Op (Fin 2) n} (hg : g ∈ termOps bar n) (hh : h ∈ termOps bar n) :
    g ⊓ h ∈ termOps bar n := by
  have e : ∀ x y : Fin 2, 1 - (1 - x * y) = x ⊓ y := by decide
  have := not_mem (bar_mem hg hh)
  simp only [e] at this
  exact this

/-- Step 1. `¬x ∣ ¬y = x ∨ y`. -/
lemma sup_mem {g h : Op (Fin 2) n} (hg : g ∈ termOps bar n) (hh : h ∈ termOps bar n) :
    g ⊔ h ∈ termOps bar n := by
  have e : ∀ x y : Fin 2, 1 - (1 - x) * (1 - y) = x ⊔ y := by decide
  have := bar_mem (not_mem hg) (not_mem hh)
  simp only [e] at this
  exact this

/-- Step 1. `¬`, `∧` and `∨` are term operations. -/
lemma step_one : (fun a => 1 - a 0 : Op (Fin 2) 1) ∈ termOps bar 1 ∧
    (fun a => min (a 0) (a 1) : Op (Fin 2) 2) ∈ termOps bar 2 ∧
    (fun a => max (a 0) (a 1) : Op (Fin 2) 2) ∈ termOps bar 2 :=
  have p {k : ℕ} (i : Fin k) := (isClone_termOps bar).proj_mem k i
  ⟨not_mem (p 0), inf_mem (p 0) (p 1), sup_mem (p 0) (p 1)⟩

/-- `xᵢ` if `uᵢ = 1`, and `¬xᵢ` if `uᵢ = 0`. -/
def literal (u : Fin n → Fin 2) (i : Fin n) : Op (Fin 2) n :=
  if u i = 1 then proj (Fin 2) i else fun x => 1 - x i

lemma literal_eq_one (u x : Fin n → Fin 2) (i : Fin n) : literal u i x = 1 ↔ x i = u i := by
  unfold literal
  split_ifs with h
  · rw [h]; rfl
  · change 1 - x i = 1 ↔ x i = u i
    revert h
    generalize x i = a
    generalize u i = b
    revert a b
    decide

/-- Step 2. Every map is a term operation for `∣`. -/
lemma every_map (hn : 1 ≤ n) (f : Op (Fin 2) n) : f ∈ termOps bar n := by
  have hp (i : Fin n) : proj (Fin 2) i ∈ termOps bar n := (isClone_termOps bar).proj_mem n i
  by_cases h0 : ∀ x, f x = 0
  · -- `f = x₁ ∧ ¬x₁`
    have e : f = proj (Fin 2) ⟨0, hn⟩ ⊓ fun x => 1 - x ⟨0, hn⟩ := by
      funext x
      have : ∀ a : Fin 2, 0 = a ⊓ (1 - a) := by decide
      exact (h0 x).trans (this _)
    rw [e]
    exact inf_mem (hp _) (not_mem (hp _))
  · let U : Finset (Fin n → Fin 2) := {u | f u = 1}
    have hU : U.Nonempty := by
      push Not at h0
      obtain ⟨u, hu⟩ := h0
      exact ⟨u, by simpa [U] using (show ∀ a : Fin 2, a ≠ 0 → a = 1 by decide) _ hu⟩
    have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let m (u : Fin n → Fin 2) : Op (Fin 2) n := Finset.univ.inf' ne (literal u)
    -- `m u` is `1` exactly at `u`
    have hm (u x) : m u x = 1 ↔ x = u := by
      simp only [m, inf'_eq_one, literal_eq_one, Finset.mem_univ, true_imp_iff, funext_iff]
    have e : f = U.sup' hU m := ext_one fun x => by
      simp only [sup'_eq_one, hm]
      simp [U]
    rw [e]
    refine Finset.sup'_mem _ (fun _ hg _ hh => sup_mem hg hh) _ hU _ fun u _ => ?_
    refine Finset.inf'_mem _ (fun _ hg _ hh => inf_mem hg hh) _ ne _ fun i _ => ?_
    unfold literal
    split_ifs
    · exact hp i
    · exact not_mem (hp i)

/-! ## The lattice -/

/-- Step 3. Term operations of the lattice preserve the order and the two constant families. -/
lemma lattice_term {f : Op (Fin 2) n} (hf : f ∈ termOps lat n) :
    (∀ u v : Fin n → Fin 2, (∀ i, u i ≤ v i) → f u ≤ f v) ∧ f (fun _ => 0) = 0 ∧
      f (fun _ => 1) = 1 := by
  obtain ⟨-, t, rfl⟩ := hf
  induction t with
  | var i => exact ⟨fun _ _ h => h i, rfl, rfl⟩
  | app c t ih =>
    obtain ⟨g₁, g₂, g₃⟩ := ih (0 : Fin 2)
    obtain ⟨h₁, h₂, h₃⟩ := ih (1 : Fin 2)
    cases c with
    | meet =>
      exact ⟨fun u v h => min_le_min (g₁ u v h) (h₁ u v h),
        (congrArg₂ min g₂ h₂).trans (min_self _), (congrArg₂ min g₃ h₃).trans (min_self _)⟩
    | join =>
      exact ⟨fun u v h => max_le_max (g₁ u v h) (h₁ u v h),
        (congrArg₂ max g₂ h₂).trans (max_self _), (congrArg₂ max g₃ h₃).trans (max_self _)⟩

/-- Step 4. A map that preserves the order and is not constant is a term operation. -/
lemma lattice_of_monotone {f : Op (Fin 2) n}
    (mono : ∀ u v : Fin n → Fin 2, (∀ i, u i ≤ v i) → f u ≤ f v) (hc : ¬ ∃ c, ∀ x, f x = c) :
    f ∈ termOps lat n := by
  -- the least and the greatest value
  have h0 : f (fun _ => 0) = 0 := by
    by_contra h
    refine hc ⟨1, fun x => (one_le_iff _).mp ?_⟩
    rw [← (show ∀ a : Fin 2, a ≠ 0 → a = 1 by decide) _ h]
    exact mono _ _ fun i => Fin.zero_le _
  have h1 : f (fun _ => 1) = 1 := by
    by_contra h
    refine hc ⟨0, fun x => Fin.le_zero_iff.mp ?_⟩
    rw [← (show ∀ a : Fin 2, a ≠ 1 → a = 0 by decide) _ h]
    exact mono _ _ fun i => (show ∀ a : Fin 2, a ≤ 1 by decide) _
  let U : Finset (Fin n → Fin 2) := {u | f u = 1}
  have memU (u) : u ∈ U ↔ f u = 1 := by simp [U]
  have hU : U.Nonempty := ⟨_, (memU _).mpr h1⟩
  let S (u : Fin n → Fin 2) : Finset (Fin n) := {i | u i = 1}
  have hS (u) (hu : u ∈ U) : (S u).Nonempty := by
    by_contra h
    have : u = fun _ => 0 := funext fun i =>
      (show ∀ a : Fin 2, a ≠ 1 → a = 0 by decide) _ fun hi => h ⟨i, by simpa [S] using hi⟩
    rw [memU, this, h0] at hu
    exact absurd hu (by decide)
  let k (u : U) : Op (Fin 2) n := (S u).inf' (hS u u.2) fun i => proj (Fin 2) i
  -- `k u` is `1` exactly at the `x ≥ u`
  have hk (u : U) (x) : k u x = 1 ↔ ∀ i, u.1 i ≤ x i := by
    simp only [k, inf'_eq_one, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun i => (show ∀ a b : Fin 2, (a = 1 → b = 1) ↔ a ≤ b by decide) _ _
  have ne : U.attach.Nonempty := Finset.attach_nonempty_iff.mpr hU
  have e : f = U.attach.sup' ne k := ext_one fun x => by
    rw [sup'_eq_one]
    constructor
    · exact fun hx => ⟨⟨x, (memU x).mpr hx⟩, Finset.mem_attach _ _, (hk _ x).mpr fun _ => le_rfl⟩
    · rintro ⟨u, -, hu⟩
      have := mono _ _ ((hk u x).mp hu)
      rw [(memU _).mp u.2] at this
      exact (one_le_iff _).mp this
  have hC := isClone_termOps lat
  have hb := containsBasic_termOps lat
  rw [e]
  refine Finset.sup'_mem _ (fun _ hg _ hh => ?_) _ ne _ fun u _ => ?_
  · exact binary_mem hC (hb.op_mem LatSym.join (by decide)) hg hh
  · refine Finset.inf'_mem _ (fun _ hg _ hh => ?_) _ (hS u u.2) _ fun i _ => hC.proj_mem n i
    exact binary_mem hC (hb.op_mem LatSym.meet (by decide)) hg hh

/-- `alg.laws.boolean-operations.proof`. For `n ≥ 1`: (a) every map `{0,1}ⁿ → {0,1}` is a term
operation of `{0,1}` with `x ∣ y = 1 - xy`; (b) the term operations of the lattice `{0,1}` are
exactly the maps that are not constant and preserve the order. Then the remark: negation is not a
term operation of the lattice. -/
theorem boolean_operations :
    (∀ n, 1 ≤ n → (∀ f : Op (Fin 2) n, f ∈ termOps bar n) ∧
      ∀ f : Op (Fin 2) n, f ∈ termOps lat n ↔
        (¬ ∃ c, ∀ x, f x = c) ∧ ∀ u v : Fin n → Fin 2, (∀ i, u i ≤ v i) → f u ≤ f v) ∧
    (fun x => 1 - x 0 : Op (Fin 2) 1) ∉ termOps lat 1 := by
  refine ⟨fun n hn => ⟨every_map hn, fun f => ⟨fun hf => ?_, fun h => ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨mono, h0, h1⟩ := lattice_term hf
    refine ⟨?_, mono⟩
    rintro ⟨c, hc⟩
    exact absurd (h0.symm.trans ((hc _).trans ((hc _).symm.trans h1))) (by decide)
  · exact lattice_of_monotone h.2 h.1
  · exact absurd ((lattice_term h).1 (fun _ => 0) (fun _ => 1) fun _ => by decide) (by decide)

end Arche.Lessons.First.W2Laws.Boolean
