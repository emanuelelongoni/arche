import Arche.Lessons.TypesOfModels.Realising
import Arche.Lessons.TypesOfModels.Omitting
import Mathlib.ModelTheory.Ultraproducts

/-! `logic.types.ultrapower.proof`: ultraproducts over `ℕ` realise types over countable sets. -/

namespace Arche.Lessons.TypesOfModels.Ultrapower
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory Shared Cardinal Filter
universe u v w
variable {L : FirstOrder.Language.{u,v}}

/-- logic.types.ultrapower.proof. Every type over a countable subset of the ultraproduct,
in any finite number of variables, is realised. -/
theorem realised (hL : L.card ≤ ℵ₀) (N : ℕ → Type w) [∀ i, L.Structure (N i)] [∀ i, Nonempty (N i)]
    (U : Ultrafilter ℕ) (free : ∀ s : Set ℕ, s.Finite → s ∉ U)
    (A : Set ((U : Filter ℕ).Product N)) (hA : A.Countable) {n : ℕ}
    (p : Set (L[[A]].Formula (Fin n))) (hp : IsType (theoryOver L A) p) :
    ∃ a : Fin n → (U : Filter ℕ).Product N, Realises p a := by
  classical
  have := hA.to_subtype
  have cf : Countable (L.Formula (A ⊕ Fin n)) := Omitting.countable_formulas hL _
  have inj : Function.Injective (vars : L[[A]].Formula (Fin n) → L.Formula (A ⊕ Fin n)) :=
    BoundedFormula.constantsVarsEquiv.injective
  have cp : p.Countable := by
    have : Countable (L[[A]].Formula (Fin n)) := inj.countable
    exact p.to_countable
  rcases p.eq_empty_or_nonempty with rfl|ne
  · exact ⟨fun _ => Classical.arbitrary _,fun _ h => h.elim⟩
  -- all formulas of the type, and representatives of the elements of `A`
  obtain ⟨φ,rfl⟩ := cp.exists_eq_range ne
  choose rep hrep using fun a : A => Quotient.exists_rep a.val
  -- `F k i x` is the formula `φ k` in the component `i`; `Ψ k i x` is the conjunction up to `k`
  let F (k i : ℕ) (x : Fin n → N i) : Prop :=
    (vars (φ k)).Realize (Sum.elim (fun a => rep a i) x)
  let Ψ (k i : ℕ) (x : Fin n → N i) : Prop := ∀ j ≤ k, F j i x
  let cl (x : ∀ i, N i) : (U : Filter ℕ).Product N := Quotient.mk _ x
  have los (k : ℕ) (x : Fin n → ∀ i, N i) :
      (φ k).Realize (fun j => cl (x j)) ↔
        ∀ᶠ i in U, F k i (fun j => x j i) := by
    rw [vars_set]
    have := Ultraproduct.realize_formula_cast (u := U) (M := N) (vars (φ k)) (Sum.elim rep x)
    refine Iff.trans (iff_of_eq (congrArg _ (funext fun j => ?_))) (this.trans
      (eventually_congr (Eventually.of_forall fun i => iff_of_eq (congrArg _ (funext fun j => ?_)))))
    · rcases j with j|j
      · exact (hrep j).symm
      · rfl
    · rcases j with j|j <;> rfl
  -- Step 1
  let D (k : ℕ) : Set ℕ := {i | k ≤ i ∧ ∃ x, Ψ k i x}
  have inU (k : ℕ) : D k ∈ U := by
    change {i | k ≤ i} ∩ {i | ∃ x, Ψ k i x} ∈ (U : Filter ℕ)
    refine inter_mem ?_ ?_
    · have := Ultrafilter.compl_mem_iff_notMem.mpr (free _ (Set.finite_lt_nat k))
      exact mem_of_superset this fun i hi => show k ≤ i from not_lt.mp hi
    · obtain ⟨b,hb⟩ := Realising.finitePart hp ((Finset.range (k+1)).image φ) (by
        intro ψ h
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨j,rfl⟩)
      choose x hx using fun j => Quotient.exists_rep (b j)
      have each (j : ℕ) (hj : j ≤ k) : ∀ᶠ i in U, F j i (fun l => x l i) := by
        rw [← los j x, show (fun l => cl (x l)) = b from
          funext hx]
        exact hb _ (Finset.mem_image_of_mem φ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
      exact ((Set.finite_Iic k).eventually_all.mpr each).mono fun i hi => ⟨_,hi⟩
  have anti (k l : ℕ) (h : k ≤ l) : D l ⊆ D k := fun i ⟨li,x,hx⟩ =>
    ⟨h.trans li,x,fun j hj => hx j (hj.trans h)⟩
  have empty : ⋂ k, D k = ∅ := Set.eq_empty_of_forall_notMem fun i hi =>
    absurd (Set.mem_iInter.mp hi (i+1)).1 (by omega)
  -- Step 2: satisfy as many conditions as possible in each component
  have choice (i : ℕ) : ∃ x : Fin n → N i, ∀ k, i ∈ D k → Ψ k i x := by
    by_cases h : i ∈ D 0
    · let k := Nat.findGreatest (fun k => i ∈ D k) i
      have hk : i ∈ D k := Nat.findGreatest_spec (P := fun k => i ∈ D k) (Nat.zero_le i) h
      obtain ⟨x,hx⟩ := hk.2
      exact ⟨x,fun l hl j hj => hx j (hj.trans (Nat.le_findGreatest hl.1 hl))⟩
    · exact ⟨fun _ => Classical.arbitrary _,fun k hk => (h (anti 0 k (Nat.zero_le k) hk)).elim⟩
  choose a ha using choice
  refine ⟨fun j => cl fun i => a i j,?_⟩
  rintro _ ⟨k,rfl⟩
  exact (los k _).mpr (mem_of_superset (inU k) fun i hi => ha i k hi k le_rfl)

end Arche.Lessons.TypesOfModels.Ultrapower
