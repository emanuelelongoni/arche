import Mathlib
import Arche.Lessons.Operator.Coprime
import Arche.Lessons.Operator.Diagonal
noncomputable section
open Polynomial Module LinearMap Finset
namespace Arche.Lessons.Operator.Simultaneous
open Coprime Diagonal
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {ι : Type*} [FiniteDimensional K V] (F : ι → End K V)

def Common := HasBasis K (fun x : V => ∀ i, ∃ a : K, F i x = a • x)

omit [FiniteDimensional K V] in
lemma converse (h : Common F) : ∀ i j, Commute (F i) (F j) := by
  obtain ⟨b,hb⟩ := h
  intro i j
  apply b.ext
  intro k
  obtain ⟨a,ha⟩ := hb k i
  obtain ⟨c,hc⟩ := hb k j
  rw [mul_apply_eq_comp,mul_apply_eq_comp,ha,hc,map_smul,map_smul,ha,hc,smul_comm]

omit [FiniteDimensional K V] in
lemma invariant {S T : End K V} (h : Commute S T) {a : K} :
    ∀ x ∈ piece T (X - C a), S x ∈ piece T (X - C a) := by
  intro x hx
  rw [eigenPiece] at hx ⊢
  rw [← mul_apply_eq_comp, ← h.eq, mul_apply_eq_comp, hx, map_smul]

lemma inductBasis (n : ℕ) (bound : finrank K V ≤ n)
    (hd : ∀ i, Diag (F i)) (hc : ∀ i j, Commute (F i) (F j)) : Common F := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hs : ∀ i, ∃ a : K, ∀ x, F i x = a • x
    · refine ⟨finBasis K V, fun k i => ?_⟩
      obtain ⟨a,ha⟩ := hs i
      exact ⟨a, ha _⟩
    push Not at hs
    obtain ⟨j,hj⟩ := hs
    obtain ⟨s,hmin⟩ := minimal _ (hd j)
    have ds := decompose (F j) s (hmin ▸ minpoly.aeval K (F j))
    let U := fun a : s => piece (F j) (X - C (a : K))
    have inv (a : s) (i : ι) : ∀ x ∈ U a, F i x ∈ U a := invariant (hc i j)
    let G := fun (a : s) (i : ι) => (F i).restrict (inv a i)
    have each (a : s) : Common (G a) := by
      have proper : U a ≠ ⊤ := by
        intro e
        obtain ⟨x,hx⟩ := hj a
        exact hx ((eigenPiece _ _ _).mp (show x ∈ U a by rw [e]; trivial))
      have lt := lt_of_lt_of_le (Submodule.finrank_lt proper) bound
      have dg (i : ι) : Diag (G a i) := (byKernels _).2.2 (hd i) _ (inv a i)
      have cg (i k : ι) : Commute (G a i) (G a k) :=
        LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (hc i k).eq (x : V))
      exact ih _ lt (G a) le_rfl dg cg
    unfold Common HasBasis at each
    choose b hb using each
    apply reindex (ds.collectedBasis b)
    intro k i
    obtain ⟨a,ha⟩ := hb k.1 k.2 i
    rw [DirectSum.IsInternal.collectedBasis_coe]
    exact ⟨a,congrArg Subtype.val ha⟩

/-- lin.operator.simultaneous.proof-by-induction-on-the-dimension -/
theorem byDimension (hd : ∀ i, Diag (F i)) :
    (∀ i j, Commute (F i) (F j)) ↔ Common F :=
  ⟨inductBasis F _ le_rfl hd, converse F⟩

omit [FiniteDimensional K V] in
lemma combinations {s : Finset (End K V)} {x : V}
    (h : ∀ T ∈ s, ∃ a : K, T x = a • x) {T : End K V}
    (ht : T ∈ Submodule.span K (s : Set (End K V))) : ∃ a : K, T x = a • x := by
  induction ht using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a,ha⟩ := hy
    obtain ⟨b,hb⟩ := hz
    exact ⟨a+b,by simp [add_smul,ha,hb]⟩
  | smul a y _ hy =>
    obtain ⟨b,hb⟩ := hy
    exact ⟨a*b,by simp [mul_smul,hb]⟩

-- Distribute one more sum over the previous products, using a preimage
-- to express that the next projection acts on the left of every product.
lemma products (s : Finset (End K V)) (hd : ∀ T ∈ s, Diag T)
    (hc : ∀ T ∈ s, ∀ S ∈ s, Commute S T)
    (U : Submodule K V) (hu : ∀ x : V, (∀ T ∈ s, ∃ a : K, T x = a • x) → x ∈ U)
    (x : V) : x ∈ U := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact hu x (by simp)
  | @insert T s ht ih =>
    obtain ⟨r,hr⟩ := minimal T (hd T (mem_insert_self _ _))
    have hz : aeval T (factors r) = 0 := hr ▸ minpoly.aeval K T
    rw [← expansion T r hz x]
    apply Submodule.sum_mem
    intro a ha
    let P := aeval T (Lagrange.basis r _root_.id a)
    apply ih (fun S h => hd S (mem_insert_of_mem h))
      (fun S h R g => hc S (mem_insert_of_mem h) R (mem_insert_of_mem g)) (U.comap P)
    intro y hy
    apply hu (P y)
    intro S h
    rcases mem_insert.mp h with rfl | hs
    · exact ⟨a,projection _ r hz a ha y⟩
    obtain ⟨b,hb⟩ := hy S hs
    have cp : Commute S P := polyComm _ (hc T (mem_insert_self _ _) S (mem_insert_of_mem hs)) _
    exact ⟨b,by rw [← mul_apply_eq_comp,cp.eq,mul_apply_eq_comp,hb,map_smul]⟩

/-- lin.operator.simultaneous.proof-by-projections -/
theorem byProjections (hd : ∀ i, Diag (F i)) :
    (∀ i j, Commute (F i) (F j)) ↔ Common F := by
  refine ⟨?_,converse F⟩
  intro hc
  obtain ⟨s,sub,_,sp,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (Set.range F)
  have ds (T) (h : T ∈ s) : Diag T := by
    obtain ⟨i,rfl⟩ := sub h
    exact hd i
  have cs (T) (h : T ∈ s) (S) (g : S ∈ s) : Commute S T := by
    obtain ⟨i,rfl⟩ := sub h
    obtain ⟨j,rfl⟩ := sub g
    exact hc j i
  apply extractBasis
  apply top_unique
  intro x _
  apply products s ds cs
  intro y hy
  apply Submodule.subset_span
  intro i
  apply combinations hy
  rw [sp]
  exact Submodule.subset_span (Set.mem_range_self i)
