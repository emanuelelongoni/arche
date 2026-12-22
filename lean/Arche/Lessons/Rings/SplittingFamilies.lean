import Mathlib
noncomputable section
namespace Arche.SplitFamily
open Polynomial IntermediateField
variable {R : Type*} [CommRing R] [IsDomain R]

private theorem extract [DecidableEq R] (s : Multiset R) (u : R) :
    ∃ q : R[X], (s.map fun z => X - C z).prod = (X-C u)^(s.count u) * q ∧
      q.eval u ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @cons v s ih =>
    obtain ⟨q,h,e⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons,h]
    by_cases huv : u = v
    · subst v
      exact ⟨q,by rw [Multiset.count_cons_self,pow_succ]; ring,e⟩
    · refine ⟨(X-C v)*q,by rw [Multiset.count_cons_of_ne huv]; ring,?_⟩
      rw [eval_mul,eval_sub,eval_X,eval_C]
      exact mul_ne_zero (sub_ne_zero.mpr huv) e

omit [IsDomain R] in
theorem positive {p : R[X]} (hp : p ≠ 0) (a : R) :
    0 < p.rootMultiplicity a ↔ p.eval a = 0 := by
  rw [← Nat.succ_le_iff, le_rootMultiplicity_iff hp, pow_one, dvd_iff_isRoot, IsRoot]

theorem determined (p : R[X]) (a : R) (ha : a ≠ 0) (s : Multiset R)
    (h : p = C a * (s.map fun z => X - C z).prod) : p.roots = s := by
  classical
  apply Multiset.ext.mpr
  intro u
  obtain ⟨q,hq,e⟩ := extract s u
  have eq : p = (X-C u)^s.count u * (C a*q) := by rw [h,hq]; ring
  have ev : (C a*q).eval u ≠ 0 := by rw [eval_mul,eval_C]; exact mul_ne_zero ha e
  have hpow : (X-C u)^s.count u ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have hp : p ≠ 0 := by rw [eq]; exact mul_ne_zero hpow (by intro h0; simp [h0] at ev)
  rw [count_roots]
  apply le_antisymm
  · rw [rootMultiplicity_le_iff hp]
    rintro ⟨t,ht⟩
    rw [eq,pow_succ,mul_assoc] at ht
    have hc := mul_left_cancel₀ hpow ht
    exact ev (by rw [hc]; simp)
  · exact (le_rootMultiplicity_iff hp).mpr ⟨_,eq⟩

theorem eight :
    let p : (ZMod 8)[X] := X^2 - 1
    p = (X-C 1)*(X-C 7) ∧ p = (X-C 3)*(X-C 5) ∧
    (1 : ZMod 8) ≠ 3 ∧ (1 : ZMod 8) ≠ 5 ∧
    ({1, 7} : Multiset (ZMod 8)) ≠ {3, 5} := by
  dsimp
  have aux (a b : ZMod 8) (hs : a+b=0) (hp : a*b = -1) :
      X^2 - 1 = (X-C a)*(X-C b) := by
    calc
      _ = X^2 - C (a+b)*X + C (a*b) := by simp [hs,hp]; ring
      _ = _ := by rw [map_add,map_mul]; ring
  refine ⟨aux 1 7 (by decide) (by decide), aux 3 5 (by decide) (by decide),
    by decide, by decide, ?_⟩
  intro h
  have hm := congrArg (Multiset.count (1 : ZMod 8)) h
  simp [show (1 : ZMod 8) ≠ 3 by decide,
    show (1 : ZMod 8) ≠ 5 by decide, show (1 : ZMod 8) ≠ 7 by decide] at hm

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

def generated (E : Type*) [Field E] [Algebra F E] (S : Set F[X]) :=
  adjoin F {x : E | ∃ p ∈ S, x ∈ p.rootSet E}

def splitsOver (S : Set F[X]) (K : IntermediateField F E) :=
  ∀ p ∈ S, (p.map (algebraMap F K)).Splits

theorem least (S : Set F[X]) (h : ∀ p ∈ S, (p.map (algebraMap F E)).Splits) :
    IsLeast {K : IntermediateField F E | splitsOver S K} (generated E S) ∧
    ∀ K : IntermediateField F E, Minimal (splitsOver S) K ↔ K = generated E S := by
  have hl : IsLeast {K : IntermediateField F E | splitsOver S K} (generated E S) := by
    constructor
    · intro p hp
      exact (IntermediateField.splits_iff_mem (h p hp)).mpr fun x hx =>
        subset_adjoin F _ ⟨p,hp,hx⟩
    · intro K hK
      refine adjoin_le_iff.mpr ?_
      rintro x ⟨p,hp,hx⟩
      exact (IntermediateField.splits_iff_mem (h p hp)).mp (hK p hp) x hx
  refine ⟨hl, fun K => ⟨fun hk => le_antisymm (hk.2 hl.1 (hl.2 hk.1)) (hl.2 hk.1), ?_⟩⟩
  rintro rfl
  exact ⟨hl.1, fun _ hy _ => hl.2 hy⟩

private theorem uniqueInside (S : Set F[X]) [IsAlgClosed E] :
    ∃! K : IntermediateField F E, Minimal (splitsOver S) K :=
  ⟨generated E S, ((least S (fun _ _ => IsAlgClosed.splits _)).2 _).mpr rfl,
    fun K hk => ((least S (fun _ _ => IsAlgClosed.splits _)).2 K).mp hk⟩

theorem inside (S : Set F[X]) [IsAlgClosed E] :
    Minimal (splitsOver S) (generated E S) ∧
    (∃! K : IntermediateField F E, Minimal (splitsOver S) K) ∧
    (∃! K : IntermediateField F (AlgebraicClosure F), Minimal (splitsOver S) K) := by
  exact ⟨((least S (fun _ _ => IsAlgClosed.splits _)).2 _).mpr rfl,
    uniqueInside S, uniqueInside S⟩

theorem single [IsAlgClosed E] (p : F[X]) (K : IntermediateField F E)
    (h : adjoin F (p.rootSet E) = K) : Minimal (splitsOver {p}) K := by
  apply ((least {p} (fun _ _ => IsAlgClosed.splits _)).2 K).mpr
  rw [← h]
  simp [generated]

/-- Splitting all base polynomials is enough if the extension is minimal. -/
theorem allPolynomials (F E : Type*) [Field F] [Field E] [Algebra F E] :
    IsAlgClosure F E ↔
      (∀ p : F[X], 0 < p.natDegree → (p.map (algebraMap F E)).Splits) ∧
      ∀ K : IntermediateField F E, splitsOver {p : F[X] | 0 < p.natDegree} K → K = ⊤ := by
  let S := {p : F[X] | 0 < p.natDegree}
  constructor
  · intro h
    let : IsAlgClosed E := h.isAlgClosed
    let : Algebra.IsAlgebraic F E := h.isAlgebraic
    have sp : ∀ p ∈ S, (p.map (algebraMap F E)).Splits := fun _ _ => IsAlgClosed.splits _
    refine ⟨sp, fun K hK => eq_top_iff.mpr ?_⟩
    intro x _
    have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    exact (least S sp).1.2 hK (show x ∈ generated E S from
      subset_adjoin F _ ⟨minpoly F x, minpoly.natDegree_pos hi,
        mem_rootSet.mpr ⟨minpoly.ne_zero hi, minpoly.aeval F x⟩⟩)
  · rintro ⟨sp, hmin⟩
    have gen : generated E S = ⊤ := hmin _ (least S sp).1.1
    have le : generated E S ≤ algebraicClosure F E := by
      apply adjoin_le_iff.mpr
      rintro x ⟨p, _, hx⟩
      exact mem_algebraicClosure_iff.mpr (isAlgebraic_of_mem_rootSet hx)
    rw [gen] at le
    let : Algebra.IsAlgebraic F E :=
      ⟨fun x => mem_algebraicClosure_iff.mp (le (show x ∈ (⊤ : IntermediateField F E) from trivial))⟩
    exact IsAlgClosure.of_splits fun p _ hp => sp p hp.natDegree_pos

end Arche.SplitFamily
