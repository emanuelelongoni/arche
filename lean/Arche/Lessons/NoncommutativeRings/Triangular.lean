import Mathlib
namespace Arche.Lessons.NoncommutativeRings.Triangular

open Matrix
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}
abbrev T (K : Type*) [Field K] (n : ℕ) := blockTriangularSubalgebra K K (id : Fin n → Fin n)

def diag : T K n →+* (Fin n → K) where
  toFun x i := x.val i i
  map_zero' := rfl
  map_one' := by ext i; change (1 : Matrix (Fin n) (Fin n) K) i i = 1; simp
  map_add' _ _ := rfl
  map_mul' x y := by
    funext i
    change (x.val*y.val) i i = x.val i i * y.val i i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with lt|lt
      · rw [show x.val i j = 0 from x.property lt, zero_mul]
      · rw [show y.val j i = 0 from y.property lt, mul_zero]
    · simp

def lift (v : Fin n → K) : T K n := ⟨diagonal v,blockTriangular_diagonal _⟩
lemma onto (v : Fin n → K) : diag (lift v) = v := by
  funext i
  exact diagonal_apply_eq _ _

abbrev N (K : Type*) [Field K] (n : ℕ) := RingHom.ker (diag : T K n →+* _)

lemma contained {A : Type*} [Ring A] (L : Ideal A) (hn : IsNilpotent L) : L ≤ Ring.jacobson A := by
  obtain ⟨m,hm⟩ := hn
  intro x hx
  have inv (r : A) : IsUnit (1-r*x) := by
    have h := Ideal.pow_mem_pow (L.mul_mem_left r hx) m
    rw [hm] at h
    have e : (r*x)^m = 0 := h
    rw [← IsUnit.neg_iff, neg_sub]
    refine ⟨⟨r*x-1,-∑ i ∈ Finset.range m, (r*x)^i, ?_, ?_⟩,rfl⟩
    · simp [mul_geom_sum, e]
    · simp [geom_sum_mul, e]
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  by_contra nx
  have top : I ⊔ Ideal.span {x} = ⊤ :=
    (Ideal.isMaximal_def.mp hI).2 _ (lt_of_le_not_ge le_sup_left (by
      intro le
      apply nx
      apply le
      apply le_sup_right (a := I) (b := Ideal.span {x})
      exact Ideal.subset_span (by simp)))
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp
    (show (1:A) ∈ I ⊔ Ideal.span {x} by rw [top]; trivial)
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp hb
  exact (Ideal.isMaximal_def.mp hI).1 (Ideal.eq_top_of_isUnit_mem I ha
    (by rw [eq_sub_of_add_eq e]; exact inv r))

lemma gap (k : ℕ) (x : T K n) (hx : x ∈ N K n ^ k) (i j : Fin n)
    (lt : j.val < i.val + k) : x.val i j = 0 := by
  induction k generalizing x i j with
  | zero => exact x.property (show j < i from lt)
  | succ k ih =>
    rw [(N K n).pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun a : T K n => a.val i j = 0) hx ?_ ?_
    · intro a ha b hb
      change (a.val*b.val) i j = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro r _
      by_cases h : r.val < i.val + k
      · rw [ih a ha i r h, zero_mul]
      have bj : b.val r j = 0 := by
        rcases lt_or_eq_of_le (show j ≤ r by omega) with l|rfl
        · exact b.property l
        · exact congrFun (RingHom.mem_ker.mp hb) _
      rw [bj,mul_zero]
    · intro a b ha hb
      exact show a.val i j + b.val i j = 0 by rw [ha,hb,add_zero]

def ev (i : Fin n) : T K n →+* K := (Pi.evalRingHom _ i).comp diag

/-- x.ring.noncomm.triangular.solution: each coordinate is a simple module. -/
theorem coordinate (i : Fin n) :
    let _ := Module.compHom K (ev (K := K) i)
    IsSimpleModule (T K n) K := by
  let _ := Module.compHom K (ev (K := K) i)
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨inferInstance, fun x hx y => ⟨lift (fun _ => y/x), ?_⟩⟩
  change diag (lift (fun _ : Fin n => y/x)) i * x = y
  rw [onto]; exact div_mul_cancel₀ _ hx

/-- x.ring.noncomm.triangular.solution: the radical is exactly the diagonal kernel. -/
theorem radical : Ring.jacobson (T K n) = N K n ∧ N K n ^ n = ⊥ := by
  have nil : N K n ^ n = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    ext i j
    exact gap n x hx i j (by omega)
  refine ⟨le_antisymm ?_ ?_,nil⟩
  · intro x hx
    apply RingHom.mem_ker.mpr
    funext i
    let _ := Module.compHom K (ev (K := K) i)
    have : IsSimpleModule (T K n) K := coordinate i
    have kill := IsSemisimpleModule.jacobson_le_annihilator (T K n) K
    have hz := Module.mem_annihilator.mp (kill hx) (1:K)
    change diag x i * 1 = 0 at hz
    rwa [mul_one] at hz
  · exact contained _ ⟨n,nil⟩

def E (i : Fin n) : T K n := lift (Pi.single i 1)

lemma sumE : ∑ i : Fin n, E (K := K) i = 1 := by
  apply Subtype.ext
  change (T K n).val (∑ i, E i) = _
  rw [map_sum]
  ext i j
  simp [Matrix.sum_apply, E, lift, diagonal_apply, Pi.single_apply, Matrix.one_apply]

/-- x.ring.noncomm.triangular.solution: every simple module has a unique coordinate. -/
theorem classify (M : Type*) [AddCommGroup M] [Module K M] [Module (T K n) M]
    [IsScalarTower K (T K n) M] [IsSimpleModule (T K n) M] :
    Module.finrank K M = 1 ∧ ∃! i : Fin n, ∀ (a : T K n) (v : M), a • v = diag a i • v := by
  have kill := IsSemisimpleModule.jacobson_le_annihilator (T K n) M
  rw [radical.1] at kill
  have := IsSimpleModule.nontrivial (T K n) M
  obtain ⟨x,hx⟩ := exists_ne (0:M)
  obtain ⟨i,hi⟩ : ∃ i : Fin n, E (K := K) i • x ≠ 0 := by
    by_contra! h
    exact hx (by simpa [sumE] using (show (∑ i : Fin n, E (K := K) i) • x = 0 by
      rw [Finset.sum_smul]; simp [h]))
  let v := E (K := K) i • x
  have act (a : T K n) : a • v = diag a i • v := by
    have hz : a*E i - diag a i • E i ∈ N K n := by
      apply RingHom.mem_ker.mpr
      rw [map_sub,map_mul,sub_eq_zero]
      funext j
      change diag a j * diag (E i) j = diag a i * diag (E i) j
      rw [E,onto]
      by_cases h : j = i <;> simp [h]
    have e := Module.mem_annihilator.mp (kill hz) x
    rw [sub_smul, mul_smul, smul_assoc] at e
    exact sub_eq_zero.mp e
  have span (y : M) : ∃ t : K, t • v = y := by
    obtain ⟨a,ha⟩ := IsSimpleModule.toSpanSingleton_surjective (T K n) hi y
    exact ⟨diag a i,(act a).symm.trans ha⟩
  refine ⟨(finrank_eq_one_iff_of_ne_zero' v hi).mpr span,i,?_,?_⟩
  · intro a y
    obtain ⟨t,rfl⟩ := span y
    rw [smul_comm a t,act,smul_comm t]
  · intro j hj
    by_contra h
    have e := (act (E i)).symm.trans (hj (E i) v)
    simp [E,onto,h] at e
    exact hi e

/-- x.ring.noncomm.triangular.solution: radical and all simple modules. -/
theorem certificate :
    (Ring.jacobson (T K n) = N K n ∧ N K n ^ n = ⊥) ∧
    (∀ i : Fin n,
      letI := Module.compHom K (ev (K := K) i)
      IsSimpleModule (T K n) K) ∧
    ∀ (M : Type*) [AddCommGroup M] [Module K M] [Module (T K n) M]
      [IsScalarTower K (T K n) M] [IsSimpleModule (T K n) M],
      Module.finrank K M = 1 ∧ ∃! i : Fin n, ∀ (a : T K n) (v : M), a • v = diag a i • v :=
  ⟨radical,coordinate,fun M _ _ _ _ _ => classify M⟩
end
end Arche.Lessons.NoncommutativeRings.Triangular
