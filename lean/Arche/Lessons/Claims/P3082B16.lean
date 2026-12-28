import Mathlib
import Arche.Lessons.Operator.Jordan
import Arche.Lessons.FiniteLinear.Unipotent

/-!
Certificates for the claims of the inquiry "The same move" (`library/inquiries/canonical`),
batch P3082B16.
-/

namespace Arche.Lessons.Claims.P3082B16

open Module LinearMap Polynomial
open Arche.Lessons.Operator.Chains (Idx tailRank)
open Arche.Lessons.Operator.Jordan (D blocks)
open scoped Classical

/-! ### The difference is the derivative -/

section Difference

/-- The falling factorials, combined with the coefficients of `f`. -/
noncomputable def toFalling (n : ℕ) (f : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), f.coeff k • descPochhammer ℝ k

lemma falling_mem (n : ℕ) (c : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1), c k • descPochhammer ℝ k ∈ degreeLE ℝ n := by
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
  rw [mem_degreeLE]
  refine degree_le_of_natDegree_le ?_
  rw [descPochhammer_natDegree]
  exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

lemma falling_zero (n : ℕ) (c : ℕ → ℝ)
    (h : ∑ k ∈ Finset.range (n + 1), c k • descPochhammer ℝ k = 0) : ∀ k ≤ n, c k = 0 := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simpa using h
  | succ n ih =>
    have top : c (n + 1) = 0 := by
      have z := congrArg (fun p => p.coeff (n + 1)) h
      rw [Finset.sum_range_succ, coeff_add, smul_eq_C_mul (a := c (n + 1)), coeff_C_mul] at z
      have low : (∑ k ∈ Finset.range (n + 1), c k • descPochhammer ℝ k).coeff (n + 1) = 0 := by
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [smul_eq_C_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
        rw [descPochhammer_natDegree]
        exact Finset.mem_range.mp hk
      have one : (descPochhammer ℝ (n + 1)).coeff (n + 1) = 1 := by
        have m := (monic_descPochhammer ℝ (n + 1)).coeff_natDegree
        rwa [descPochhammer_natDegree] at m
      rw [low, one] at z
      simpa using z
    rw [Finset.sum_range_succ, top, zero_smul, add_zero] at h
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with l | l
    · exact ih h k (by omega)
    · obtain rfl : k = n + 1 := by omega
      exact top

lemma falling_diff (k : ℕ) :
    (descPochhammer ℝ (k + 1)).comp (X + 1) - descPochhammer ℝ (k + 1)
      = C ((k : ℝ) + 1) * descPochhammer ℝ k := by
  have a : (descPochhammer ℝ (k + 1)).comp (X + 1) = (X + 1) * descPochhammer ℝ k := by
    rw [descPochhammer_succ_left, mul_comp, X_comp, Polynomial.comp_assoc]
    simp
  rw [a, descPochhammer_succ_right, C_add, C_1, map_natCast]
  ring

/-- `difference-is-derivative`. -/
theorem difference_is_derivative (n : ℕ) :
    ∃ P : degreeLE ℝ n ≃ₗ[ℝ] degreeLE ℝ n, ∀ f : degreeLE ℝ n,
      ∃ h : derivative (f : ℝ[X]) ∈ degreeLE ℝ n, ∀ x : ℝ,
        ((P ⟨derivative (f : ℝ[X]), h⟩ : ℝ[X])).eval x
          = ((P f : ℝ[X])).eval (x + 1) - ((P f : ℝ[X])).eval x := by
  let L : degreeLE ℝ n →ₗ[ℝ] degreeLE ℝ n :=
    { toFun := fun f => ⟨toFalling n f, falling_mem n _⟩
      map_add' := fun f g => by
        ext1
        simp [toFalling, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        ext1
        simp [toFalling, mul_smul, Finset.smul_sum] }
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have z := falling_zero n (fun k => (f : ℝ[X]).coeff k) (congrArg Subtype.val hf)
    ext1
    ext k
    rcases le_or_gt k n with h | h
    · simpa using z k h
    · have d := mem_degreeLE.mp f.2
      simpa using coeff_eq_zero_of_degree_lt (d.trans_lt (by exact_mod_cast h))
  have : FiniteDimensional ℝ (degreeLE ℝ n) := by
    have le : degreeLE ℝ (n : WithBot ℕ) ≤ degreeLT ℝ (n + 1) := by
      intro p hp
      rw [mem_degreeLT]
      exact (mem_degreeLE.mp hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
    have : FiniteDimensional ℝ (degreeLT ℝ (n + 1)) :=
      Module.Finite.equiv (degreeLTEquiv ℝ (n + 1)).symm
    exact Submodule.finiteDimensional_of_le le
  refine ⟨LinearEquiv.ofInjectiveEndo L inj, fun f => ?_⟩
  have mem : derivative (f : ℝ[X]) ∈ degreeLE ℝ n :=
    mem_degreeLE.mpr ((degree_derivative_le).trans (mem_degreeLE.mp f.2))
  refine ⟨mem, fun x => ?_⟩
  obtain ⟨f', hf⟩ : ∃ f' : degreeLE ℝ n, (f' : ℝ[X]) = derivative (f : ℝ[X]) := ⟨⟨_, mem⟩, rfl⟩
  rw [show (⟨derivative (f : ℝ[X]), mem⟩ : degreeLE ℝ n) = f' from Subtype.ext hf.symm]
  have key : toFalling n f' = (toFalling n f).comp (X + 1) - toFalling n f := by
    have top : (f : ℝ[X]).coeff (n + 1) = 0 := by
      have d := mem_degreeLE.mp f.2
      exact coeff_eq_zero_of_degree_lt (d.trans_lt (by exact_mod_cast Nat.lt_succ_self n))
    have r : (toFalling n f).comp (X + 1) - toFalling n f
        = ∑ k ∈ Finset.range (n + 1),
          (f : ℝ[X]).coeff k • ((descPochhammer ℝ k).comp (X + 1) - descPochhammer ℝ k) := by
      unfold toFalling
      rw [sum_comp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.smul_comp, smul_sub]
    rw [r, Finset.sum_range_succ']
    unfold toFalling
    rw [Finset.sum_range_succ]
    have last : (f' : ℝ[X]).coeff n = 0 := by
      rw [hf, coeff_derivative, top, zero_mul]
    rw [last, zero_smul, add_zero]
    have z : (descPochhammer ℝ 0).comp (X + 1) - descPochhammer ℝ 0 = 0 := by simp
    rw [z, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [falling_diff, hf, coeff_derivative]
    simp only [smul_eq_C_mul, C_mul]
    ring
  change (toFalling n f').eval x = (toFalling n f).eval (x + 1) - (toFalling n f).eval x
  rw [key]
  simp [eval_comp]

end Difference

/-! ### Chains of a nilpotent operator -/

section Chains

universe u
variable {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A nilpotent operator has a basis of chains. -/
lemma nil_chains (T : End K V) (hT : IsNilpotent T) :
    ∃ (I : Type u) (_ : Fintype I) (m : I → ℕ) (v : I → V),
      (∀ i, 0 < m i) ∧ (∀ i, (T ^ m i) (v i) = 0) ∧
      ∃ b : Basis (Idx m) K V, ∀ i j, b ⟨i, j⟩ = (T ^ j.val) (v i) := by
  have hs : T.charpoly.Splits := by
    rw [hT.charpoly_eq_X_pow_finrank]
    exact Splits.X_pow _
  obtain ⟨I, inst, z, m, v, pos, stop, b, hb⟩ := blocks T hs
  have zz : ∀ i, z i = 0 := by
    intro i
    by_contra h
    have u : IsUnit (D T (z i)) := by
      have e : D T (z i) = -(algebraMap K (End K V) (z i) - T) := by
        rw [D, Algebra.algebraMap_eq_smul_one, neg_sub]
      rw [e]
      rw [sub_eq_add_neg]
      refine (IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg hT)
        ((Ne.isUnit h).map (algebraMap K (End K V))) (Algebra.commutes _ _).symm).neg
    have v0 : v i = 0 := by
      have inj := ((Module.End.isUnit_iff _).mp (u.pow (m i))).injective
      exact inj (by rw [stop, map_zero])
    have b0 := (hb i ⟨0, pos i⟩).1
    rw [pow_zero, one_apply_eq_self, v0] at b0
    exact b.ne_zero _ b0
  have e : ∀ i, D T (z i) = T := fun i => by rw [D, zz i, zero_smul, sub_zero]
  refine ⟨I, inst, m, v, pos, fun i => by rw [← e i]; exact stop i, b, fun i j => ?_⟩
  rw [(hb i j).1, e i]

lemma count_ge {A : Type*} [Fintype A] (l : A → ℕ) (k : ℕ) :
    Fintype.card {a // k + 1 ≤ l a} + ∑ a, (l a - (k + 1)) = ∑ a, (l a - k) := by
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> omega

lemma count_eq {A : Type*} [Fintype A] (l : A → ℕ) (k : ℕ) :
    Fintype.card {a // l a = k + 1} + Fintype.card {a // k + 1 + 1 ≤ l a}
      = Fintype.card {a // k + 1 ≤ l a} := by
  simp only [Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> omega

/-- The ranks of the powers determine the lengths of the chains. -/
lemma lengths_equiv {I J : Type*} [Fintype I] [Fintype J] (m : I → ℕ) (m' : J → ℕ)
    (hm : ∀ i, 0 < m i) (hm' : ∀ j, 0 < m' j)
    (h : ∀ k, ∑ i, (m i - k) = ∑ j, (m' j - k)) :
    ∃ e : I ≃ J, ∀ i, m' (e i) = m i := by
  have geq : ∀ k, Fintype.card {i // k + 1 ≤ m i} = Fintype.card {j // k + 1 ≤ m' j} := by
    intro k
    have a := count_ge m k
    have b := count_ge m' k
    rw [h k, h (k + 1)] at a
    omega
  have fibre (p : ℕ) : Nonempty ({i // m i = p} ≃ {j // m' j = p}) := by
    apply Fintype.card_eq.mp
    cases p with
    | zero =>
      rw [Fintype.card_eq_zero_iff.mpr ⟨fun i => (hm i.1).ne' i.2⟩,
        Fintype.card_eq_zero_iff.mpr ⟨fun j => (hm' j.1).ne' j.2⟩]
    | succ k =>
      have c := count_eq m k
      have c' := count_eq m' k
      rw [geq k, geq (k + 1)] at c
      omega
  let φ (p : ℕ) : {i // m i = p} ≃ {j // m' j = p} := (fibre p).some
  exact ⟨Equiv.ofFiberEquiv φ, fun i => Equiv.ofFiberEquiv_map φ i⟩

end Chains

/-! ### The portrait of a nilpotent move -/

lemma rank_pow_eq {K : Type*} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (N ^ k).rank = finrank K (range ((Matrix.toLinAlgEquiv' N) ^ k)) := by
  have e : (Matrix.toLinAlgEquiv' (N ^ k)) = (N ^ k).mulVecLin :=
    LinearMap.ext fun x => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  rw [← map_pow, e, Matrix.finrank_range_mulVecLin]

/-- `portrait-of-nilpotent`. -/
theorem portrait_of_nilpotent {K : Type*} [Field K] {n : ℕ} (N M : Matrix (Fin n) (Fin n) K)
    (hN : IsNilpotent N) (hM : IsNilpotent M) :
    IsConj N M ↔ ∀ k : ℕ, 1 ≤ k → (N ^ k).rank = (M ^ k).rank := by
  constructor
  · intro h k _
    obtain ⟨c, hc⟩ := h
    have hc' := hc.pow_right k
    have e : (M ^ k) = (c : Matrix (Fin n) (Fin n) K) * N ^ k * (c⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) := by
      rw [hc'.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [e, Matrix.rank_mul_eq_left_of_isUnit_det, Matrix.rank_mul_eq_right_of_isUnit_det]
    · exact (Matrix.isUnit_iff_isUnit_det _).mp c.isUnit
    · exact (Matrix.isUnit_iff_isUnit_det _).mp c⁻¹.isUnit
  · intro h
    let E := Matrix.toLinAlgEquiv' (R := K) (n := Fin n)
    have hT : IsNilpotent (E N) := hN.map E
    have hS : IsNilpotent (E M) := hM.map E
    obtain ⟨I, _, m, v, pos, stop, b, hb⟩ := nil_chains (E N) hT
    obtain ⟨J, _, m', v', pos', stop', b', hb'⟩ := nil_chains (E M) hS
    have ranks : ∀ k, finrank K (range ((E N) ^ k)) = finrank K (range ((E M) ^ k)) := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [pow_zero, pow_zero]
      · rw [← rank_pow_eq, ← rank_pow_eq, h k hk]
    obtain ⟨e, he⟩ := lengths_equiv m m' pos pos' fun k => by
      rw [← tailRank (E N) m v stop b hb, ← tailRank (E M) m' v' stop' b' hb', ranks]
    let σ : Idx m ≃ Idx m' := Equiv.sigmaCongr e fun i => finCongr (he i).symm
    let P := b.equiv b' σ
    have chain (i) (j : ℕ) : P (((E N) ^ j) (v i)) = ((E M) ^ j) (v' (e i)) := by
      by_cases hj : j < m i
      · rw [← hb i ⟨j, hj⟩, Basis.equiv_apply]
        exact hb' (e i) ⟨j, (he i).symm ▸ hj⟩
      · have s := stop' (e i)
        rw [he] at s
        rw [show j = (j - m i) + m i by omega, pow_add, pow_add, mul_apply_eq_comp,
          mul_apply_eq_comp, stop, s, map_zero, map_zero, map_zero]
    have comm : P.toLinearMap.comp (E N) = (E M).comp P.toLinearMap := by
      refine b.ext ?_
      rintro ⟨i, j⟩
      change P ((E N) (b ⟨i, j⟩)) = (E M) (P (b ⟨i, j⟩))
      rw [hb, chain, ← mul_apply_eq_comp, ← pow_succ', chain, pow_succ', mul_apply_eq_comp]
    have conj : IsConj (E N) (E M) :=
      ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv P, comm⟩
    have back := MonoidHom.map_isConj (E.symm.toAlgHom.toRingHom.toMonoidHom) conj
    have c1 : E.symm (E N) = N := E.symm_apply_apply N
    have c2 : E.symm (E M) = M := E.symm_apply_apply M
    change IsConj (E.symm (E N)) (E.symm (E M)) at back
    rwa [c1, c2] at back

/-! ### Halves of chains -/

/-- `halves-of-chains`. The pairs and the single chains are the orbits of an involution `π`. -/
theorem halves_of_chains {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : End K V) (s : ℕ) (m : Fin s → ℕ) (hm : ∀ i, 0 < m i)
    (b : Basis (Idx m) K V)
    (hT : ∀ (i : Fin s) (j : Fin (m i)),
      T (b ⟨i, j⟩) = if h : j.val + 1 < m i then b ⟨i, ⟨j.val + 1, h⟩⟩ else 0) :
    (∃ S : End K V, S ^ 2 = T) ↔
      ∃ π : Fin s → Fin s, (∀ i, π (π i) = i) ∧
        (∀ i, π i ≠ i → m i ≤ m (π i) + 1 ∧ m (π i) ≤ m i + 1) ∧ (∀ i, π i = i → m i = 1) := by
  set v : Fin s → V := fun i => b ⟨i, ⟨0, hm i⟩⟩ with hv
  have pw : ∀ (i) (j : ℕ) (h : j < m i), (T ^ j) (v i) = b ⟨i, ⟨j, h⟩⟩ := by
    intro i j
    induction j with
    | zero => intro h; rfl
    | succ j ih =>
      intro h
      rw [pow_succ', mul_apply_eq_comp, ih (by omega), hT, dite_eq_left h]
  have stop : ∀ i, (T ^ m i) (v i) = 0 := by
    intro i
    have h := hm i
    conv_lhs => rw [show m i = (m i - 1) + 1 by omega]
    rw [pow_succ', mul_apply_eq_comp, pw i (m i - 1) (by omega), hT,
      dite_eq_right (show ¬ m i - 1 + 1 < m i by omega)]
  have hb : ∀ i j, b ⟨i, j⟩ = (T ^ j.val) (v i) := fun i j => (pw i j.val j.isLt).symm
  constructor
  · rintro ⟨S, hS⟩
    have nT : IsNilpotent T := by
      refine ⟨∑ i, m i, b.ext fun ⟨i, j⟩ => ?_⟩
      have le : m i ≤ ∑ i, m i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have j0 := j.isLt
      rw [hb, ← mul_apply_eq_comp, ← pow_add,
        show (∑ i, m i) + j.val = ((∑ i, m i) + j.val - m i) + m i by omega, pow_add,
        mul_apply_eq_comp, stop, map_zero, LinearMap.zero_apply]
    have nS : IsNilpotent S := by
      rw [← hS] at nT
      exact IsNilpotent.of_pow nT
    obtain ⟨I, _, l, w, lpos, lstop, c, hc⟩ := nil_chains S nS
    let h : I × Bool → ℕ := fun p => if p.2 then l p.1 / 2 else (l p.1 + 1) / 2
    let J := {p : I × Bool // 0 < h p}
    have sums : ∀ k, ∑ i, (m i - k) = ∑ p : J, (h p.1 - k) := by
      intro k
      have a : ∑ p : J, (h p.1 - k) = ∑ p : I × Bool, (h p - k) := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun p => 0 < h p) (fun p => by simp)
          (fun p => h p - k)]
        refine Finset.sum_filter_of_ne fun p _ hp => ?_
        omega
      rw [← tailRank T m v stop b hb, ← hS, ← pow_mul, tailRank S l w lstop c hc, a,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_bool]
      simp only [h, ite_true, Bool.false_eq_true, ite_false]
      omega
    obtain ⟨e, he⟩ := lengths_equiv m (fun p : J => h p.1) hm (fun p => p.2) sums
    let sw : J → J := fun p =>
      if q : 0 < h (p.1.1, !p.1.2) then ⟨(p.1.1, !p.1.2), q⟩ else p
    have inv : ∀ p, sw (sw p) = p := by
      intro p
      by_cases q : 0 < h (p.1.1, !p.1.2)
      · have e1 : sw p = ⟨(p.1.1, !p.1.2), q⟩ := dite_eq_left q
        have q2 : 0 < h (p.1.1, !!p.1.2) := by
          rw [Bool.not_not]; exact p.2
        rw [e1]
        change (if q : 0 < h (p.1.1, !!p.1.2) then (⟨(p.1.1, !!p.1.2), q⟩ : J) else _) = p
        rw [dite_eq_left q2]
        apply Subtype.ext
        change (p.1.1, !!p.1.2) = p.1
        rw [Bool.not_not]
      · have e1 : sw p = p := dite_eq_right q
        rw [e1, e1]
    refine ⟨fun i => e.symm (sw (e i)), fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [Equiv.apply_symm_apply, inv, Equiv.symm_apply_apply]
    · have a := he i
      have a' := he (e.symm (sw (e i)))
      simp only [Equiv.apply_symm_apply] at a'
      rw [← a, ← a']
      by_cases q : 0 < h ((e i).1.1, !(e i).1.2)
      · have e1 : sw (e i) = ⟨((e i).1.1, !(e i).1.2), q⟩ := dite_eq_left q
        rw [e1]
        change h (e i).1 ≤ h ((e i).1.1, !(e i).1.2) + 1 ∧
          h ((e i).1.1, !(e i).1.2) ≤ h (e i).1 + 1
        generalize (e i).1 = p
        obtain ⟨t, x⟩ := p
        cases x <;> simp only [h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
          ite_false] <;> omega
      · have e1 : sw (e i) = e i := dite_eq_right q
        rw [e1]
        omega
    · have fixed : sw (e i) = e i := by
        have := congrArg e hi
        simpa using this
      have q : ¬ 0 < h ((e i).1.1, !(e i).1.2) := by
        intro q
        have e1 : sw (e i) = ⟨((e i).1.1, !(e i).1.2), q⟩ := dite_eq_left q
        have := congrArg (fun p : J => p.1.2) (e1.symm.trans fixed)
        exact Bool.not_ne_self _ this
      rw [← he i]
      have pos := (e i).2
      revert q pos
      generalize (e i).1 = p
      obtain ⟨t, x⟩ := p
      have := lpos t
      cases x <;> simp only [h, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true,
        ite_false] <;> omega
  · rintro ⟨π, inv, pair, single⟩
    let bb : Fin s → ℕ → V := fun i j => if h : j < m i then b ⟨i, ⟨j, h⟩⟩ else 0
    have bbT : ∀ i j, T (bb i j) = bb i (j + 1) := by
      intro i j
      by_cases h : j < m i
      · simp only [bb, dite_eq_left h]
        rw [hT]
      · simp only [bb, dite_eq_right h, dite_eq_right (show ¬ j + 1 < m i by omega), map_zero]
    let first : Fin s → Prop := fun i => m (π i) < m i ∨ (m (π i) = m i ∧ i < π i)
    let img : Idx m → V := fun p =>
      if π p.1 = p.1 then 0
      else if first p.1 then bb (π p.1) p.2.val else bb (π p.1) (p.2.val + 1)
    let S : End K V := b.constr K img
    have Sbb : ∀ i j, S (bb i j) =
        if π i = i then 0 else if first i then bb (π i) j else bb (π i) (j + 1) := by
      intro i j
      by_cases h : j < m i
      · simp only [bb, dite_eq_left h, S, Basis.constr_basis]
        rfl
      · have z : bb i j = 0 := dite_eq_right h
        rw [z, map_zero]
        split_ifs with a f
        · rfl
        · have := (pair i a).2
          have : m (π i) ≤ m i := by
            rcases f with f | f <;> omega
          have n : ¬ j < m (π i) := by omega
          simp only [bb, dite_eq_right n]
        · have := (pair i a).2
          have n : ¬ j + 1 < m (π i) := by omega
          simp only [bb, dite_eq_right n]
    refine ⟨S, b.ext fun ⟨i, j⟩ => ?_⟩
    have e : b ⟨i, j⟩ = bb i j.val := by simp only [bb, dite_eq_left j.isLt, Fin.eta]
    rw [e, pow_two, mul_apply_eq_comp, bbT, Sbb]
    by_cases a : π i = i
    · have h1 := single i a
      have j0 := j.isLt
      rw [ite_eq_left a, map_zero]
      have n : ¬ j.val + 1 < m i := by omega
      simp only [bb, dite_eq_right n]
    · have a' : π (π i) ≠ π i := by rw [inv]; exact fun h => a h.symm
      have other : first (π i) ↔ ¬ first i := by
        have ne : (i : ℕ) ≠ (π i : ℕ) := fun h => a (Fin.ext h).symm
        simp only [first, inv, Fin.lt_def]
        omega
      rw [ite_eq_right a]
      split_ifs with f
      · rw [Sbb, ite_eq_right a', ite_eq_right (fun h => other.mp h f), inv]
      · rw [Sbb, ite_eq_right a', ite_eq_left (other.mpr f), inv]

/-! ### Halves of permutations -/

section Permutations

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma period_eq_card (σ : Perm α) (x : α) (hx : σ x ≠ x) :
    Function.minimalPeriod σ x = (σ.cycleOf x).supportFinset.card := by
  have hc : (σ.cycleOf x).IsCycle := isCycle_cycleOf σ hx
  have key : ∀ k, Function.IsPeriodicPt σ k x ↔ (σ.cycleOf x).supportFinset.card ∣ k := by
    intro k
    rw [← hc.orderOf, orderOf_dvd_iff_pow_eq_one]
    change σ^[k] x = x ↔ _
    rw [← coe_pow, ← cycleOf_pow_apply_self σ x k]
    constructor
    · intro h
      exact (hc.pow_eq_one_iff).mpr ⟨x, by rwa [cycleOf_apply_self], h⟩
    · intro h
      rw [h]; rfl
  apply Nat.dvd_antisymm
  · exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ((key _).mpr dvd_rfl)
  · exact (key _).mp (Function.isPeriodicPt_minimalPeriod σ x)

/-- The points on the cycles of length `m` are `m` times as many as these cycles. -/
lemma card_period (σ : Perm α) (m : ℕ) (hm : 2 ≤ m) :
    (Finset.univ.filter fun x => Function.minimalPeriod σ x = m).card = m * σ.cycleType.count m := by
  set S := σ.cycleFactorsFinset.filter fun c => c.supportFinset.card = m with hS
  have count : σ.cycleType.count m = S.card := by
    rw [cycleType_def, Multiset.count_map, hS, Finset.card_def, Finset.filter_val]
    congr 1
    refine Multiset.filter_congr fun c _ => ?_
    exact eq_comm
  have set_eq : (Finset.univ.filter fun x => Function.minimalPeriod σ x = m)
      = S.biUnion fun c => c.supportFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hS]
    constructor
    · intro h
      have hx : σ x ≠ x := by
        intro e
        have : Function.minimalPeriod σ x = 1 := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr e
        omega
      refine ⟨σ.cycleOf x, ⟨cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_supportFinset_iff.mpr hx), ?_⟩, ?_⟩
      · rw [← period_eq_card σ x hx, h]
      · exact mem_supportFinset_cycleOf_iff.mpr ⟨SameCycle.refl _ _, mem_supportFinset_iff.mpr hx⟩
    · rintro ⟨c, ⟨hc, card⟩, hx⟩
      have e : c = σ.cycleOf x := cycle_is_cycleOf hx hc
      have hx' : σ x ≠ x := mem_supportFinset_iff.mp (mem_cycleFactorsFinset_supportFinset_le hc hx)
      rw [period_eq_card σ x hx', ← e, card]
  rw [set_eq, Finset.card_biUnion, count]
  · rw [Finset.sum_congr rfl (g := fun _ => m), Finset.sum_const, smul_eq_mul, mul_comm]
    intro c hc
    exact (Finset.mem_filter.mp hc).2
  · intro c hc d hd ne
    exact (cycleFactorsFinset_pairwise_disjoint σ (Finset.mem_filter.mp hc).1
      (Finset.mem_filter.mp hd).1 ne).disjoint_supportFinset

lemma square_even (τ : Perm α) (m : ℕ) (hm : Even m) : Even ((τ ^ 2).cycleType.count m) := by
  rcases lt_or_ge m 2 with small | big
  · have : (τ ^ 2).cycleType.count m = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro h
      have := two_le_of_mem_cycleType h
      omega
    rw [this]
    exact even_iff_two_dvd.mpr (dvd_zero 2)
  · have per : ∀ x, Function.minimalPeriod (τ ^ 2 : Perm α) x = m ↔
        Function.minimalPeriod τ x = 2 * m := by
      intro x
      rw [coe_pow, Function.minimalPeriod_iterate_eq_div_gcd two_ne_zero]
      set p := Function.minimalPeriod τ x
      rcases Nat.even_or_odd p with e | o
      · have g : Nat.gcd p 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp e)
        rw [g]
        obtain ⟨r, hr⟩ := e
        omega
      · have g : Nat.gcd p 2 = 1 := Nat.coprime_two_right.mpr o
        rw [g, Nat.div_one]
        obtain ⟨r, hr⟩ := o
        obtain ⟨t, ht⟩ := hm
        omega
    have a := card_period (τ ^ 2) m big
    have b := card_period τ (2 * m) (by omega)
    simp only [per] at a
    rw [a] at b
    have c : (τ ^ 2).cycleType.count m = 2 * τ.cycleType.count (2 * m) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < m by omega)
      rw [b]
      ring
    rw [c]
    exact even_two_mul _

/-- Two disjoint cycles of the same length are together the square of a permutation. -/
lemma two_cycles {c d : Perm α} (hc : c.IsCycle) (hd : d.IsCycle) (h : c.Disjoint d)
    (card : c.supportFinset.card = d.supportFinset.card) :
    ∃ e : Perm α, e ^ 2 = c * d ∧ e.supportFinset ⊆ c.supportFinset ∪ d.supportFinset := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (hc.isConj hd card)
  have dis := h.disjoint_supportFinset
  have dg : ∀ x, x ∈ c.supportFinset → g x ∈ d.supportFinset := by
    intro x hx
    rw [← hg, supportFinset_conj]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have gd : ∀ x, x ∈ d.supportFinset → g⁻¹ x ∈ c.supportFinset := by
    intro x hx
    rw [← hg, supportFinset_conj] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    simpa using hy
  have gg : ∀ x, g (c x) = d (g x) := by
    intro x
    rw [← hg]
    simp [mul_apply]
  let f : α → α := fun x => if x ∈ c.supportFinset then g x else if x ∈ d.supportFinset then g⁻¹ x else x
  have f1 : ∀ x, x ∈ c.supportFinset → f x = g x := fun x hx => ite_eq_left hx
  have f2 : ∀ x, x ∈ d.supportFinset → f x = g⁻¹ x := fun x hx => by
    have : x ∉ c.supportFinset := fun k => Finset.disjoint_left.mp dis k hx
    simp only [f, ite_eq_right this, ite_eq_left hx]
  have f3 : ∀ x, x ∉ c.supportFinset → x ∉ d.supportFinset → f x = x := fun x a b => by
    simp only [f, ite_eq_right a, ite_eq_right b]
  have inv : Function.Involutive f := by
    intro x
    by_cases a : x ∈ c.supportFinset
    · rw [f1 x a, f2 _ (dg x a)]
      simp
    by_cases b : x ∈ d.supportFinset
    · rw [f2 x b, f1 _ (gd x b)]
      simp
    rw [f3 x a b, f3 x a b]
  let r : Perm α := inv.toPerm f
  have key : ∀ x, f (c (f x)) = d x := by
    intro x
    by_cases a : x ∈ c.supportFinset
    · have dx : d x = x := notMem_supportFinset_iff.mp (Finset.disjoint_left.mp dis a)
      have gx := dg x a
      have cgx : c (g x) = g x := notMem_supportFinset_iff.mp (fun k => Finset.disjoint_left.mp dis k gx)
      rw [f1 x a, cgx, f2 _ gx, dx]
      simp
    by_cases b : x ∈ d.supportFinset
    · have y := gd x b
      rw [f2 x b, f1 _ (apply_mem_supportFinset.mpr y), gg]
      simp
    have cx : c x = x := notMem_supportFinset_iff.mp a
    have dx : d x = x := notMem_supportFinset_iff.mp b
    rw [f3 x a b, cx, f3 x a b, dx]
  refine ⟨c * r, ?_, ?_⟩
  · ext x
    rw [pow_two]
    change c (f (c (f x))) = c (d x)
    rw [key]
  · intro x hx
    rw [Finset.mem_union]
    by_contra no
    rw [not_or] at no
    apply mem_supportFinset_iff.mp hx
    change c (f x) = x
    rw [f3 x no.1 no.2]
    exact notMem_supportFinset_iff.mp no.1

omit [Fintype α] [DecidableEq α] in
lemma glue {a b τ υ : Perm α} (ht : τ ^ 2 = a) (hu : υ ^ 2 = b) (h : τ.Disjoint υ) :
    (τ * υ) ^ 2 = a * b := by
  rw [h.commute.mul_pow, ht, hu]

lemma half_of_cycles (S : Finset (Perm α)) (cyc : ∀ c ∈ S, c.IsCycle)
    (dis : (S : Set (Perm α)).Pairwise Perm.Disjoint)
    (ev : ∀ k, Even k → Even (S.filter fun c => c.supportFinset.card = k).card) :
    ∃ τ : Perm α, τ ^ 2 = S.noncommProd _root_.id (dis.imp fun _ _ h => h.commute) ∧
      τ.supportFinset ⊆ S.biUnion fun c => c.supportFinset := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨1, by rw [one_pow, Finset.noncommProd_empty], by simp⟩
  have hcc := cyc c hc
  have sub : ∀ R : Finset (Perm α), R ⊆ S → (R : Set (Perm α)).Pairwise Perm.Disjoint :=
    fun R h => dis.mono (by exact_mod_cast h)
  have rest_disjoint : ∀ (e : Perm α) (R : Finset (Perm α)) (U : Finset α), e.supportFinset ⊆ U →
      e.supportFinset ⊆ e.supportFinset → (∀ d ∈ R, _root_.Disjoint U d.supportFinset) →
      ∀ τ : Perm α, τ.supportFinset ⊆ R.biUnion (fun d => d.supportFinset) → e.Disjoint τ := by
    intro e R U he _ hR τ hτ
    rw [disjoint_iff_disjoint_supportFinset]
    refine Finset.disjoint_of_subset_left he (Finset.disjoint_of_subset_right hτ ?_)
    exact (Finset.disjoint_biUnion_right _ _ _).mpr hR
  by_cases odd : Odd c.supportFinset.card
  · set R := S.erase c with hR
    have RS : R ⊂ S := Finset.erase_ssubset hc
    have evR : ∀ k, Even k → Even (R.filter fun c => c.supportFinset.card = k).card := by
      intro k hk
      have : R.filter (fun c => c.supportFinset.card = k) = S.filter (fun c => c.supportFinset.card = k) := by
        rw [hR, Finset.filter_erase, Finset.erase_eq_of_notMem]
        intro h
        rw [Finset.mem_filter] at h
        exact Nat.not_even_iff_odd.mpr odd (h.2 ▸ hk)
      rw [this]
      exact ev k hk
    obtain ⟨τ, h2, hs⟩ := ih R RS (fun d hd => cyc d (Finset.mem_of_mem_erase hd))
      (sub R (Finset.erase_subset _ _)) evR
    obtain ⟨r, hr⟩ := odd
    set t := c ^ (r + 1) with ht
    have t2 : t ^ 2 = c := by
      rw [ht, ← pow_mul, show (r + 1) * 2 = (2 * r + 1) + 1 by ring, ← hr, pow_succ,
        ← hcc.orderOf, pow_orderOf_eq_one, one_mul]
    have ts : t.supportFinset ⊆ c.supportFinset := supportFinset_pow_subset c (r + 1)
    have dj : t.Disjoint τ := by
      refine rest_disjoint t R c.supportFinset ts (Finset.Subset.refl _) (fun d hd => ?_) τ hs
      have := Finset.mem_erase.mp hd
      exact (dis hc this.2 this.1.symm).disjoint_supportFinset
    refine ⟨t * τ, ?_, ?_⟩
    · rw [glue t2 h2 dj]
      exact Finset.mul_noncommProd_erase S hc _root_.id _
    · refine dj.supportFinset_mul ▸ Finset.union_subset ?_ ?_
      · exact ts.trans (Finset.subset_biUnion_of_mem (fun d : Perm α => d.supportFinset) hc)
      · exact hs.trans (Finset.biUnion_subset_biUnion_of_subset_left _ RS.subset)
  · rw [Nat.not_odd_iff_even] at odd
    set k := c.supportFinset.card with hk
    have two : 2 ≤ (S.filter fun d => d.supportFinset.card = k).card := by
      have pos : 0 < (S.filter fun d => d.supportFinset.card = k).card :=
        Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hk.symm⟩⟩
      obtain ⟨r, hr⟩ := ev k odd
      omega
    obtain ⟨d, hd, ne⟩ := Finset.exists_mem_ne (s := S.filter fun d => d.supportFinset.card = k)
      (by omega) c
    rw [Finset.mem_filter] at hd
    obtain ⟨dS, dk⟩ := hd
    set R := (S.erase c).erase d with hR
    have dE : d ∈ S.erase c := Finset.mem_erase.mpr ⟨ne, dS⟩
    have RS : R ⊂ S :=
      lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hc)
    have RsubS : R ⊆ S := RS.subset
    have evR : ∀ j, Even j → Even (R.filter fun c => c.supportFinset.card = j).card := by
      intro j hj
      have f : R.filter (fun c => c.supportFinset.card = j)
          = ((S.filter fun c => c.supportFinset.card = j).erase c).erase d := by
        rw [hR, Finset.filter_erase, Finset.filter_erase]
      rw [f]
      by_cases jk : j = k
      · subst jk
        have m1 : c ∈ S.filter fun d => d.supportFinset.card = k := Finset.mem_filter.mpr ⟨hc, hk.symm⟩
        have m2 : d ∈ (S.filter fun d => d.supportFinset.card = k).erase c :=
          Finset.mem_erase.mpr ⟨ne, Finset.mem_filter.mpr ⟨dS, dk⟩⟩
        rw [Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1]
        obtain ⟨r, hr⟩ := ev k odd
        exact ⟨r - 1, by omega⟩
      · rw [Finset.erase_eq_of_notMem, Finset.erase_eq_of_notMem]
        · exact ev j hj
        · intro h
          rw [Finset.mem_filter] at h
          exact jk (h.2.symm.trans hk.symm)
        · intro h
          have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
          exact jk (this.symm.trans dk)
    have RE : ∀ x ∈ R, x ∈ S ∧ x ≠ c ∧ x ≠ d := by
      intro x hx
      have a := Finset.mem_erase.mp hx
      have b := Finset.mem_erase.mp a.2
      exact ⟨b.2, b.1, a.1⟩
    obtain ⟨τ, h2, hs⟩ := ih R RS (fun x hx => cyc x (RsubS hx)) (sub R RsubS) evR
    obtain ⟨e, e2, es⟩ := two_cycles hcc (cyc d dS) (dis hc dS ne.symm) (hk.symm.trans dk.symm)
    have dj : e.Disjoint τ := by
      refine rest_disjoint e R _ es (Finset.Subset.refl _) (fun x hx => ?_) τ hs
      obtain ⟨xS, xc, xd⟩ := RE x hx
      rw [Finset.disjoint_union_left]
      exact ⟨(dis hc xS xc.symm).disjoint_supportFinset, (dis dS xS xd.symm).disjoint_supportFinset⟩
    refine ⟨e * τ, ?_, ?_⟩
    · rw [glue e2 h2 dj, mul_assoc]
      have first := Finset.mul_noncommProd_erase S hc _root_.id (dis.imp fun _ _ h => h.commute)
      refine Eq.trans ?_ first
      change c * (d * _) = c * _
      congr 1
      exact Finset.mul_noncommProd_erase (S.erase c) dE _root_.id _
    · refine dj.supportFinset_mul ▸ Finset.union_subset ?_ ?_
      · refine es.trans (Finset.union_subset ?_ ?_)
        · exact Finset.subset_biUnion_of_mem (fun d : Perm α => d.supportFinset) hc
        · exact Finset.subset_biUnion_of_mem (fun d : Perm α => d.supportFinset) dS
      · exact hs.trans (Finset.biUnion_subset_biUnion_of_subset_left _ RsubS)

/-- `halves-of-permutations`. -/
theorem halves_of_permutations (σ : Perm α) :
    (∃ τ : Perm α, τ ^ 2 = σ) ↔ ∀ m, Even m → Even (σ.cycleType.count m) := by
  constructor
  · rintro ⟨τ, rfl⟩ m hm
    exact square_even τ m hm
  · intro h
    have ev : ∀ k, Even k → Even (σ.cycleFactorsFinset.filter fun c => c.supportFinset.card = k).card := by
      intro k hk
      have count : σ.cycleType.count k
          = (σ.cycleFactorsFinset.filter fun c => c.supportFinset.card = k).card := by
        rw [cycleType_def, Multiset.count_map, Finset.card_def, Finset.filter_val]
        congr 1
        refine Multiset.filter_congr fun c _ => ?_
        exact eq_comm
      rw [← count]
      exact h k hk
    obtain ⟨τ, t, _⟩ := half_of_cycles σ.cycleFactorsFinset
      (fun c hc => (mem_cycleFactorsFinset_iff.mp hc).1)
      (cycleFactorsFinset_pairwise_disjoint σ) ev
    exact ⟨τ, t.trans (cycleFactorsFinset_noncommProd σ _)⟩

end Permutations

/-! ### No half of a mirror -/

/-- `no-half-of-a-mirror`. -/
theorem no_half_of_a_mirror :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S ^ 2 = !![-1, 0; 0, 1] := by
  rintro ⟨S, hS⟩
  have h := congrArg Matrix.det hS
  rw [Matrix.det_pow, Matrix.det_fin_two_of] at h
  nlinarith [sq_nonneg S.det]

/-! ### Ending in holes -/

section Holes

/-- Following the arrows from `a` one arrives in a hole. -/
inductive Reach {α β : Type*} (f : α → α ⊕ β) : α → Prop
  | hole {a : α} {b : β} : f a = Sum.inr b → Reach f a
  | step {a a' : α} : f a = Sum.inl a' → Reach f a' → Reach f a

/-- The number of the maps under which every point ends in a hole. -/
noncomputable def good (α β : Type*) : ℕ := Nat.card {f : α → α ⊕ β // ∀ a, Reach f a}

lemma binomial_derivative (p k : ℕ) :
    ∑ j ∈ Finset.range (p + 1 + 1), (p + 1).choose j * (j * k ^ j * (p + 1) ^ (p + 1 - j))
      = (p + 1) * k * (k + (p + 1)) ^ p := by
  rw [Finset.sum_range_succ']
  conv_rhs => rw [add_pow, Finset.mul_sum]
  simp only [zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (p + 1).choose (i + 1) * (i + 1) = (p + 1) * p.choose i := by
    rw [Nat.add_one_mul_choose_eq]
  rw [show p + 1 - (i + 1) = p - i by omega, pow_succ, Nat.cast_id]
  calc _ = ((p + 1).choose (i + 1) * (i + 1)) * (k ^ i * k * (p + 1) ^ (p - i)) := by ring
    _ = _ := by rw [e]; ring

lemma good_count (n : ℕ) : ∀ (α β : Type) [Fintype α] [Fintype β], Fintype.card α = n →
    good α β * (n + Fintype.card β) = Fintype.card β * (n + Fintype.card β) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro α β _ _ hn
  set k := Fintype.card β with hk
  rcases Nat.eq_zero_or_pos n with n0 | npos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (hn.trans n0)
    have one : good α β = 1 := by
      have : Unique {f : α → α ⊕ β // ∀ a, Reach f a} :=
        { default := ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩
          uniq := fun f => Subtype.ext (funext fun a => isEmptyElim a) }
      exact Nat.card_unique
    rw [one, n0]
    simp
  · let J : {f : α → α ⊕ β // ∀ a, Reach f a} → Finset α :=
      fun f => Finset.univ.filter fun a => (f.1 a).isRight = true
    have total : good α β = ∑ A : Finset α, Nat.card {f // J f = A} := by
      unfold good
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv J).symm
    have fibre : ∀ A : Finset α,
        n * Nat.card {f // J f = A} = A.card * k ^ A.card * n ^ (n - A.card) := by
      intro A
      rcases A.eq_empty_or_nonempty with rfl | ne
      · have : IsEmpty {f // J f = ∅} := by
          refine ⟨fun ⟨f, hf⟩ => ?_⟩
          have nr : ∀ a b, f.1 a ≠ Sum.inr b := by
            intro a b e
            have : a ∈ J f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e]; rfl⟩
            rw [hf] at this
            exact Finset.notMem_empty _ this
          have no : ∀ a, Reach f.1 a → False := by
            intro a h
            induction h with
            | hole e => exact nr _ _ e
            | step _ _ ih => exact ih
          have : Nonempty α := Fintype.card_pos_iff.mp (hn ▸ npos)
          exact no _ (f.2 this.some)
        rw [Nat.card_of_isEmpty]
        simp
      · let R := {a : α // a ∉ A}
        let H := {a : α // a ∈ A}
        let σ : α ≃ R ⊕ H := (Equiv.sumCompl fun a => a ∈ A).symm.trans (Equiv.sumComm _ _)
        have σin : ∀ a (h : a ∈ A), σ a = Sum.inr ⟨a, h⟩ := by
          intro a h
          simp [σ, h]
        have σout : ∀ a (h : a ∉ A), σ a = Sum.inl ⟨a, h⟩ := by
          intro a h
          simp [σ, h]
        let F : (H → β) → (R → R ⊕ H) → α → α ⊕ β := fun g h a =>
          if m : a ∈ A then Sum.inr (g ⟨a, m⟩) else Sum.inl (σ.symm (h ⟨a, m⟩))
        have Fin_ : ∀ g h a (m : a ∈ A), F g h a = Sum.inr (g ⟨a, m⟩) := fun g h a m => dite_eq_left m
        have Fout : ∀ g h a (m : a ∉ A), F g h a = Sum.inl (σ.symm (h ⟨a, m⟩)) :=
          fun g h a m => dite_eq_right m
        have F_A : ∀ g h (a : α), (F g h a).isRight = true ↔ a ∈ A := by
          intro g h a
          by_cases m : a ∈ A
          · rw [Fin_ g h a m]; simp [m]
          · rw [Fout g h a m]; simp [m]
        have down : ∀ g h a, Reach (F g h) a → ∀ m : a ∉ A, Reach h ⟨a, m⟩ := by
          intro g h a r
          induction r with
          | hole e =>
            intro m
            rw [Fout g h _ m] at e
            exact (Sum.inl_ne_inr e).elim
          | @step a a' e _ ih =>
            intro m
            rw [Fout g h _ m] at e
            have e' : h ⟨a, m⟩ = σ a' := by
              rw [← Sum.inl.inj e, Equiv.apply_symm_apply]
            by_cases m' : a' ∈ A
            · exact Reach.hole (e'.trans (σin a' m'))
            · exact Reach.step (e'.trans (σout a' m')) (ih m')
        have up : ∀ g h (r : R), Reach h r → Reach (F g h) r.1 := by
          intro g h r rr
          induction rr with
          | @hole r j e =>
            have s : σ.symm (h r) = j.1 := by
              rw [e, ← σin j.1 j.2, Equiv.symm_apply_apply]
            refine Reach.step (a' := j.1) ?_ (Reach.hole (Fin_ g h j.1 j.2))
            rw [Fout g h _ r.2, ← s]
          | @step r r' e _ ih =>
            have s : σ.symm (h r) = r'.1 := by
              rw [e, ← σout r'.1 r'.2, Equiv.symm_apply_apply]
            refine Reach.step (a' := r'.1) ?_ ih
            rw [Fout g h _ r.2, ← s]
        have all : ∀ g h, (∀ r, Reach h r) → ∀ a, Reach (F g h) a := by
          intro g h hh a
          by_cases m : a ∈ A
          · exact Reach.hole (Fin_ g h a m)
          · exact up g h ⟨a, m⟩ (hh _)
        let Φ : (H → β) × {h : R → R ⊕ H // ∀ r, Reach h r} → {f // J f = A} :=
          fun p => ⟨⟨F p.1 p.2.1, all p.1 p.2.1 p.2.2⟩, by
            ext a
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
            exact F_A _ _ a⟩
        have bij : Function.Bijective Φ := by
          constructor
          · rintro ⟨g, h⟩ ⟨g', h'⟩ e
            have e' : F g h.1 = F g' h'.1 := congrArg (fun f => f.1.1) e
            refine Prod.ext (funext fun x => ?_) (Subtype.ext (funext fun r => ?_))
            · have := congrFun e' x.1
              rw [Fin_ _ _ _ x.2, Fin_ _ _ _ x.2] at this
              exact Sum.inr.inj this
            · have := congrFun e' r.1
              rw [Fout _ _ _ r.2, Fout _ _ _ r.2] at this
              exact σ.symm.injective (Sum.inl.inj this)
          · rintro ⟨⟨f, hf⟩, hA⟩
            have memA : ∀ a, a ∈ A ↔ (f a).isRight = true := by
              intro a
              rw [← hA]
              simp [J]
            have r1 : ∀ x : H, ∃ b, f x.1 = Sum.inr b := by
              intro x
              exact Sum.isRight_iff.mp ((memA x.1).mp x.2)
            have r2 : ∀ r : R, ∃ a, f r.1 = Sum.inl a := by
              intro r
              have c : ¬ (f r.1).isRight = true := fun c => r.2 ((memA r.1).mpr c)
              cases h : f r.1 with
              | inl a => exact ⟨a, rfl⟩
              | inr b => exact (c (by rw [h]; rfl)).elim
            choose g hg using r1
            choose t ht using r2
            have eq : F g (fun r => σ (t r)) = f := by
              funext a
              by_cases m : a ∈ A
              · exact (Fin_ g (fun r => σ (t r)) a m).trans (hg ⟨a, m⟩).symm
              · refine (Fout g (fun r => σ (t r)) a m).trans ?_
                rw [Equiv.symm_apply_apply]
                exact (ht ⟨a, m⟩).symm
            have reach : ∀ r : R, Reach (fun r => σ (t r)) r := by
              intro r
              exact down g _ r.1 (eq.symm ▸ hf r.1) r.2
            exact ⟨(g, ⟨_, reach⟩), Subtype.ext (Subtype.ext eq)⟩
        have card : Nat.card {f // J f = A} = k ^ A.card * good R H := by
          rw [← Nat.card_congr (Equiv.ofBijective Φ bij), Nat.card_prod, Nat.card_fun,
            Nat.card_eq_fintype_card (α := β), ← hk, Nat.card_eq_fintype_card (α := H),
            Fintype.card_coe]
          rfl
        have le : A.card ≤ n := hn ▸ A.card_le_univ
        have cR : Fintype.card R = n - A.card := by
          rw [Fintype.card_subtype_compl, hn, Fintype.card_coe]
        have lt : n - A.card < n := by
          have := ne.card_pos
          omega
        have ih' := ih (n - A.card) lt R H cR
        have cH : Fintype.card H = A.card := Fintype.card_coe A
        rw [cH, show n - A.card + A.card = n by omega] at ih'
        rw [card]
        calc n * (k ^ A.card * good R H) = k ^ A.card * (good R H * n) := by ring
          _ = A.card * k ^ A.card * n ^ (n - A.card) := by rw [ih']; ring
    have sum : n * good α β
        = ∑ j ∈ Finset.range (n + 1), n.choose j * (j * k ^ j * n ^ (n - j)) := by
      rw [total, Finset.mul_sum]
      simp only [fibre]
      rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
        (fun j => j * k ^ j * n ^ (n - j)), Finset.card_univ, hn]
      simp only [smul_eq_mul]
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    rw [binomial_derivative, mul_assoc] at sum
    have g := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p) sum
    rw [g, add_comm k (p + 1), pow_succ, mul_assoc]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The map on all of `X` that leaves the holes where they are. -/
def extend (H : Finset X) (f : {x // x ∉ H} → X) (x : X) : X :=
  if h : x ∈ H then x else f ⟨x, h⟩

lemma card_holes (H : Finset X) :
    Nat.card {f : {x // x ∉ H} → X // ∀ x : {x // x ∉ H}, ∃ t : ℕ, (extend H f)^[t] x.1 ∈ H}
      * Fintype.card X = H.card * Fintype.card X ^ (Fintype.card X - H.card) := by
  let α := {x : X // x ∉ H}
  let β := {x : X // x ∈ H}
  let σ : X ≃ α ⊕ β := (Equiv.sumCompl fun a => a ∈ H).symm.trans (Equiv.sumComm _ _)
  have σin : ∀ a (h : a ∈ H), σ a = Sum.inr ⟨a, h⟩ := by
    intro a h
    simp [σ, h]
  have σout : ∀ a (h : a ∉ H), σ a = Sum.inl ⟨a, h⟩ := by
    intro a h
    simp [σ, h]
  have iff : ∀ (f : α → X) (x : α),
      (∃ t : ℕ, (extend H f)^[t] x.1 ∈ H) ↔ Reach (fun a => σ (f a)) x := by
    intro f
    have out : ∀ (a : X) (m : a ∉ H), extend H f a = f ⟨a, m⟩ := fun a m => dite_eq_right m
    have fwd : ∀ (t : ℕ) (a : X) (m : a ∉ H), (extend H f)^[t] a ∈ H →
        Reach (fun a => σ (f a)) ⟨a, m⟩ := by
      intro t
      induction t with
      | zero => intro a m h; exact (m h).elim
      | succ t ih =>
        intro a m h
        rw [Function.iterate_succ_apply, out a m] at h
        by_cases m' : f ⟨a, m⟩ ∈ H
        · exact Reach.hole (σin _ m')
        · exact Reach.step (σout _ m') (ih _ m' h)
    have bwd : ∀ a : α, Reach (fun a => σ (f a)) a → ∃ t : ℕ, (extend H f)^[t] a.1 ∈ H := by
      intro a r
      induction r with
      | @hole a b e =>
        have s : f a = b.1 := σ.injective (e.trans (σin b.1 b.2).symm)
        exact ⟨1, by rw [Function.iterate_one, out a.1 a.2, Subtype.coe_eta, s]; exact b.2⟩
      | @step a a' e _ ih =>
        have s : f a = a'.1 := σ.injective (e.trans (σout a'.1 a'.2).symm)
        obtain ⟨t, ht⟩ := ih
        exact ⟨t + 1, by rw [Function.iterate_succ_apply, out a.1 a.2, Subtype.coe_eta, s]; exact ht⟩
    exact fun x => ⟨fun ⟨t, ht⟩ => fwd t x.1 x.2 ht, bwd x⟩
  have card : Nat.card {f : α → X // ∀ x : α, ∃ t : ℕ, (extend H f)^[t] x.1 ∈ H} = good α β := by
    refine Nat.card_congr ((Equiv.arrowCongr (Equiv.refl α) σ).subtypeEquiv fun f => ?_)
    exact forall_congr' fun x => iff f x
  have cb : Fintype.card β = H.card := Fintype.card_coe H
  have ca : Fintype.card α = Fintype.card X - H.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have := good_count _ α β ca
  rw [cb, Nat.sub_add_cancel H.card_le_univ] at this
  rw [card]
  exact this

/-- `ending-in-holes`. -/
theorem ending_in_holes (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hX : Fintype.card X = n)
    (H : Finset X) (hH : H.card = k) :
    (Nat.card {f : {x // x ∉ H} → X //
        ∀ x : {x // x ∉ H}, ∃ t : ℕ, (extend H f)^[t] x.1 ∈ H} : ℚ)
      = (k : ℚ) / n * (n : ℚ) ^ (n - k) := by
  have h := card_holes H
  rw [hX, hH] at h
  have n0 : (n : ℚ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast this.ne'
  rw [div_mul_eq_mul_div, eq_div_iff n0]
  exact_mod_cast h

/-- `ending-at-one-place`. -/
theorem ending_at_one_place (n : ℕ) (hn : 1 ≤ n) (hX : Fintype.card X = n) :
    Nat.card (X → X) = n ^ n ∧
    Nat.card {f : X → X // ∃ t : ℕ, 1 ≤ t ∧ ∃ z : X, ∀ x, f^[t] x = z} = n ^ (n - 1) := by
  refine ⟨by rw [Nat.card_fun, Nat.card_eq_fintype_card, hX], ?_⟩
  let E : X → (X → X) → Prop := fun z f => f z = z ∧ ∀ x, ∃ t : ℕ, f^[t] x = z
  have stay : ∀ (f : X → X) (z x : X), f z = z → ∀ t s, f^[t] x = z → t ≤ s → f^[s] x = z := by
    intro f z x fz t s h le
    rw [show s = (s - t) + t by omega, Function.iterate_add_apply, h]
    exact Function.iterate_fixed fz _
  have iff : ∀ f : X → X, (∃ t : ℕ, 1 ≤ t ∧ ∃ z : X, ∀ x, f^[t] x = z) ↔ ∃ z, E z f := by
    intro f
    constructor
    · rintro ⟨t, _, z, h⟩
      refine ⟨z, ?_, fun x => ⟨t, h x⟩⟩
      have a := h (f z)
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h z] at a
      exact a
    · rintro ⟨z, fz, h⟩
      choose t ht using h
      refine ⟨Finset.univ.sup t + 1, by omega, z, fun x => ?_⟩
      refine stay f z x fz (t x) _ (ht x) ?_
      have := Finset.le_sup (f := t) (Finset.mem_univ x)
      omega
  have uniq : ∀ (f : X → X) z w, E z f → E w f → z = w := by
    intro f z w ⟨fz, _⟩ ⟨fw, hw⟩
    obtain ⟨t, ht⟩ := hw z
    rwa [Function.iterate_fixed fz] at ht
  have total : Nat.card {f : X → X // ∃ t : ℕ, 1 ≤ t ∧ ∃ z : X, ∀ x, f^[t] x = z}
      = ∑ z : X, Nat.card {f // E z f} := by
    rw [← Nat.card_sigma]
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun p : Σ z, {f // E z f} => ⟨p.2.1, (iff _).mpr ⟨p.1, p.2.2⟩⟩) ⟨?_, ?_⟩)
    · rintro ⟨z, f, hf⟩ ⟨w, g, hg⟩ e
      obtain rfl : f = g := congrArg Subtype.val e
      obtain rfl := uniq f z w hf hg
      rfl
    · rintro ⟨f, hf⟩
      obtain ⟨z, hz⟩ := (iff f).mp hf
      exact ⟨⟨z, f, hz⟩, rfl⟩
  have one : ∀ z : X, Nat.card {f // E z f} * n = n ^ (n - 1) := by
    intro z
    let H : Finset X := {z}
    have e : {f // E z f} ≃
        {g : {x // x ∉ H} → X // ∀ x : {x // x ∉ H}, ∃ t : ℕ, (extend H g)^[t] x.1 ∈ H} := by
      have ext_eq : ∀ f : X → X, f z = z → extend H (fun x => f x.1) = f := by
        intro f fz
        funext x
        by_cases h : x ∈ H
        · rw [extend, dite_eq_left h]
          rw [Finset.mem_singleton] at h
          rw [h, fz]
        · rw [extend, dite_eq_right h]
      have back_z : ∀ g : {x // x ∉ H} → X, extend H g z = z :=
        fun g => dite_eq_left (Finset.mem_singleton_self z)
      have back : ∀ g : {x // x ∉ H} → X, (fun x : {x // x ∉ H} => extend H g x.1) = g := by
        intro g
        funext x
        rw [extend, dite_eq_right x.2]
      refine
        { toFun := fun f => ⟨fun x => f.1 x.1, fun x => ?_⟩
          invFun := fun g => ⟨extend H g.1, back_z _, fun x => ?_⟩
          left_inv := fun f => Subtype.ext (ext_eq f.1 f.2.1)
          right_inv := fun g => Subtype.ext (back g.1) }
      · rw [ext_eq f.1 f.2.1]
        obtain ⟨t, ht⟩ := f.2.2 x.1
        exact ⟨t, Finset.mem_singleton.mpr ht⟩
      · by_cases h : x ∈ H
        · exact ⟨0, Finset.mem_singleton.mp h⟩
        · obtain ⟨t, ht⟩ := g.2 ⟨x, h⟩
          exact ⟨t, Finset.mem_singleton.mp ht⟩
    have h := card_holes H
    rw [hX, Finset.card_singleton, one_mul] at h
    rw [Nat.card_congr e]
    exact h
  have sum : (∑ z : X, Nat.card {f // E z f}) * n = n * n ^ (n - 1) := by
    rw [Finset.sum_mul]
    simp only [one]
    rw [Finset.sum_const, Finset.card_univ, hX, smul_eq_mul]
  rw [total]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (sum.trans (mul_comm _ _))

end Holes

/-! ### The invertible and the nilpotent part -/

/-- `invertible-and-nilpotent-part`. -/
theorem invertible_and_nilpotent_part {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : End K V) :
    ∃! p : Submodule K V × Submodule K V, IsCompl p.1 p.2 ∧
      ∃ (hU : ∀ x ∈ p.1, A x ∈ p.1) (hW : ∀ x ∈ p.2, A x ∈ p.2),
        Function.Bijective (A.restrict hU) ∧ IsNilpotent (A.restrict hW) := by
  obtain ⟨m0, hm⟩ := Filter.eventually_atTop.mp
    (A.eventually_isCompl_ker_pow_range_pow.and
      (A.eventually_iInf_range_pow_eq.and A.eventually_iSup_ker_pow_eq))
  set m := m0 + 1 with hmdef
  obtain ⟨c, rU, kW⟩ := hm m (by omega)
  obtain ⟨_, rU', _⟩ := hm (m + 1) (by omega)
  have stab : LinearMap.range (A ^ (m + 1)) = LinearMap.range (A ^ m) := rU'.symm.trans rU
  have hU : ∀ x ∈ LinearMap.range (A ^ m), A x ∈ LinearMap.range (A ^ m) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨A y, ?_⟩
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  have hW : ∀ x ∈ LinearMap.ker (A ^ m), A x ∈ LinearMap.ker (A ^ m) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hx, map_zero]
  have bij : Function.Bijective (A.restrict hU) := by
    have surj : Function.Surjective (A.restrict hU) := by
      rintro ⟨x, hx⟩
      rw [← stab] at hx
      obtain ⟨y, rfl⟩ := hx
      refine ⟨⟨(A ^ m) y, y, rfl⟩, Subtype.ext ?_⟩
      change A ((A ^ m) y) = (A ^ (m + 1)) y
      rw [pow_succ' A m]
      rfl
    exact ⟨LinearMap.injective_iff_surjective.mpr surj, surj⟩
  have nil : IsNilpotent (A.restrict hW) := by
    refine ⟨m, ?_⟩
    ext ⟨x, hx⟩
    rw [Module.End.pow_restrict]
    exact LinearMap.mem_ker.mp hx
  refine ⟨(LinearMap.range (A ^ m), LinearMap.ker (A ^ m)), ⟨c.symm, hU, hW, bij, nil⟩, ?_⟩
  rintro ⟨U, W⟩ ⟨c', hU', hW', bij', ⟨a, ha⟩⟩
  obtain ⟨_, rUk, _⟩ := hm (m + a) (by omega)
  have Uk : LinearMap.range (A ^ (m + a)) = LinearMap.range (A ^ m) := rUk.symm.trans rU
  set k := m + a
  have Wk : ∀ x ∈ W, (A ^ k) x = 0 := by
    intro x hx
    have z : ((A.restrict hW') ^ a) ⟨x, hx⟩ = 0 := by rw [ha]; rfl
    rw [Module.End.pow_restrict] at z
    have z' : (A ^ a) x = 0 := congrArg Subtype.val z
    rw [show k = m + a from rfl, pow_add, mul_apply_eq_comp, z', map_zero]
  have mapU : U.map A = U := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hU' y hy
    · intro x hx
      obtain ⟨⟨y, hy⟩, e⟩ := bij'.surjective ⟨x, hx⟩
      exact ⟨y, hy, congrArg Subtype.val e⟩
  have powU : ∀ j, U.map (A ^ j) = U := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact Submodule.map_id U
    | succ j ih =>
      rw [pow_succ, show U.map (A ^ j * A) = (U.map A).map (A ^ j) from
        Submodule.map_comp A (A ^ j) U, mapU, ih]
  have eqU : U = LinearMap.range (A ^ m) := by
    rw [← Uk]
    apply le_antisymm
    · intro x hx
      rw [← powU k] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact ⟨y, rfl⟩
    · rintro _ ⟨v, rfl⟩
      have v' : v ∈ U ⊔ W := by rw [c'.sup_eq_top]; trivial
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp v'
      rw [map_add, Wk w hw, add_zero, ← powU k]
      exact ⟨u, hu, rfl⟩
  have leW : W ≤ LinearMap.ker (A ^ m) := by
    intro x hx
    have le : LinearMap.ker (A ^ k) ≤ LinearMap.ker (A ^ m) := by
      obtain ⟨_, _, kWk⟩ := hm k (by omega)
      exact (kWk.symm.trans kW).le
    exact le (Wk x hx)
  have eqW : W = LinearMap.ker (A ^ m) := by
    refine Submodule.eq_of_le_of_finrank_eq leW ?_
    have d1 := Submodule.finrank_add_eq_of_isCompl c'
    have d2 := Submodule.finrank_add_eq_of_isCompl c
    rw [eqU] at d1
    dsimp only at d1 d2 ⊢
    omega
  rw [eqU, eqW]

/-! ### The number of nilpotent matrices -/

/-- `number-of-nilpotent`. -/
theorem number_of_nilpotent (F : Type*) [Field F] [Finite F] (q : ℕ) (hq : Nat.card F = q)
    (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {A : Matrix (Fin n) (Fin n) F // IsNilpotent A} = q ^ (n ^ 2 - n) := by
  rw [← hq]
  exact (Arche.Lessons.FiniteLinear.Unipotent.unipotent F n hn).1

end Arche.Lessons.Claims.P3082B16
