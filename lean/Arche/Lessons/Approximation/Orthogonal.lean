import Mathlib

open Polynomial Set
namespace Arche.Lessons.Approximation.Orthogonal

open MeasureTheory Filter
open scoped Topology
noncomputable section

/-- An open interval, possibly unbounded, with the given weight and moments. -/
structure Weight where
  I : Set ℝ
  op : IsOpen I
  ne : I.Nonempty
  interval : OrdConnected I
  w : ℝ → ℝ
  cont : ContinuousOn w I
  pos : ∀ x ∈ I, 0 < w x
  moments : ∀ k : ℕ, IntegrableOn (fun x => |x|^k * w x) I

namespace Weight
variable (W : Weight)

lemma integrable (p : ℝ[X]) : IntegrableOn (fun x => p.eval x * W.w x) W.I := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, add_mul]
    exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial, mul_assoc]
    apply Integrable.const_mul
    apply Integrable.mono' (W.moments n)
    · exact (((continuous_id.pow n).continuousOn.mul W.cont).aestronglyMeasurable W.op.measurableSet)
    · filter_upwards [ae_restrict_mem W.op.measurableSet] with x hx
      simp [Real.norm_eq_abs, abs_of_pos (W.pos x hx)]

def L : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in W.I, p.eval x * W.w x
  map_add' p q := by
    simp only [eval_add, add_mul]
    exact integral_add (W.integrable p) (W.integrable q)
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul _ _

lemma positive (p : ℝ[X]) (nz : p ≠ 0) (h : ∀ x ∈ W.I, 0 ≤ p.eval x) :
    0 < W.L p := by
  have ae : 0 ≤ᵐ[volume.restrict W.I] (fun x => p.eval x * W.w x) := by
    filter_upwards [ae_restrict_mem W.op.measurableSet] with x hx
    exact mul_nonneg (h x hx) (W.pos x hx).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae ae (W.integrable p)).mpr
  obtain ⟨y,hy⟩ := W.ne
  have ex : ∃ t ∈ W.I, p.eval t ≠ 0 := by
    by_contra! e
    apply nz
    apply eq_of_infinite_eval_eq
    exact (infinite_of_mem_nhds y (W.op.mem_nhds hy)).mono fun x hx => by
      change p.eval x = (0:ℝ[X]).eval x
      rw [eval_zero, e x hx]
  obtain ⟨x,hx,v⟩ := ex
  apply Measure.measure_pos_of_mem_nhds volume (x := x)
  have c := (p.continuous.continuousAt.mul ((W.cont x hx).continuousAt (W.op.mem_nhds hx)))
  exact inter_mem (c.eventually_ne (mul_ne_zero v (W.pos x hx).ne')) (W.op.mem_nhds hx)

lemma square (p : ℝ[X]) (nz : p ≠ 0) : 0 < W.L (p*p) :=
  W.positive _ (mul_ne_zero nz nz) fun x _ => by rw [eval_mul]; exact mul_self_nonneg _

def Good (n : ℕ) (p : ℝ[X]) :=
  p.Monic ∧ p.natDegree = n ∧ ∀ f : ℝ[X], f.degree < n → W.L (p*f) = 0

lemma unique {n : ℕ} {p q : ℝ[X]} (hp : W.Good n p) (hq : W.Good n q) : p = q := by
  have dp := (degree_eq_natDegree hp.1.ne_zero).trans (congrArg Nat.cast hp.2.1)
  have dq := (degree_eq_natDegree hq.1.ne_zero).trans (congrArg Nat.cast hq.2.1)
  have lt := degree_sub_lt_left (dp.trans dq.symm) hp.1.ne_zero (hp.1.trans hq.1.symm)
  rw [dp] at lt
  by_contra ne
  have pos := W.square _ (sub_ne_zero.mpr ne)
  rw [sub_mul, map_sub, hp.2.2 _ lt, hq.2.2 _ lt] at pos
  linarith

lemma deg {n : ℕ} {p : ℝ[X]} (hp : W.Good n p) : p.degree = ↑n := by
  rw [degree_eq_natDegree hp.1.ne_zero, hp.2.1]

def proj (P : ℕ → ℝ[X]) (f : ℝ[X]) (i : ℕ) := W.L (f * P i) / W.L (P i * P i)

lemma project (n : ℕ) (P : ℕ → ℝ[X]) (h : ∀ i < n, W.Good i (P i)) (f : ℝ[X]) :
    let r := ∑ i ∈ Finset.range n, W.proj P f i • P i
    r.degree < ↑n ∧ ∀ u : ℝ[X], u.degree < ↑n → W.L ((f-r)*u) = 0 := by
  intro r
  have rd : r.degree < ↑n := by
    apply mem_degreeLT.mp
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    have l := Finset.mem_range.mp hi
    exact mem_degreeLT.mpr (by rw [W.deg (h i l)]; exact_mod_cast l)
  have each (j : ℕ) (hj : j < n) : W.L ((f-r)*P j) = 0 := by
    rw [sub_mul, map_sub, sub_eq_zero]
    unfold r
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single j]
    · rw [smul_mul_assoc, map_smul, smul_eq_mul, proj,
        div_mul_cancel₀ _ (W.square _ (h j hj).1.ne_zero).ne']
    · intro i hi ne
      have l := Finset.mem_range.mp hi
      rw [smul_mul_assoc, map_smul]
      rcases lt_or_gt_of_ne ne with a | a
      · rw [mul_comm (P i), (h j hj).2.2 _ (by rw [W.deg (h i l)]; exact_mod_cast a), smul_zero]
      · rw [(h i l).2.2 _ (by rw [W.deg (h j hj)]; exact_mod_cast a), smul_zero]
    · exact fun nh => (nh (Finset.mem_range.mpr hj)).elim
  refine ⟨rd, ?_⟩
  suffices all : ∀ k ≤ n, ∀ u : ℝ[X], u.degree < ↑k → W.L ((f-r)*u) = 0 from all n le_rfl
  intro k
  induction k with
  | zero =>
    intro _ u hu
    have z : u = 0 := by
      ext j; rw [coeff_zero, (degree_lt_iff_coeff_zero _ _).mp hu j (Nat.zero_le j)]
    rw [z,mul_zero,map_zero]
  | succ k ih =>
    intro l u hu
    have d : (u - u.coeff k • P k).degree < ↑k := by
      rw [degree_lt_iff_coeff_zero]
      intro j hj
      rw [coeff_sub, smul_eq_C_mul, coeff_C_mul]
      rcases hj.eq_or_lt with rfl | lt
      · have top := (h k l).1.coeff_natDegree
        rw [(h k l).2.1] at top
        rw [top,mul_one,sub_self]
      · rw [(degree_lt_iff_coeff_zero _ _).mp hu _ lt,
          coeff_eq_zero_of_natDegree_lt (show (P k).natDegree < j by rw [(h k l).2.1]; exact lt), mul_zero, sub_self]
    have v := ih (by omega) _ d
    rw [mul_sub, mul_smul_comm, map_sub, map_smul, each k l, smul_zero, sub_zero] at v
    exact v

/-- ana.approx.orthogonal.proof. Monic Gram–Schmidt construction. -/
theorem existence (n : ℕ) : ∃! p, W.Good n p := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let P := fun i => if h : i < n then Classical.choose (ih i h).exists else 0
    have h (i) (hi : i < n) : W.Good i (P i) := by
      simp only [P, dite_eq_left hi]
      exact Classical.choose_spec (ih i hi).exists
    let r := ∑ i ∈ Finset.range n, W.proj P (X^n) i • P i
    obtain ⟨rd,orth⟩ := W.project n P h (X^n)
    have lt : r.degree < (X^n : ℝ[X]).degree := by rw [degree_X_pow]; exact rd
    have good : W.Good n (X^n-r) := by
      refine ⟨?_,?_,orth⟩
      · unfold Monic
        rw [leadingCoeff_sub_of_degree_lt lt, leadingCoeff_X_pow]
      · exact natDegree_eq_of_degree_eq_some ((degree_sub_eq_left_of_degree_lt lt).trans
          (degree_X_pow n))
    exact ⟨_,good,fun _ g => W.unique g good⟩

lemma cancel (P : ℕ → ℝ[X]) (h : ∀ i, W.Good i (P i)) (n : ℕ) :
    (P (n+1) - X * P n).degree < ↑(n+1:ℕ) := by
  have m := monic_X.mul (h n).1
  have d : (X * P n).degree = ↑(n+1:ℕ) := by
    rw [mul_comm, degree_mul_X, W.deg (h n)]; simp
  exact (degree_sub_lt_left ((W.deg (h _)).trans d.symm) (h _).1.ne_zero
    ((h _).1.trans m.symm)).trans_eq (W.deg (h _))

/-- ana.approx.orthogonal.proof. Project the monic difference onto the lower degrees. -/
theorem recurrence (P : ℕ → ℝ[X]) (h : ∀ i, W.Good i (P i)) (k : ℕ) :
    ∃ a b : ℝ, 0 < b ∧ P (k+2) = (X-C a)*P (k+1) - C b * P k := by
  let d := P (k+2) - X * P (k+1)
  let r := ∑ i ∈ Finset.range (k+2), W.proj P d i • P i
  obtain ⟨rd,ort⟩ := W.project (k+2) P (fun i _ => h i) d
  have eq : d = r := by
    by_contra ne
    have lt : (d-r).degree < ↑(k+2:ℕ) :=
      degree_sub_le _ _ |>.trans_lt (max_lt (W.cancel P h (k+1)) rd)
    exact (W.square _ (sub_ne_zero.mpr ne)).ne' (ort _ lt)
  have dots (i) (hi : i < k+2) : W.L (d*P i) = -W.L (P (k+1)*(X*P i)) := by
    unfold d
    rw [sub_mul, map_sub, (h _).2.2 _ (by rw [W.deg (h i)]; exact_mod_cast hi),
      zero_sub, mul_assoc, mul_left_comm X]
  have z : (∑ i ∈ Finset.range k, W.proj P d i • P i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have lt := Finset.mem_range.mp hi
    have di : (X*P i).degree < ↑(k+1:ℕ) := by
      rw [mul_comm, degree_mul_X, W.deg (h i)]
      exact_mod_cast Nat.succ_lt_succ lt
    rw [proj, dots i (by omega), (h _).2.2 _ di, neg_zero, zero_div, zero_smul]
  unfold r at eq
  rw [Finset.sum_range_succ, Finset.sum_range_succ, z, zero_add] at eq
  have v := (h (k+1)).2.2 _ (W.cancel P h k)
  rw [mul_sub,map_sub] at v
  have neg : W.proj P d k < 0 := by
    rw [proj,dots k (by omega), ← sub_eq_zero.mp v]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (W.square _ (h _).1.ne_zero))
      (W.square _ (h _).1.ne_zero)
  refine ⟨-W.proj P d (k+1), -W.proj P d k, neg_pos.mpr neg, ?_⟩
  unfold d at eq ⊢
  rw [smul_eq_C_mul, smul_eq_C_mul] at eq
  rw [map_neg, map_neg]
  linear_combination eq

def nodal (s : Finset ℝ) : ℝ[X] := ∏ t ∈ s, (X-C t)

def FixedSign (p : ℝ[X]) :=
  (∀ t ∈ W.I, 0 ≤ p.eval t) ∨ (∀ t ∈ W.I, p.eval t ≤ 0)

-- Removing one linear factor toggles that root in the set of odd multiplicities.
lemma changes (p : ℝ[X]) (nz : p ≠ 0) :
    ∃ s : Finset ℝ, (∀ t ∈ s, t ∈ W.I ∧ p.eval t = 0) ∧ W.FixedSign (p * nodal s) := by
  classical
  by_cases root : ∃ t ∈ W.I, p.eval t = 0
  · obtain ⟨x,hx,ex⟩ := root
    obtain ⟨r,er⟩ := dvd_iff_isRoot.mpr (show IsRoot p x from ex)
    have nr : r ≠ 0 := by intro z; rw [er,z,mul_zero] at nz; contradiction
    have lt : r.natDegree < p.natDegree := by
      rw [er,natDegree_mul (monic_X_sub_C x).ne_zero nr,natDegree_X_sub_C]
      omega
    obtain ⟨s,hs,sign⟩ := changes r nr
    have keep (t) (ht : t ∈ s) : t ∈ W.I ∧ p.eval t = 0 := by
      refine ⟨(hs t ht).1, ?_⟩
      rw [er,eval_mul,(hs t ht).2,mul_zero]
    by_cases mem : x ∈ s
    · refine ⟨s.erase x,fun t ht => keep t (Finset.mem_of_mem_erase ht),?_⟩
      have prod : (X-C x)*nodal (s.erase x) = nodal s :=
        Finset.mul_prod_erase s (fun a => X-C a) mem
      rw [er,mul_right_comm,prod,mul_comm]
      exact sign
    · refine ⟨insert x s,?_,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | m
        · exact ⟨hx,ex⟩
        · exact keep t m
      have prod : nodal (insert x s) = (X-C x)*nodal s := Finset.prod_insert mem
      rw [er,prod,mul_mul_mul_comm]
      rcases sign with h | h
      · left; intro t ht
        rw [eval_mul,eval_mul]
        exact mul_nonneg (mul_self_nonneg _) (h t ht)
      · right; intro t ht
        rw [eval_mul,eval_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (h t ht)
  · refine ⟨∅,by simp,?_⟩
    simp only [nodal,Finset.prod_empty,mul_one]
    unfold FixedSign
    by_contra! h
    obtain ⟨⟨x,hx,neg⟩,⟨y,hy,pos⟩⟩ := h
    exact root (W.interval.isPreconnected.intermediate_value hx hy p.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (p.eval x) (p.eval y) from ⟨neg.le,pos.le⟩))
termination_by p.natDegree

/-- ana.approx.orthogonal.proof. The sign-changing roots exhaust the degree. -/
theorem zeros {n : ℕ} {p : ℝ[X]} (hp : W.Good n p) :
    ∃ s : Finset ℝ, s.card = n ∧ (∀ t, t ∈ s ↔ p.eval t = 0) ∧ ∀ t ∈ s, t ∈ W.I := by
  classical
  obtain ⟨s,hs,fixed⟩ := W.changes p hp.1.ne_zero
  have nz : nodal s ≠ 0 := (monic_prod_X_sub_C id s).ne_zero
  have ne : W.L (p * nodal s) ≠ 0 := by
    rcases fixed with h | h
    · exact (W.positive _ (mul_ne_zero hp.1.ne_zero nz) h).ne'
    · have l := W.positive _ (neg_ne_zero.mpr (mul_ne_zero hp.1.ne_zero nz))
        (fun t ht => by rw [eval_neg]; exact neg_nonneg.mpr (h t ht))
      rw [map_neg] at l
      exact (neg_pos.mp l).ne
  have lower : n ≤ s.card := by
    by_contra! lt
    apply ne
    apply hp.2.2
    rw [degree_eq_natDegree nz, nodal, natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C i)]
    simpa using lt
  have bound (u : Finset ℝ) (hu : ∀ t ∈ u, p.eval t = 0) : u.card ≤ n := by
    have sub : u ⊆ p.roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset,mem_roots hp.1.ne_zero]
      exact hu t ht
    exact (Finset.card_le_card sub).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans_eq hp.2.1))
  refine ⟨s, le_antisymm (bound s fun t ht => (hs t ht).2) lower,?_,fun t ht => (hs t ht).1⟩
  intro t
  refine ⟨fun ht => (hs t ht).2,fun e => ?_⟩
  by_contra miss
  have v := bound (insert t s) (by
    intro x h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact e
    · exact (hs x h).2)
  rw [Finset.card_insert_of_notMem miss] at v
  omega

/-- ana.approx.orthogonal.proof. Existence, uniqueness, positive recurrence
coefficient and all roots in the open interval. -/
theorem certificate :
    (∀ n, ∃! p, W.Good n p) ∧
    (∀ P : ℕ → ℝ[X], (∀ i, W.Good i (P i)) → ∀ n : ℕ, 0 < n →
      ∃ a b : ℝ, 0 < b ∧ P (n+1) = (X-C a)*P n - C b * P (n-1)) ∧
    (∀ n : ℕ, 0 < n → ∀ p : ℝ[X], W.Good n p →
      ∃ s : Finset ℝ, s.card = n ∧ (∀ t, t ∈ s ↔ p.eval t = 0) ∧ ∀ t ∈ s, t ∈ W.I) := by
  refine ⟨W.existence, ?_, fun _ _ _ hp => W.zeros hp⟩
  intro P h n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact W.recurrence P h k

end Weight
end
end Arche.Lessons.Approximation.Orthogonal
