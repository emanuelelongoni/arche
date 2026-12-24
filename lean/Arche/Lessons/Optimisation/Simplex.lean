import Mathlib
namespace Arche.Lessons.Optimisation.Simplex
noncomputable section
open Finset
variable {I : Type} [Fintype I] [LinearOrder I]
-- P is the graph of the objective on the slack equations, without sign restrictions.
structure Dict (I : Type) [Fintype I] [LinearOrder I] (P : (I → ℝ) → ℝ → Prop) where
  B : Finset I
  b : I → ℝ
  z : ℝ
  g : I → ℝ
  a : I → I → ℝ
  pos : ∀ i, 0 ≤ b i
  off : ∀ i ∉ B, b i = 0
  basic : ∀ i ∈ B, g i = 0
  eqs : ∀ x v, P x v ↔ (∀ i ∈ B, x i = b i - ∑ j ∈ Bᶜ, a i j * x j) ∧
    v = z + ∑ j, g j * x j

variable {P : (I → ℝ) → ℝ → Prop} (D E : Dict I P)
def ray (s : I) (y : ℝ) (i : I) :=
  if i ∈ D.B then D.b i - D.a i s * y else if i = s then y else 0

lemma point {s : I} (hs : s ∉ D.B) (y : ℝ) :
    P (ray D s y) (D.z + D.g s * y) := by
  apply (D.eqs _ _).mpr
  constructor
  · intro i hi
    rw [sum_eq_single_of_mem s (mem_compl.mpr hs)]
    · simp [ray, hi, hs]
    · intro j hj h
      simp [ray, mem_compl.mp hj, h]
  · rw [sum_eq_single s]
    · simp [ray, hs]
    · intro j _ h
      by_cases hj : j ∈ D.B
      · simp [D.basic j hj]
      · simp [ray, hj, h]
    · simp

lemma unique {x v} (h : P x v) (hx : ∀ i ∉ D.B, x i = 0) : x = D.b ∧ v = D.z := by
  obtain ⟨hb,hz⟩ := (D.eqs _ _).mp h
  constructor
  · ext i
    by_cases hi : i ∈ D.B
    · rw [hb i hi, sum_eq_zero (fun j hj => by rw [hx j (mem_compl.mp hj), mul_zero]), sub_zero]
    · rw [hx i hi, D.off i hi]
  · rw [hz, sum_eq_zero, add_zero]
    intro i _
    by_cases hi : i ∈ D.B
    · simp [D.basic i hi]
    · simp [hx i hi]

lemma corner : P D.b D.z := by
  apply (D.eqs _ _).mpr
  constructor
  · intro i _
    rw [sum_eq_zero (fun j hj => by rw [D.off j (mem_compl.mp hj), mul_zero]), sub_zero]
  · rw [sum_eq_zero, add_zero]
    intro i _
    by_cases hi : i ∈ D.B
    · simp [D.basic i hi]
    · simp [D.off i hi]

structure Pivot (s t : I) : Prop where
  enter : 0 < D.g s
  least : ∀ j, j < s → D.g j ≤ 0
  leave : t ∈ D.B
  pivot : 0 < D.a t s
  ratio : ∀ i ∈ D.B, 0 < D.a i s → D.b t / D.a t s ≤ D.b i / D.a i s
  tie : ∀ i ∈ D.B, 0 < D.a i s → D.b t / D.a t s = D.b i / D.a i s → t ≤ i
  swap : ∀ i, i ∈ E.B ↔ i = s ∨ i ∈ D.B ∧ i ≠ t

variable {D E} {s t : I}
lemma outside (h : Pivot D E s t) : s ∉ D.B :=
  fun hs => h.enter.ne' (D.basic s hs)

lemma advance (h : Pivot D E s t) :
    D.z ≤ E.z ∧ (D.z = E.z → D.b = E.b) := by
  let u := D.b t / D.a t s
  have hu : 0 ≤ u := div_nonneg (D.pos t) h.pivot.le
  have feasible : ∀ i, 0 ≤ ray D s u i := by
    intro i
    unfold ray
    split_ifs with hi
    · apply sub_nonneg.mpr
      rw [mul_comm]
      by_cases ha : 0 < D.a i s
      · exact (le_div_iff₀ ha).mp (h.ratio i hi ha)
      · exact (mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_gt ha)).trans (D.pos i)
    · exact hu
    · exact le_rfl
  obtain ⟨hb,hz⟩ := unique E (point D (outside h) u) (by
    intro i hi
    rw [h.swap, not_or] at hi
    by_cases bi : i ∈ D.B
    · have e : i = t := by by_contra hn; exact hi.2 ⟨bi,hn⟩
      subst i
      simp [ray,h.leave,u,mul_div_cancel₀ _ h.pivot.ne']
    · simp [ray,bi,hi.1])
  constructor
  · rw [← hz]; exact le_add_of_nonneg_right (mul_nonneg h.enter.le hu)
  · intro eq
    have zero : u = 0 := (mul_eq_zero.mp (show D.g s * u = 0 by linarith)).resolve_left h.enter.ne'
    rw [← hb, zero]
    ext i
    by_cases hi : i ∈ D.B
    · simp [ray,hi]
    · simp [ray,hi,D.off i hi]

/-- ana.optimisation.simplex.proof, both stopping tests. -/
theorem stops (A : Dict I P) :
    ((∀ i, A.g i ≤ 0) → ∀ x v, P x v → (∀ i, 0 ≤ x i) → v ≤ A.z) ∧
    (∀ j, 0 < A.g j → (∀ i ∈ A.B, A.a i j ≤ 0) →
      ∀ M : ℝ, ∃ x v, P x v ∧ (∀ i, 0 ≤ x i) ∧ M < v) := by
  constructor
  · intro hg x v hx hp
    rw [((A.eqs _ _).mp hx).2]
    exact add_le_of_nonpos_right (sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (hg i) (hp i))
  · intro j hj ha M
    obtain ⟨u,hu⟩ := exists_gt (max 0 ((M-A.z)/A.g j))
    obtain ⟨hp,hq⟩ := max_lt_iff.mp hu
    refine ⟨_,_,point A (show j ∉ A.B from fun h => hj.ne' (A.basic j h)) u,?_,?_⟩
    · intro i
      unfold ray
      split_ifs with hi
      · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (ha i hi) hp.le).trans (A.pos i))
      · exact hp.le
      · exact le_rfl
    · linarith [(div_lt_iff₀ hj).mp hq]

lemma changeOn (p : ℕ → Prop) {a b : ℕ} (_ab : a < b) (eq : p a ↔ p b)
    (yes : ∃ k ∈ Icc a b, p k) (no : ∃ k ∈ Icc a b, ¬p k) :
    ∃ k ∈ Ico a b, p k ∧ ¬p (k+1) := by
  by_contra! h
  have up : ∀ i j, a ≤ i → i ≤ j → j ≤ b → p i → p j := by
    intro i j ai ij
    induction j, ij using Nat.le_induction with
    | base => exact fun _ u => u
    | succ j ij ih =>
      intro jb u
      exact h j (mem_Ico.mpr ⟨by omega,by omega⟩) (ih (by omega) u)
  obtain ⟨i,hi,pi⟩ := yes
  obtain ⟨j,hj,pj⟩ := no
  rw [mem_Icc] at hi hj
  exact pj (up a j le_rfl hj.1 hj.2 (eq.mpr (up i b hi.1 hi.2 le_rfl pi)))

set_option maxHeartbeats 600000 in
/-- ana.optimisation.simplex.proof, no infinite sequence of Bland pivots. -/
theorem termination (F : ℕ → Dict I P) (inVar outVar : ℕ → I)
    (H : ∀ k, Pivot (F k) (F (k+1)) (inVar k) (outVar k)) : False := by
  classical
  obtain ⟨a,b,ab,eq⟩ : ∃ a b, a < b ∧ (F a).B = (F b).B := by
    obtain ⟨a,b,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => (F k).B)
    rcases ne.lt_or_gt with l|l
    · exact ⟨a,b,l,h⟩
    · exact ⟨b,a,l,h.symm⟩
  have hz := (unique (F b) (corner (F a)) (by rw [← eq]; exact (F a).off)).2
  have mono : Monotone (fun k => (F k).z) := monotone_nat_of_le_succ fun k => (advance (H k)).1
  have same : ∀ k ∈ Icc a b, (F k).b = (F a).b := by
    intro k hk
    obtain ⟨ak,kb⟩ := mem_Icc.mp hk
    clear hk
    induction k, ak using Nat.le_induction with
    | base => rfl
    | succ k ak ih =>
      have e : (F k).z = (F (k+1)).z := le_antisymm (mono (Nat.le_succ k))
        ((mono kb).trans (hz.ge.trans (mono ak)))
      exact ((advance (H k)).2 e).symm.trans (ih (by omega))
  let R := univ.filter fun i : I => (∃ k ∈ Icc a b, i ∈ (F k).B) ∧
    (∃ k ∈ Icc a b, i ∉ (F k).B)
  have restless : ∀ k ∈ Ico a b, inVar k ∈ R := by
    intro k hk
    obtain ⟨ak,kb⟩ := mem_Ico.mp hk
    exact mem_filter.mpr ⟨mem_univ _,⟨k+1,mem_Icc.mpr ⟨by omega,kb⟩,
      ((H k).swap _).mpr (.inl rfl)⟩,k,mem_Icc.mpr ⟨ak,kb.le⟩,outside (H k)⟩
  have non : R.Nonempty := ⟨_,restless a (mem_Ico.mpr ⟨le_rfl,ab⟩)⟩
  let t := R.max' non
  obtain ⟨yes,no⟩ := (mem_filter.mp (show t ∈ R from R.max'_mem non)).2
  obtain ⟨k,hk,tk,tn⟩ := changeOn (fun i => t ∈ (F i).B) ab (by rw [eq]) yes no
  obtain ⟨l,hl,tl,tm⟩ := changeOn (fun i => t ∉ (F i).B) ab (by rw [eq]) no
    (by simpa using yes)
  have out : outVar k = t := by
    by_contra ne
    exact tn (((H k).swap _).mpr (.inr ⟨tk,Ne.symm ne⟩))
  have ent : inVar l = t := by
    have u := ((H l).swap t).mp (not_not.mp tm)
    exact (u.resolve_right (fun v => tl v.1)).symm
  let A := F k
  let C := F l
  let j := inVar k
  have d : Pivot A (F (k+1)) j t := out ▸ H k
  have e : Pivot C (F (l+1)) t (outVar l) := ent ▸ H l
  have jt : j < t := lt_of_le_of_ne (R.le_max' _ (restless k hk))
    (fun h => outside d (h.symm ▸ tk))
  have coeff (y : ℝ) := ((C.eqs _ _).mp (point A (outside d) y)).2
  have line : A.g j = C.g j - ∑ i ∈ A.B, C.g i * A.a i j := by
    have diff : A.g j = ∑ i, (C.g i * ray A j 1 i - C.g i * ray A j 0 i) := by
      rw [sum_sub_distrib]; linarith [coeff 1,coeff 0]
    have one : C.g j = ∑ i : I, if i = j then C.g i else 0 := by simp
    have two : (∑ i ∈ A.B, C.g i * A.a i j) =
        ∑ i : I, if i ∈ A.B then C.g i * A.a i j else 0 := by rw [← sum_filter]; simp
    rw [diff,one,two,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ A.B
    · have ne : i ≠ j := fun u => outside d (u ▸ hi)
      simp [ray,hi,ne]; ring
    · by_cases ij : i = j <;> simp [ray,hi,ij,outside d]
  obtain ⟨r,hr,neg⟩ : ∃ r ∈ A.B, C.g r * A.a r j < 0 := by
    by_contra! h
    linarith [sum_nonneg h,d.enter,e.least j jt]
  have rc : r ∉ C.B := fun h => by rw [C.basic r h,zero_mul] at neg; exact lt_irrefl _ neg
  have kk := Ico_subset_Icc_self hk
  have ll := Ico_subset_Icc_self hl
  have rr : r ∈ R := mem_filter.mpr ⟨mem_univ _,⟨k,kk,hr⟩,l,ll,rc⟩
  have rt : r < t := lt_of_le_of_ne (R.le_max' _ rr) (by
    intro h; rw [h] at neg; exact (mul_pos e.enter d.pivot).not_ge neg.le)
  have pos : 0 < A.a r j := by
    by_contra! h
    exact neg.not_ge (mul_nonneg_of_nonpos_of_nonpos (e.least r rt) h)
  have zero : A.b r = 0 := by
    unfold A
    rw [same k kk, ← same l ll]
    exact C.off r rc
  apply rt.not_ge
  apply d.tie r hr pos
  exact le_antisymm (d.ratio r hr pos) (by
    rw [zero,zero_div]; exact div_nonneg (A.pos _) d.pivot.le)
