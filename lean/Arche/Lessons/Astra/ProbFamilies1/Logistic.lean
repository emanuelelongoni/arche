import Mathlib


namespace Arche.Lessons.Astra.ProbFamilies1.Logistic

open Real
noncomputable section

def score {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, -Real.log (1 + Real.exp (-v i))

end

open Real Finset Metric
noncomputable section
variable {ι : Type*} [Fintype ι]

def penalty (v : ι → ℝ) : ℝ := ∑ i, min (v i) 0

lemma upper (v : ι → ℝ) : score v ≤ penalty v := by
  refine sum_le_sum fun i _ => le_min ?_ ?_
  · have := Real.log_le_log (exp_pos (-v i)) (show exp (-v i) ≤ 1 + exp (-v i) by linarith)
    rw [log_exp] at this
    linarith
  · exact neg_nonpos.mpr (log_nonneg (by linarith [exp_pos (-v i)]))

lemma scale (v : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) : penalty (a • v) = a * penalty v := by
  simp [penalty, mul_sum, mul_min_of_nonneg _ _ ha]

def attained (S : Submodule ℝ (ι → ℝ)) :=
  ∃ v ∈ S, ∀ w ∈ S, score w ≤ score v

theorem criterion (S : Submodule ℝ (ι → ℝ)) :
    attained S ↔ ∀ v ∈ S, (∀ i, 0 ≤ v i) → v = 0 := by
  constructor
  · rintro ⟨x,hx,best⟩ v hv h
    by_contra hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have pos := lt_of_le_of_ne (h i) (Ne.symm hi)
    apply (best (x+v) (S.add_mem hx hv)).not_gt
    unfold score
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · apply neg_le_neg
      apply log_le_log (by positivity)
      exact add_le_add le_rfl (exp_le_exp.mpr (by simp; linarith [h j]))
    · apply neg_lt_neg
      apply log_lt_log (by positivity)
      simp [pos]
  · intro hn
    have cont : Continuous (score (ι := ι)) := by
      unfold score
      exact continuous_finsetSum _ fun i _ =>
        (Continuous.log (by fun_prop) (fun v => by positivity)).neg
    let B := sphere (0 : ι → ℝ) 1 ∩ (S : Set (ι → ℝ))
    by_cases ne : B.Nonempty
    · have cp : IsCompact B := (isCompact_sphere _ _).inter_right S.isClosed_of_finiteDimensional
      have pc : Continuous (penalty (ι := ι)) := by unfold penalty; fun_prop
      obtain ⟨y,⟨hy,ys⟩,maxy⟩ := cp.exists_isMaxOn ne pc.continuousOn
      have neg : penalty y < 0 := by
        by_contra! h
        have ey : y = 0 := by
          refine hn y ys fun i => ?_
          have h0 := sum_eq_zero_iff_of_nonpos (s := univ) (f := fun j => min (y j) 0)
            (fun j _ => min_le_right _ _)
          have he : penalty y = 0 := le_antisymm (sum_nonpos fun j _ => min_le_right _ _) h
          exact (le_min_iff.mp (h0.mp he i (mem_univ i)).ge).1
        simp [ey] at hy
      let r := score (0 : ι → ℝ) / penalty y
      have r0 : 0 ≤ r := div_nonneg_of_nonpos
        ((upper _).trans (sum_nonpos fun i _ => min_le_right _ _)) neg.le
      have cb := (isCompact_closedBall (0 : ι → ℝ) r).inter_right S.isClosed_of_finiteDimensional
      have z : (0 : ι → ℝ) ∈ closedBall (0 : ι → ℝ) r ∩ (S : Set (ι → ℝ)) :=
        ⟨mem_closedBall_self r0, S.zero_mem⟩
      obtain ⟨x,hx,best⟩ := cb.exists_isMaxOn ⟨0,z⟩ cont.continuousOn
      refine ⟨x,hx.2, fun v hv => ?_⟩
      by_cases small : ‖v‖ ≤ r
      · exact best ⟨by simpa using small, hv⟩
      have nv := lt_of_le_of_lt r0 (lt_of_not_ge small)
      have normed : ‖v‖⁻¹ • v ∈ B := by
        refine ⟨?_, S.smul_mem _ hv⟩
        simp [norm_smul, nv.ne']
      have h := maxy normed
      change penalty (‖v‖⁻¹ • v) ≤ penalty y at h
      rw [scale v (by positivity), inv_mul_le_iff₀ nv] at h
      exact (upper v).trans (h.trans (((div_le_iff_of_neg neg).mp
        (le_of_not_ge small : r ≤ ‖v‖)).trans (best z)))
    · refine ⟨0,S.zero_mem,fun v hv => ?_⟩
      by_cases h : v = 0
      · exact le_of_eq (congrArg score h)
      exact (ne ⟨‖v‖⁻¹ • v, by simp [norm_smul, h], S.smul_mem _ hv⟩).elim

end

open Matrix
noncomputable section
abbrev V (p : ℕ) := Fin p → ℝ
variable {n p : ℕ} (X : Fin n → V p) (y : Fin n → Bool)

def label (u : Bool) : ℝ := if u then 1 else 0
def σ (t : ℝ) := 1 / (1 + exp (-t))
def L (b : V p) := ∑ i, (label (y i) * (X i ⬝ᵥ b) - log (1 + exp (X i ⬝ᵥ b)))
def Z : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i => if y i then X i else -X i

lemma score_eq (b : V p) : L X y b = score (Z X y *ᵥ b) := by
  apply sum_congr rfl
  intro i _
  cases h : y i
  · simp [mulVec, Z, label, h, dotProduct, ← sum_neg_distrib]
  · have aux (t : ℝ) : log (1 + exp (-t)) = log (1 + exp t) - t := by
      rw [Real.exp_neg, show 1 + (exp t)⁻¹ = (1 + exp t) / exp t by field_simp; ring,
        log_div (by positivity) (by positivity), log_exp]
    simp [mulVec, Z, label, h, aux]

def separated := ∃ h : V p, (∀ i, if y i then 0 ≤ X i ⬝ᵥ h else X i ⬝ᵥ h ≤ 0) ∧
  ∃ i, X i ⬝ᵥ h ≠ 0

def best (b : V p) := ∀ v, L X y v ≤ L X y b

lemma existence : (∃ b, best X y b) ↔ ¬ separated X y := by
  let S := LinearMap.range (Z X y).mulVecLin
  have he : (∃ b, best X y b) ↔ attained S := by
    simp only [best, score_eq]
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨_, ⟨b,rfl⟩, ?_⟩
      rintro _ ⟨v,rfl⟩
      exact hb v
    · rintro ⟨_,⟨b,rfl⟩,hb⟩
      exact ⟨b,fun v => hb _ ⟨v,rfl⟩⟩
  have nn (h : V p) (i : Fin n) : 0 ≤ (Z X y *ᵥ h) i ↔
      if y i then 0 ≤ X i ⬝ᵥ h else X i ⬝ᵥ h ≤ 0 := by
    cases e : y i <;> simp [mulVec, Z, e, dotProduct, sum_neg_distrib]
  have zero (h : V p) (i : Fin n) : (Z X y *ᵥ h) i = 0 ↔ X i ⬝ᵥ h = 0 := by
    cases e : y i <;> simp [mulVec, Z, e, dotProduct, sum_neg_distrib]
  rw [he,criterion]
  constructor
  · rintro H ⟨h,hh,i,hi⟩
    exact hi ((zero h i).mp (congrFun (H _ ⟨h,rfl⟩ (fun j => (nn h j).mpr (hh j))) i))
  · rintro H _ ⟨h,rfl⟩ hh
    funext i
    exact (zero h i).mpr (Classical.byContradiction fun hi => H ⟨h,fun j => (nn h j).mp (hh j),i,hi⟩)

def f (b h : V p) (t : ℝ) := L X y (b + t • h)
def g (b h : V p) (t : ℝ) :=
  ∑ i, (label (y i) - σ (X i ⬝ᵥ (b + t • h))) * (X i ⬝ᵥ h)
def k (b h : V p) (t : ℝ) :=
  -∑ i, σ (X i ⬝ᵥ (b + t • h)) * (1 - σ (X i ⬝ᵥ (b + t • h))) * (X i ⬝ᵥ h)^2

lemma ratio (u : ℝ) : σ u = exp u / (1 + exp u) := by
  unfold σ
  rw [Real.exp_neg]
  field_simp
  ring

lemma df (b h : V p) (t : ℝ) : HasDerivAt (f X y b h) (g X y b h t) t := by
  unfold f L g
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have d := ((hasDerivAt_id' t).mul_const (X i ⬝ᵥ h)).const_add (X i ⬝ᵥ b)
  convert (d.const_mul (label (y i))).sub ((d.exp.const_add 1).log (by positivity)) using 1
  rw [ratio]
  ring

lemma dg (b h : V p) (t : ℝ) : HasDerivAt (g X y b h) (k X b h t) t := by
  unfold g k
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, ratio, ← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have d := ((hasDerivAt_id' t).mul_const (X i ⬝ᵥ h)).const_add (X i ⬝ᵥ b)
  have e := d.exp.div (d.exp.const_add 1) (by positivity)
  convert (e.const_sub (label (y i))).mul_const (X i ⬝ᵥ h) using 1
  field_simp

lemma weight_pos (t : ℝ) : 0 < σ t * (1 - σ t) := by
  rw [ratio]
  exact mul_pos (by positivity) (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith)))

lemma kn (b h : V p) : k X b h ≤ 0 := by
  intro t
  exact neg_nonpos.mpr (sum_nonneg fun i _ => mul_nonneg (weight_pos _).le (sq_nonneg _))


lemma concavity : ConcaveOn ℝ Set.univ (L X y) := by
  refine ⟨convex_univ, ?_⟩
  intro b _ v _ a c ha hc hac
  have C : ConcaveOn ℝ Set.univ (f X y b (v-b)) :=
    concaveOn_of_hasDerivWithinAt2_nonpos convex_univ
      (fun t _ => (df X y b (v-b) t).continuousAt.continuousWithinAt)
      (fun t _ => (df X y b (v-b) t).hasDerivWithinAt)
      (fun t _ => (dg X y b (v-b) t).hasDerivWithinAt)
      (fun t _ => kn X b (v-b) t)
  have e : b + c • (v-b) = a • b + c • v := by
    rw [show a = 1-c by linarith]
    module
  simpa [f,e] using C.2 (Set.mem_univ 0) (Set.mem_univ 1) ha hc hac

def balance (b : V p) :=
  ∑ i, label (y i) • X i = ∑ i, σ (X i ⬝ᵥ b) • X i

lemma stationary (b : V p) : best X y b ↔ balance X y b := by
  have aux : balance X y b ↔ ∀ h, g X y b h 0 = 0 := by
    unfold balance
    rw [← sub_eq_zero, ← dotProduct_eq_zero_iff]
    simp [sub_dotProduct,sum_dotProduct,smul_dotProduct,g,sub_mul,sum_sub_distrib]
  rw [aux]
  constructor
  · intro hb h
    have hm : IsLocalMax (f X y b h) 0 :=
      Filter.Eventually.of_forall fun t => by simpa [f] using hb (b + t • h)
    exact hm.hasDerivAt_eq_zero (df X y b h 0)
  · intro hg v
    let h := v-b
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (f X y b h) (g X y b h)
      zero_lt_one (fun t _ => (df X y b h t).continuousAt.continuousWithinAt)
      (fun t _ => df X y b h t)
    have le := antitone_of_hasDerivAt_nonpos (dg X y b h) (kn X b h) ht.1.le
    rw [hg,eq] at le
    simpa [f,h] using le

lemma maxima {b : V p} (hb : best X y b) (h : V p) :
    best X y (b+h) ↔ ∀ i, X i ⬝ᵥ h = 0 := by
  constructor
  · intro hb' i
    by_contra hn
    have sa : StrictAnti (g X y b h) := by
      apply strictAnti_of_hasDerivAt_neg (dg X y b h)
      intro t
      exact neg_neg_of_pos (sum_pos' (fun j _ => mul_nonneg (weight_pos _).le (sq_nonneg _))
        ⟨i,mem_univ _,mul_pos (weight_pos _) (sq_pos_of_ne_zero hn)⟩)
    have z (x : V p) (hx : best X y x) : g X y x h 0 = 0 := by
      have hm : IsLocalMax (f X y x h) 0 :=
        Filter.Eventually.of_forall fun t => by simpa [f] using hx (x + t • h)
      exact hm.hasDerivAt_eq_zero (df X y x h 0)
    have e : g X y b h 1 = g X y (b+h) h 0 := by simp [g]
    have := sa zero_lt_one
    rw [e,z _ hb',z _ hb] at this
    exact lt_irrefl _ this
  · intro hz v
    simpa [L,dotProduct_add,hz] using hb v

lemma full : (∀ h : V p, (∀ i, X i ⬝ᵥ h = 0) → h = 0) ↔
    Submodule.span ℝ (Set.range X) = ⊤ := by
  constructor
  · intro H
    by_contra hn
    obtain ⟨l,hl,he⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    let h : V p := fun i => l (Pi.single i 1)
    have eq (v : V p) : v ⬝ᵥ h = l v := by
      simpa [dotProduct,h,Pi.basisFun_apply] using congrArg l ((Pi.basisFun ℝ (Fin p)).sum_repr v)
    have hz := H h fun i => by
      rw [eq]
      exact he (Submodule.subset_span (Set.mem_range_self i))
    apply hl
    apply LinearMap.ext
    intro v
    rw [← eq,hz,dotProduct_zero]
    rfl
  · intro hs h hh
    apply dotProduct_eq_zero_iff.mp
    intro w
    rw [dotProduct_comm]
    have hw : w ∈ Submodule.span ℝ (Set.range X) := by simp [hs]
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hh i
    | zero => exact zero_dotProduct _
    | add x z _ _ a b => rw [add_dotProduct,a,b,add_zero]
    | smul a x _ hx => rw [smul_dotProduct,hx,smul_zero]

theorem certificate :
    ConcaveOn ℝ Set.univ (L X y) ∧
    (∀ b, best X y b ↔ balance X y b) ∧
    ((∃ b, best X y b) ↔ ¬ separated X y) ∧
    ∀ b, best X y b →
      (∀ h, best X y (b+h) ↔ ∀ i, X i ⬝ᵥ h = 0) ∧
      ((∀ v, best X y v → v = b) ↔ Submodule.span ℝ (Set.range X) = ⊤) := by
  refine ⟨concavity X y, stationary X y, existence X y, fun b hb => ⟨maxima X y hb, ?_⟩⟩
  rw [← full]
  constructor
  · intro hu h hh
    exact add_left_cancel ((hu _ ((maxima X y hb h).mpr hh)).trans (add_zero b).symm)
  · intro H v hv
    exact sub_eq_zero.mp (H (v-b) ((maxima X y hb (v-b)).mp (by simpa using hv)))

end

end Arche.Lessons.Astra.ProbFamilies1.Logistic
