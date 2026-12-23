import Mathlib

open Set Filter Topology
namespace Arche.Lessons.ContinuousFunctions.Intermediate

variable {a b c : ℝ} {f : ℝ → ℝ}

private lemma orient (hf : ContinuousOn f (Icc a b))
    (hc : c ∈ uIcc (f a) (f b))
    (up : ∀ (g : ℝ → ℝ) (d : ℝ), ContinuousOn g (Icc a b) →
      g a ≤ d → d ≤ g b → ∃ x ∈ Icc a b, g x = d) :
    ∃ x ∈ Icc a b, f x = c := by
  rcases mem_uIcc.mp hc with h | h
  · exact up f c hf h.1 h.2
  obtain ⟨x,hx,e⟩ := up (-f) (-c) hf.neg (neg_le_neg h.2) (neg_le_neg h.1)
  exact ⟨x,hx,neg_injective e⟩

/-- ana.cont.intermediate.proof-by-a-supremum -/
theorem supremum (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hc : c ∈ uIcc (f a) (f b)) : ∃ x ∈ Icc a b, f x = c := by
  apply orient hf hc
  intro g d hg ha hb
  let S := {x ∈ Icc a b | g x ≤ d}
  have start : a ∈ S := ⟨left_mem_Icc.mpr hab.le,ha⟩
  have ne : S.Nonempty := ⟨a,start⟩
  have bd : b ∈ upperBounds S := fun _ h => h.1.2
  let s := sSup S
  have hs : s ∈ Icc a b := ⟨le_csSup ⟨b,bd⟩ start,csSup_le ne bd⟩
  have cont := Metric.continuousWithinAt_iff.mp (hg s hs)
  -- Step 1. A strict excess excludes the last δ of the set.
  have upper : g s ≤ d := by
    by_contra! h
    obtain ⟨δ,hδ,H⟩ := cont (g s - d) (by linarith)
    have smaller : s ≤ s - δ := by
      apply csSup_le ne
      intro y hy
      by_contra! lt
      have ys : y ≤ s := le_csSup ⟨b,bd⟩ hy
      have near : dist y s < δ := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
      have K := H hy.1 near
      rw [Real.dist_eq,abs_lt] at K
      linarith [hy.2]
    linarith
  -- Step 2. A strict deficit supplies a point beyond s.
  have lower : d ≤ g s := by
    by_contra! h
    have sb : s < b := hs.2.lt_of_ne (by intro e; rw [e] at h; exact h.not_ge hb)
    obtain ⟨δ,hδ,H⟩ := cont (d - g s) (by linarith)
    obtain ⟨y,sy,yb⟩ := exists_between (lt_min sb (show s < s + δ by linarith))
    rw [lt_min_iff] at yb
    have hy : y ∈ Icc a b := ⟨hs.1.trans sy.le,yb.1.le⟩
    have K := H hy (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at K
    exact sy.not_ge (le_csSup (show BddAbove S from ⟨b,bd⟩) (show y ∈ S from ⟨hy,by linarith⟩))
  exact ⟨s,hs,le_antisymm upper lower⟩

/-- ana.cont.intermediate.proof-by-bisection -/
theorem bisection (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hc : c ∈ uIcc (f a) (f b)) : ∃ x ∈ Icc a b, f x = c := by
  apply orient hf hc
  intro g d hg ha hb
  -- Step 1. Keep the right half on equality.
  let half := fun p : ℝ × ℝ =>
    let m := (p.1+p.2)/2
    if g m ≤ d then (m,p.2) else (p.1,m)
  let p : ℕ → ℝ × ℝ := Nat.rec (a,b) (fun _ q => half q)
  let l := fun n => (p n).1
  let r := fun n => (p n).2
  have step (n : ℕ) : p (n+1) = half (p n) := rfl
  have inv (n : ℕ) : a ≤ l n ∧ l n ≤ r n ∧ r n ≤ b ∧
      g (l n) ≤ d ∧ d ≤ g (r n) ∧ r n - l n = (b-a)/2^n := by
    induction n with
    | zero => exact ⟨le_rfl,hab.le,le_rfl,ha,hb,by simp [l,r,p]⟩
    | succ n ih =>
      unfold l r at *
      rw [step,pow_succ,show (b-a)/(2^n*2) = ((b-a)/2^n)/2 by ring,← ih.2.2.2.2.2]
      simp only [half]
      split <;> simp only <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  let I := fun n => Icc (l n) (r n)
  have nested (n : ℕ) : I (n+1) ⊆ I n := by
    have ord := (inv n).2.1
    apply Icc_subset_Icc
    all_goals
      unfold l r at *
      rw [step]
      simp only [half]
      split <;> simp only <;> linarith
  -- Step 2. Squeeze each endpoint to the common point.
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I
    nested (fun n => nonempty_Icc.mpr (inv n).2.1) isCompact_Icc (fun _ => isClosed_Icc)
  have inside (n) : l n ≤ x ∧ x ≤ r n := mem_iInter.mp hx n
  have in0 : x ∈ Icc a b := inside 0
  have width : Tendsto (fun n : ℕ => r n - l n) atTop (𝓝 0) := by
    simp_rw [fun n => (inv n).2.2.2.2.2]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have limit (u : ℕ → ℝ) (hu : ∀ n, u n ∈ I n) :
      Tendsto (g ∘ u) atTop (𝓝 (g x)) := by
    apply (hg x in0).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n =>
      ⟨(inv n).1.trans (hu n).1,(hu n).2.trans (inv n).2.2.1⟩⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds width
      (fun _ => dist_nonneg) (fun n => ?_)
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hu n).1,(hu n).2,inside n]
  have L := limit l (fun n => left_mem_Icc.mpr (inv n).2.1)
  have R := limit r (fun n => right_mem_Icc.mpr (inv n).2.1)
  exact ⟨x,in0,le_antisymm
    (le_of_tendsto L (Eventually.of_forall fun n => (inv n).2.2.2.1))
    (ge_of_tendsto R (Eventually.of_forall fun n => (inv n).2.2.2.2.1))⟩

/-- ana.cont.intermediate.proof-by-connectedness -/
theorem connectedness (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hc : c ∈ uIcc (f a) (f b)) : ∃ x ∈ Icc a b, f x = c := by
  by_contra! miss
  let G : Icc a b → ℝ := fun x => f x
  have cg : Continuous G := continuousOn_iff_continuous_domRestrict.mp hf
  let U := G ⁻¹' Iio c
  let V := G ⁻¹' Ioi c
  have cover : univ ⊆ U ∪ V := fun x _ => lt_or_gt_of_ne (miss x x.property)
  have dis : Disjoint U V := Set.disjoint_left.mpr fun x h k => lt_asymm (show G x < c from h) k
  let A : Icc a b := ⟨a,left_mem_Icc.mpr hab.le⟩
  let B : Icc a b := ⟨b,right_mem_Icc.mpr hab.le⟩
  have ends : U.Nonempty ∧ V.Nonempty := by
    rcases mem_uIcc.mp hc with h | h
    · exact ⟨⟨A,h.1.lt_of_ne (miss a A.property)⟩,⟨B,h.2.lt_of_ne (miss b B.property).symm⟩⟩
    · exact ⟨⟨B,h.1.lt_of_ne (miss b B.property)⟩,⟨A,h.2.lt_of_ne (miss a A.property).symm⟩⟩
  let _ : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ends
  have allU := isPreconnected_univ.subset_left_of_subset_union
    (isOpen_Iio.preimage cg) (isOpen_Ioi.preimage cg) dis cover ⟨u,mem_univ _,hu⟩
  exact Set.disjoint_left.mp dis (allU (mem_univ v)) hv

/-- ana.cont.fixed-point.proof -/
theorem fixedPoint (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (maps : MapsTo f (Icc a b) (Icc a b)) : ∃ x ∈ Icc a b, f x = x := by
  let g := fun x => f x - x
  have cg : ContinuousOn g (Icc a b) := hf.sub continuousOn_id
  have ha : 0 ≤ g a := sub_nonneg.mpr (maps (left_mem_Icc.mpr hab)).1
  have hb : g b ≤ 0 := sub_nonpos.mpr (maps (right_mem_Icc.mpr hab)).2
  have zero : ∃ x ∈ Icc a b, g x = 0 := by
    rcases hab.lt_or_eq with h|rfl
    · exact supremum h cg (mem_uIcc.mpr (.inr ⟨hb,ha⟩))
    · exact ⟨a,left_mem_Icc.mpr hab,le_antisymm hb ha⟩
  obtain ⟨x,hx,e⟩ := zero
  exact ⟨x,hx,sub_eq_zero.mp e⟩

/-- ana.cont.odd-degree.proof, with the leading coefficient separated. -/
theorem oddDegree (n : ℕ) (hn : Odd n) (A : ℕ → ℝ) (lead : A n ≠ 0) :
    ∃ x : ℝ, A n * x^n + ∑ i ∈ Finset.range n, A i * x^i = 0 := by
  let B := fun i => A i / A n
  let R := fun x : ℝ => ∑ i ∈ Finset.range n, B i * x^i
  let P := fun x : ℝ => x^n + R x
  have norm (x : ℝ) : P x * A n = A n * x^n + ∑ i ∈ Finset.range n, A i * x^i := by
    unfold P R B
    rw [add_mul,mul_comm (x^n),Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  let S := ∑ i ∈ Finset.range n, |B i|
  let M := 1 + S
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 < M := by unfold M; linarith
  -- Step 1. Strict domination of the lower terms gives the leading sign.
  have sign (x : ℝ) (hx : M ≤ |x|) :
      (x^n < 0 → P x < 0) ∧ (0 < x^n → 0 < P x) := by
    have one : 1 ≤ |x| := by unfold M at hx; linarith
    have pos : 0 < |x| := by linarith
    have bound : |R x| < |x^n| := by
      rw [abs_pow]
      calc
        |R x| ≤ ∑ i ∈ Finset.range n, |B i * x^i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ S * |x|^(n-1) := by
          unfold S
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul,abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one
            (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))) (abs_nonneg _)
        _ < |x| * |x|^(n-1) := mul_lt_mul_of_pos_right
          (by unfold M at hx; linarith) (by positivity)
        _ = |x|^n := by rw [← pow_succ',Nat.sub_add_cancel hn.pos]
    unfold P
    constructor
    · intro h
      rw [abs_of_neg h,abs_lt] at bound
      linarith
    · intro h
      rw [abs_of_pos h,abs_lt] at bound
      linarith
  -- Step 2. Oddness supplies opposite signs, then undo normalization.
  have neg := (sign (-M) (by simp [abs_of_pos hM])).1
    (by rw [hn.neg_pow]; exact neg_neg_of_pos (pow_pos hM n))
  have pos := (sign M (by simp [abs_of_pos hM])).2 (pow_pos hM n)
  have cp : Continuous P := by unfold P R; fun_prop
  obtain ⟨x,_,e⟩ := supremum (show -M < M by linarith) cp.continuousOn
    (mem_uIcc.mpr (.inl ⟨neg.le,pos.le⟩))
  exact ⟨x,by rw [← norm,e,zero_mul]⟩

end Arche.Lessons.ContinuousFunctions.Intermediate
