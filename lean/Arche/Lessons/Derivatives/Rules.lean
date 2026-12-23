import Mathlib
open Set Filter Topology
namespace Arche.Lessons.Derivatives.Rules

variable {f g : ℝ → ℝ} {a b x u v : ℝ} {I J : Set ℝ}

/-- ana.deriv.chain.proof (a). The extended slope is the derivative plus the error. -/
theorem chain (hg : HasDerivWithinAt g v I x) (hf : HasDerivWithinAt f u J (g x))
    (hm : MapsTo g I J) : HasDerivWithinAt (f ∘ g) (u * v) I x := by
  let q := Function.update (slope f (g x)) (g x) u
  have hc : ContinuousWithinAt q J (g x) :=
    continuousWithinAt_update_same.mpr (hasDerivWithinAt_iff_tendsto_slope.mp hf)
  have ht : Tendsto (q ∘ g) (𝓝[I \ {x}] x) (𝓝 u) := by
    have h := hc.tendsto.comp (hg.continuousWithinAt.tendsto_nhdsWithin hm)
    simpa [q] using h.mono_left (nhdsWithin_mono x (sdiff_subset (s := I) (t := {x})))
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply (ht.mul (hasDerivWithinAt_iff_tendsto_slope.mp hg)).congr'
  filter_upwards with y
  by_cases e : g y = g x
  · simp [slope_def_field, e]
  · simp only [Function.comp_apply, q, Function.update_of_ne e, slope_def_field]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr e)]

/-- ana.deriv.chain.proof (b). Split the product increment. -/
theorem product (hf : HasDerivWithinAt f u I x) (hg : HasDerivWithinAt g v I x) :
    HasDerivWithinAt (fun y => f y * g y) (u * g x + f x * v) I x := by
  have ht : Tendsto g (𝓝[I \ {x}] x) (𝓝 (g x)) :=
    hg.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply (((hasDerivWithinAt_iff_tendsto_slope.mp hf).mul ht).add
    (tendsto_const_nhds.mul (hasDerivWithinAt_iff_tendsto_slope.mp hg))).congr'
  filter_upwards with y
  simp only [slope_def_field, div_eq_mul_inv]
  ring

def tower (I : Set ℝ) (F : ℕ → ℝ → ℝ) (n : ℕ) :=
  ∀ k < n, ∀ x ∈ I, HasDerivWithinAt (F k) (F (k+1) x) I x

open Finset in
def terms (F G : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * (F k x * G (n-k) x)

open Finset in
private lemma pascal (n : ℕ) (A : ℕ → ℝ) :
    (∑ k ∈ range (n+1), (n.choose k : ℝ) * (A (k+1) + A k)) =
    ∑ k ∈ range (n+2), ((n+1).choose k : ℝ) * A k := by
  simp_rw [mul_add]
  rw [sum_add_distrib, sum_range_succ _ n, sum_range_succ' _ n,
    sum_range_succ' _ (n+1), sum_range_succ _ n]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
  rw [add_add_add_comm, ← sum_add_distrib]
  have h : (∑ k ∈ range n, ((n.choose k : ℝ) * A (k+1) +
      (n.choose (k+1) : ℝ) * A (k+1))) =
      ∑ k ∈ range n, ((n+1).choose (k+1) : ℝ) * A (k+1) := by
    simp [Nat.choose_succ_succ, add_mul]
  rw [h, add_assoc]

/-- ana.deriv.leibniz.proof. F and G list the successive derivatives starting at order zero. -/
theorem leibniz (F G : ℕ → ℝ → ℝ) (n : ℕ) (hf : tower I F n) (hg : tower I G n) :
    terms F G 0 = (fun y => F 0 y * G 0 y) ∧ tower I (terms F G) n := by
  refine ⟨by funext y; simp [terms], ?_⟩
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk y hy
    by_cases h : k < n
    · exact ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) k h y hy
    have ek : k = n := by omega
    subst k
    let A := fun i => F i y * G (n+1-i) y
    unfold terms
    rw [← show (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (A (i+1) + A i)) =
      ∑ i ∈ Finset.range (n+1+1), ((n+1).choose i : ℝ) * (F i y * G (n+1-i) y) from pascal n A]
    apply HasDerivWithinAt.fun_sum
    intro i hi
    have il := Finset.mem_range.mp hi
    have eq : n+1-i = n-i+1 := by omega
    dsimp [A]
    rw [Nat.add_sub_add_right, eq]
    exact (product (hf i il y hy) (hg (n-i) (by omega) y hy)).const_mul _

/-- ana.deriv.inverse.proof. Pull sequences back through the interval inverse. -/
theorem inverse (hx : x ∈ Ioo a b) (hc : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (hd : HasDerivAt f u x) (hu : u ≠ 0) :
    HasDerivAt (Function.invFunOn f (Icc a b)) (1/u) (f x) := by
  let j := Function.invFunOn f (Icc a b)
  have hj : LeftInvOn j f (Icc a b) := hi.leftInvOn_invFunOn
  have xx := Ioo_subset_Icc_self hx
  have ab := (hx.1.trans hx.2).le
  have near : f '' Icc a b ∈ 𝓝 (f x) := by
    rcases hc.strictMonoOn_of_injOn_Icc' ab hi with m|m
    · exact mem_of_superset (Icc_mem_nhds (m (left_mem_Icc.mpr ab) xx hx.1)
        (m xx (right_mem_Icc.mpr ab) hx.2)) (intermediate_value_Icc ab hc)
    · exact mem_of_superset (Icc_mem_nhds (m xx (right_mem_Icc.mpr ab) hx.2)
        (m (left_mem_Icc.mpr ab) xx hx.1)) (intermediate_value_Icc' ab hc)
  have cont : Tendsto j (𝓝 (f x)) (𝓝 x) := by
    intro U hU
    change j ⁻¹' U ∈ 𝓝 (f x)
    obtain ⟨V,hV,op,xV⟩ := mem_nhds_iff.mp hU
    have cl := ((isCompact_Icc.diff op).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
    have out : f x ∉ f '' (Icc a b \ V) := by
      rintro ⟨z,hz,e⟩
      exact hz.2 ((hi hz.1 xx e).symm ▸ xV)
    filter_upwards [near, cl.isOpen_compl.mem_nhds out] with y hy hn
    obtain ⟨z,hz,rfl⟩ := hy
    change j (f z) ∈ U
    rw [hj hz]
    exact hV (by by_contra h; exact hn ⟨z,⟨hz,h⟩,rfl⟩)
  rw [one_div, hasDerivAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]
  intro y hy
  obtain ⟨yt,yn⟩ := tendsto_nhdsWithin_iff.mp hy
  have back : ∀ᶠ n in atTop, f (j (y n)) = y n := by
    filter_upwards [yt.eventually near] with n hn
    obtain ⟨z,hz,e⟩ := hn
    rw [← e, hj hz]
  have jt : Tendsto (j ∘ y) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨cont.comp yt, ?_⟩
    filter_upwards [yn,back] with n hn he
    exact fun eq => hn (he.symm.trans (congrArg f eq))
  apply ((hd.tendsto_slope.comp jt).inv₀ hu).congr'
  filter_upwards [back] with n hn
  change (slope f x (j (y n)))⁻¹ = slope j (f x) (y n)
  rw [slope_def_field, slope_def_field, hj xx, hn, inv_div]
end Arche.Lessons.Derivatives.Rules
