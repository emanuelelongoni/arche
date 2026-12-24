import Mathlib

open Set Filter Topology
namespace Arche.Lessons.ContinuousFunctions.Extreme

variable {a b : ℝ} {f : ℝ → ℝ}

def Extrema (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∃ x ∈ s, ∀ y ∈ s, f y ≤ f x) ∧ (∃ x ∈ s, ∀ y ∈ s, f x ≤ f y) ∧
  BddAbove (f '' s) ∧ BddBelow (f '' s)

private lemma both (hf : ContinuousOn f (Icc a b))
    (top : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      ∃ x ∈ Icc a b, ∀ y ∈ Icc a b, g y ≤ g x) :
    Extrema f (Icc a b) := by
  obtain ⟨x,hx,H⟩ := top f hf
  obtain ⟨z,hz,K⟩ := top (-f) hf.neg
  have L : ∀ y ∈ Icc a b, f z ≤ f y := fun y hy => neg_le_neg_iff.mp (K y hy)
  refine ⟨⟨x,hx,H⟩, ⟨z,hz,L⟩, ⟨f x, ?_⟩, ⟨f z, ?_⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact H y hy
  · rintro _ ⟨y,hy,rfl⟩
    exact L y hy

/-- ana.cont.extreme.proof-by-sequences -/
theorem sequences (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Extrema f (Icc a b) := by
  apply both hf
  intro g hg
  -- Step 1. Index the approximations starting at n + 1.
  have approx : ∃ u : ℕ → ℝ, (∀ n, u n ∈ Icc a b) ∧
      ∀ y ∈ Icc a b, ∀ᶠ n : ℕ in atTop, g y - 1 / ((n : ℝ)+1) < g (u n) := by
    let S := g '' Icc a b
    have ne : S.Nonempty := ⟨g a,a,left_mem_Icc.mpr hab,rfl⟩
    by_cases h : BddAbove S
    · have pick (n : ℕ) : ∃ x ∈ Icc a b, sSup S - 1 / ((n : ℝ)+1) < g x := by
        obtain ⟨_,⟨x,hx,rfl⟩,lt⟩ := exists_lt_of_lt_csSup ne
          (sub_lt_self (sSup S) (show 0 < 1 / ((n : ℝ)+1) by positivity))
        exact ⟨x,hx,lt⟩
      choose u hu H using pick
      exact ⟨u,hu,fun y hy => Eventually.of_forall fun n =>
        lt_of_le_of_lt (sub_le_sub (le_csSup h ⟨y,hy,rfl⟩) le_rfl) (H n)⟩
    · have pick (n : ℕ) : ∃ x ∈ Icc a b, (n : ℝ)+1 < g x := by
        obtain ⟨_,⟨x,hx,rfl⟩,lt⟩ := not_bddAbove_iff.mp h ((n : ℝ)+1)
        exact ⟨x,hx,lt⟩
      choose u hu H using pick
      refine ⟨u,hu,fun y _ => ?_⟩
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (g y))]
        with n hn
      have hp : 0 < 1 / ((n : ℝ)+1) := by positivity
      change g y < (n : ℝ) at hn
      linarith [H n]
  -- Step 2. Compare limits on a single convergent subsequence.
  obtain ⟨u,hu,H⟩ := approx
  obtain ⟨x,hx,k,hk,lim⟩ := isCompact_Icc.tendsto_subseq hu
  refine ⟨x,hx,fun y hy => ?_⟩
  have right := (hg x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨lim,
      (Eventually.of_forall fun n => hu (k n))⟩)
  have left := (tendsto_const_nhds (x := g y)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hk.tendsto_atTop)
  rw [sub_zero] at left
  exact le_of_tendsto_of_tendsto left right
    ((hk.tendsto_atTop.eventually (H y hy)).mono fun _ h => h.le)

/-- ana.cont.extreme.proof-by-coverings -/
theorem coverings (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Extrema f (Icc a b) := by
  apply both hf
  intro g hg
  by_contra! h
  -- Step 1. Work in the relative topology.
  let G : Icc a b → ℝ := fun x => g x
  have cg : Continuous G := continuousOn_iff_continuous_domRestrict.mp hg
  let U := fun y => G ⁻¹' Iio (G y)
  have op (y) : IsOpen (U y) := isOpen_Iio.preimage cg
  have cover : univ ⊆ ⋃ y, U y := by
    intro x _
    obtain ⟨y,hy,H⟩ := h x x.property
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,H⟩
  -- Step 2. The largest of the finitely many values would be exceeded.
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U op cover
  have hit (x : Icc a b) : ∃ y ∈ t, G x < G y :=
    by
      obtain ⟨y,hy,H⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact ⟨y,hy,H⟩
  obtain ⟨i,hi,_⟩ := hit ⟨a,left_mem_Icc.mpr hab⟩
  obtain ⟨j,_,hj⟩ := t.exists_max_image G ⟨i,hi⟩
  obtain ⟨k,hk,lt⟩ := hit j
  exact lt.not_ge (hj k hk)

end Arche.Lessons.ContinuousFunctions.Extreme
