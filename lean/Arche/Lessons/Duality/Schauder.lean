import Arche.Lessons.Simplicial.Brouwer

noncomputable section
open Set Topology Filter
namespace Arche.Lessons.Duality.Schauder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- The weight of the point `a` at `x`. -/
def bump (ε : ℝ) (a x : X) : ℝ := max 0 (ε - ‖x - a‖)

/-- The weighted mean of the points of `s` near `x`. -/
def press (ε : ℝ) (s : Finset X) (x : X) : X :=
  (∑ a ∈ s, bump ε a x)⁻¹ • ∑ a ∈ s, bump ε a x • a

omit [NormedSpace ℝ X] in
lemma bump_nonneg (ε : ℝ) (a x : X) : 0 ≤ bump ε a x := le_max_left _ _

omit [NormedSpace ℝ X] in
lemma bump_pos {ε : ℝ} {a x : X} : 0 < bump ε a x ↔ ‖x - a‖ < ε := by
  simp [bump, lt_max_iff]

/-- Step 1. A continuous map moves `K` by less than `ε` into the hull of finitely many points. -/
lemma approximate (hc : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset X, (s : Set X) ⊆ K ∧ ContinuousOn (press ε s) K ∧
      ∀ x ∈ K, press ε s x ∈ convexHull ℝ (s : Set X) ∧ ‖press ε s x - x‖ < ε := by
  obtain ⟨t,ht,fin,cover⟩ := hc.finite_cover_balls he
  let s := fin.toFinset
  have ts : (s : Set X) = t := fin.coe_toFinset
  have pos : ∀ x ∈ K, 0 < ∑ a ∈ s, bump ε a x := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (cover hx)
    exact Finset.sum_pos' (fun _ _ => bump_nonneg _ _ _)
      ⟨a, fin.mem_toFinset.mpr ha, bump_pos.mpr (by simpa [dist_eq_norm] using hxa)⟩
  refine ⟨s, ts ▸ ht, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have cb (a : X) : Continuous (bump ε a) := by unfold bump; fun_prop
    exact ((continuous_finsetSum _ fun a _ => cb a).continuousOn.inv₀ fun x hx => (pos x hx).ne').smul
      (continuous_finsetSum _ fun a _ => (cb a).smul continuous_const).continuousOn
  · unfold press
    rw [Finset.smul_sum]
    simp only [smul_smul]
    apply (convex_convexHull ℝ _).sum_mem
    · exact fun a _ => mul_nonneg (inv_nonneg.mpr (pos x hx).le) (bump_nonneg _ _ _)
    · rw [← Finset.mul_sum, inv_mul_cancel₀ (pos x hx).ne']
    · exact fun a ha => subset_convexHull ℝ _ ha
  · have diff : press ε s x - x = (∑ a ∈ s, bump ε a x)⁻¹ • ∑ a ∈ s, bump ε a x • (a - x) := by
      simp only [press, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [smul_smul, inv_mul_cancel₀ (pos x hx).ne', one_smul]
    rw [diff, norm_smul, norm_inv, Real.norm_of_nonneg (pos x hx).le, inv_mul_lt_iff₀ (pos x hx)]
    apply (norm_sum_le _ _).trans_lt
    rw [Finset.sum_mul]
    -- each vector of positive weight is shorter than `ε`, and there is one
    have le : ∀ a ∈ s, ‖bump ε a x • (a - x)‖ ≤ bump ε a x * ε := by
      intro a _
      rw [norm_smul, Real.norm_of_nonneg (bump_nonneg _ _ _)]
      rcases (bump_nonneg ε a x).eq_or_lt with h|h
      · simp [← h]
      · rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (bump_pos.mp h).le h.le
    obtain ⟨a,ha,hpa⟩ := (Finset.sum_pos_iff_of_nonneg fun a _ => bump_nonneg ε a x).mp (pos x hx)
    refine Finset.sum_lt_sum le ⟨a, ha, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hpa.le, norm_sub_rev]
    exact mul_lt_mul_of_pos_left (bump_pos.mp hpa) hpa

/-- Brouwer's theorem on the hull of finitely many points, in coordinates of their span. -/
lemma hull_fixed (s : Finset X) (ne : (convexHull ℝ (s : Set X)).Nonempty)
    (g : X → X) (hg : ContinuousOn g (convexHull ℝ (s : Set X)))
    (mg : MapsTo g (convexHull ℝ (s : Set X)) (convexHull ℝ (s : Set X))) :
    ∃ y ∈ convexHull ℝ (s : Set X), g y = y := by
  let V := Submodule.span ℝ (s : Set X)
  let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let j : (Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] X := V.subtypeL.comp (e.symm : _ →L[ℝ] V)
  let H := convexHull ℝ (s : Set X)
  have sub : H ⊆ V := convexHull_min Submodule.subset_span V.convex
  have back (x) (hx : x ∈ H) : j (e ⟨x, sub hx⟩) = x := by simp [j]
  let C := j ⁻¹' H
  have cH : IsCompact H := s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  let a : H → C := fun x => ⟨e ⟨x, sub x.2⟩, by change j _ ∈ H; rw [back x x.2]; exact x.2⟩
  have ca : Continuous a := by
    apply Continuous.subtype_mk
    exact e.continuous.comp (continuous_subtypeVal.subtype_mk _)
  have sa : Function.Surjective a := by
    intro c
    refine ⟨⟨j c, c.2⟩, Subtype.ext ?_⟩
    change e ⟨j c, _⟩ = c
    apply e.symm.injective
    apply Subtype.ext
    simp [j]
  have : CompactSpace H := isCompact_iff_compactSpace.mp cH
  have cC : IsCompact C := by
    have := (isCompact_range ca).image continuous_subtypeVal
    rwa [sa.range_eq, image_univ, Subtype.range_coe] at this
  have nC : C.Nonempty := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨_, (a ⟨x,hx⟩).2⟩
  let f : C → C := fun c => a ⟨g (j c), mg c.2⟩
  have cf : Continuous f := by
    apply ca.comp
    apply Continuous.subtype_mk
    exact hg.comp_continuous (j.continuous.comp continuous_subtypeVal) (fun c => c.2)
  obtain ⟨c,hfix⟩ := Simplicial.Brouwer.brouwer nC cC
    ((convex_convexHull ℝ _).linear_preimage j.toLinearMap) f cf
  refine ⟨j c, c.2, ?_⟩
  have h := congrArg (fun c : C => j c) hfix
  change j (e ⟨g (j c), _⟩) = j c at h
  rwa [back _ (mg c.2)] at h

/-- Step 2. Almost fixed points. -/
lemma almost (ne : K.Nonempty) (hc : IsCompact K) (hv : Convex ℝ K) (T : K → K)
    (hT : Continuous T) {ε : ℝ} (he : 0 < ε) : ∃ y : K, ‖(T y : X) - y‖ < ε := by
  obtain ⟨s,sK,cP,hP⟩ := approximate hc he
  have hull : convexHull ℝ (s : Set X) ⊆ K := convexHull_min sK hv
  classical
  let g : X → X := fun x => if h : x ∈ K then press ε s (T ⟨x,h⟩) else x
  have val (x : K) : g x = press ε s (T x) := by simp [g]
  have cg : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict g = fun x : K => press ε s (T x) := funext val
    rw [this]
    exact cP.comp_continuous (continuous_subtypeVal.comp hT) fun x => (T x).2
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,fix⟩ := hull_fixed s ⟨_, (hP x hx).1⟩ g (cg.mono hull)
    (fun y hy => by rw [val ⟨y,hull hy⟩]; exact (hP _ (T _).2).1)
  refine ⟨⟨y,hull hy⟩, ?_⟩
  rw [val ⟨y,hull hy⟩] at fix
  have := (hP _ (T ⟨y,hull hy⟩).2).2
  rwa [fix, norm_sub_rev] at this

/-- ana.duality.schauder.proof. Weighted means of a finite net, Brouwer's theorem, and a limit. -/
theorem schauder (ne : K.Nonempty) (hc : IsCompact K) (hv : Convex ℝ K) (T : K → K)
    (hT : Continuous T) : ∃ x, T x = x := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  choose y hy using fun n : ℕ => almost ne hc hv T hT (ε := 1/((n:ℝ)+1)) (by positivity)
  obtain ⟨x,φ,hφ,lim⟩ := CompactSpace.tendsto_subseq y
  refine ⟨x, Subtype.ext (sub_eq_zero.mp ?_)⟩
  have a : Tendsto (fun n => (T (y (φ n)) : X) - y (φ n)) atTop (𝓝 ((T x : X) - x)) :=
    ((continuous_subtypeVal.comp hT).continuousAt.tendsto.comp lim).sub
      (continuous_subtypeVal.continuousAt.tendsto.comp lim)
  have b : Tendsto (fun n => (T (y (φ n)) : X) - y (φ n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hy (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  exact tendsto_nhds_unique a b

end Arche.Lessons.Duality.Schauder
