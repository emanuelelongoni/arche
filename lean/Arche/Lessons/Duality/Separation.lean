import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic
import Arche.Lessons.MeasureTheory.HahnBanach

/-! Separation of convex sets in a space whose topology is given by seminorms.

A locally convex space is a real vector space `X` with a family `p` of seminorms
that defines the topology (`WithSeminorms p`) and separates the points. -/

namespace Arche.Lessons.Duality.Separation

open Set Filter Topology Pointwise

variable {X ι : Type*} [AddCommGroup X] [Module ℝ X]

/-- Step 1. A linear function that is less than `1` where the seminorm `q` is less than `r`
is bounded by `2 / r` times `q`. Test it on multiples of `x`. -/
theorem bound_of_small (q : Seminorm ℝ X) (f : X →ₗ[ℝ] ℝ) {r : ℝ} (hr : 0 < r)
    (h : ∀ x, q x < r → |f x| < 1) (x : X) : |f x| ≤ 2 / r * q x := by
  have scale (t : ℝ) (ht : |t| * q x < r) : |t| * |f x| < 1 := by
    have := h (t • x) (by rwa [map_smul_eq_mul, Real.norm_eq_abs])
    rwa [map_smul, smul_eq_mul, abs_mul] at this
  rcases (apply_nonneg q x).eq_or_lt with h0 | h0
  · -- all multiples of `x` have values less than `1`, so `f x = 0`
    rw [← h0, mul_zero]
    by_contra hne
    push Not at hne
    have := scale (|f x|)⁻¹ (by rw [← h0]; simpa using hr)
    rw [abs_inv, abs_abs, inv_mul_cancel₀ hne.ne'] at this
    exact lt_irrefl _ this
  · have := scale (r / (2 * q x)) (by
      rw [abs_of_pos (by positivity)]
      field_simp
      linarith)
    rw [abs_of_pos (by positivity)] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at this
    linarith

variable [TopologicalSpace X] {p : SeminormFamily ℝ X ι}

/-- Step 1, part (a): the continuous linear functions are those bounded by finitely many
seminorms. -/
theorem continuous_iff_bound (hp : WithSeminorms p) (f : X →ₗ[ℝ] ℝ) :
    Continuous f ↔ ∃ (s : Finset ι) (C : ℝ), ∀ x, |f x| ≤ C * s.sup p x := by
  have := hp.isTopologicalAddGroup
  constructor
  · intro hf
    have hU : {x | |f x| < 1} ∈ 𝓝 (0 : X) :=
      (isOpen_lt (continuous_abs.comp hf) continuous_const).mem_nhds (by simp)
    obtain ⟨s, r, hr, hs⟩ := (hp.mem_nhds_iff 0 _).1 hU
    exact ⟨s, 2 / r, bound_of_small (s.sup p) f hr fun x hx =>
      hs (by rwa [Seminorm.mem_ball_zero])⟩
  · rintro ⟨s, C, h⟩
    refine continuous_of_continuousAt_zero f ?_
    have hc : Tendsto (fun x => C * s.sup p x) (𝓝 0) (𝓝 0) := by
      simpa using ((hp.continuous_finsetSup_seminorm s).const_mul C).tendsto 0
    rw [ContinuousAt, map_zero]
    exact squeeze_zero_norm (fun x => by simpa using h x) hc

/-- Step 2, part (b): the gauge of the open convex set `C = A - B + z` and the extension of the
function `t z ↦ t` below it. -/
theorem separate_open (hp : WithSeminorms p) {A B : Set X} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAB : Disjoint A B) (neA : A.Nonempty) (neB : B.Nonempty) (oA : IsOpen A) :
    ∃ (f : X →L[ℝ] ℝ) (c : ℝ), (∀ a ∈ A, f a < c) ∧ ∀ b ∈ B, c ≤ f b := by
  have := hp.isTopologicalAddGroup
  have := hp.continuousSMul
  obtain ⟨a₀, ha₀⟩ := neA
  obtain ⟨b₀, hb₀⟩ := neB
  set z := b₀ - a₀ with hz
  -- the set `C`, convex, open, containing `0` and not `z`
  set C : Set X := (A - B) + {z} with hC
  have memC {a b : X} (ha : a ∈ A) (hb : b ∈ B) : a - b + z ∈ C :=
    add_mem_add (sub_mem_sub ha hb) rfl
  have convC : Convex ℝ C := (hA.sub hB).add (convex_singleton z)
  have openC : IsOpen C := oA.sub_right.add_right
  have zeroC : (0 : X) ∈ C := by
    have := memC ha₀ hb₀
    rwa [hz, sub_add_sub_cancel, sub_self] at this
  have hzC : z ∉ C := by
    rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, z', rfl, h⟩
    have : a - b = 0 := by simpa using h
    exact disjoint_left.1 hAB ha (by rwa [sub_eq_zero.1 this])
  have absC : Absorbent ℝ C := absorbent_nhds_zero (openC.mem_nhds zeroC)
  -- its gauge is sublinear, less than `1` on `C` and at least `1` at `z`
  have gz : 1 ≤ gauge C z :=
    one_le_gauge_of_notMem (convC.starConvex zeroC) (absC z) hzC
  have hz0 : z ≠ 0 := fun h => hzC (h ▸ zeroC)
  -- the function `t z ↦ t` on the line through `z`
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ X z hz0
  have he (x : Submodule.span ℝ {z}) : (x : X) = e.symm x • z := by
    conv_lhs => rw [← e.apply_symm_apply x]
    rfl
  have below (x : Submodule.span ℝ {z}) : (e.symm : _ →ₗ[ℝ] ℝ) x ≤ gauge C x := by
    rw [he x]
    change e.symm x ≤ _
    rcases le_total 0 (e.symm x) with h | h
    · rw [gauge_smul_of_nonneg h, smul_eq_mul]
      nlinarith
    · exact h.trans (gauge_nonneg _)
  obtain ⟨f, hf, hle⟩ := MeasureTheory.HahnBanach.extend (gauge C)
    (gauge_add_le convC absC) (fun t ht x => by rw [gauge_smul_of_nonneg ht, smul_eq_mul])
    (Submodule.span ℝ {z}) e.symm below
  have fz : f z = 1 := by
    have h := hf (e 1)
    have h1 : ((e 1 : Submodule.span ℝ {z}) : X) = z := one_smul ℝ z
    rw [h1] at h
    rw [h]
    exact e.symm_apply_apply 1
  have lt_one {x : X} (hx : x ∈ C) : f x < 1 :=
    (hle x).trans_lt (gauge_lt_one_of_mem_of_isOpen openC hx)
  -- `f` is bounded by `1` on `C ∩ -C`, so it is continuous by the first step
  have cont : Continuous f := by
    have hU : C ∩ -C ∈ 𝓝 (0 : X) :=
      (openC.inter openC.neg).mem_nhds ⟨zeroC, by simpa using zeroC⟩
    obtain ⟨s, r, hr, hs⟩ := (hp.mem_nhds_iff 0 _).1 hU
    refine (continuous_iff_bound hp f).2 ⟨s, 2 / r, bound_of_small (s.sup p) f hr fun x hx => ?_⟩
    have hx' := hs (show x ∈ (s.sup p).ball 0 r by rwa [Seminorm.mem_ball_zero])
    have h1 := lt_one hx'.1
    have h2 := lt_one (mem_neg.1 hx'.2)
    rw [map_neg] at h2
    exact abs_lt.2 ⟨by linarith, h1⟩
  have fab {a b : X} (ha : a ∈ A) (hb : b ∈ B) : f a < f b := by
    have := lt_one (memC ha hb)
    rw [map_add, map_sub, fz] at this
    linarith
  -- the number `c = inf_B f`
  have hbdd : BddBelow (f '' B) := ⟨f a₀, by rintro _ ⟨b, hb, rfl⟩; exact (fab ha₀ hb).le⟩
  refine ⟨⟨f, cont⟩, sInf (f '' B), fun a ha => ?_, fun b hb => csInf_le hbdd ⟨b, hb, rfl⟩⟩
  have le {a : X} (ha : a ∈ A) : f a ≤ sInf (f '' B) :=
    le_csInf ⟨_, b₀, hb₀, rfl⟩ (by rintro _ ⟨b, hb, rfl⟩; exact (fab ha hb).le)
  -- equality is impossible, since `a + δ z ∈ A` for a small `δ > 0`
  have path : Tendsto (fun δ : ℝ => a + δ • z) (𝓝[>] 0) (𝓝 a) := by
    have : Continuous fun δ : ℝ => a + δ • z := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδA, hδ⟩ := ((path.eventually_mem (oA.mem_nhds ha)).and self_mem_nhdsWithin).exists
  have h1 := le hδA
  rw [map_add, map_smul, fz, smul_eq_mul, mul_one] at h1
  have hδ' : 0 < δ := hδ
  change f a < _
  linarith

/-- Step 3, part (c): enlarge the compact set by a convex neighbourhood and use (b). -/
theorem separate_compact (hp : WithSeminorms p) {A B : Set X} (hA : Convex ℝ A)
    (hB : Convex ℝ B) (hAB : Disjoint A B) (neA : A.Nonempty) (neB : B.Nonempty)
    (cA : IsCompact A) (cB : IsClosed B) :
    ∃ (f : X →L[ℝ] ℝ) (c c' : ℝ), (∀ a ∈ A, f a ≤ c) ∧ c < c' ∧ ∀ b ∈ B, c' ≤ f b := by
  classical
  have := hp.isTopologicalAddGroup
  -- a neighbourhood `a + 2 V_a` that does not meet `B`
  have near (a : X) (ha : a ∈ A) : ∃ (s : Finset ι) (r : ℝ), 0 < r ∧
      ∀ b ∈ B, 2 * r ≤ s.sup p (b - a) := by
    obtain ⟨s, r, hr, hs⟩ := (hp.mem_nhds_iff a _).1
      (cB.isOpen_compl.mem_nhds (disjoint_left.1 hAB ha))
    refine ⟨s, r / 2, half_pos hr, fun b hb => ?_⟩
    by_contra h
    push Not at h
    exact hs (show b ∈ (s.sup p).ball a r by rw [Seminorm.mem_ball]; linarith) hb
  choose! s r hr hs using near
  have openBall (t : Finset ι) (x : X) (ρ : ℝ) : IsOpen ((t.sup p).ball x ρ) := by
    have : (t.sup p).ball x ρ = {y | t.sup p (y - x) < ρ} := rfl
    rw [this]
    exact isOpen_lt ((hp.continuous_finsetSup_seminorm t).comp (continuous_id.sub
      continuous_const)) continuous_const
  -- finitely many of the sets `a + V_a` cover `A`
  obtain ⟨F, hFA, hF⟩ := cA.elim_nhds_subcover (fun a => ((s a).sup p).ball a (r a))
    fun a ha => (openBall _ _ _).mem_nhds (Seminorm.mem_ball_self _ (hr a ha))
  -- the intersection `V` of their `V_a`
  let V : Set X := ⋂ a ∈ F, ((s a).sup p).ball 0 (r a)
  have openV : IsOpen V := isOpen_biInter_finset fun a _ => openBall _ _ _
  have convV : Convex ℝ V := convex_iInter₂ fun a _ => Seminorm.convex_ball _ _ _
  have zeroV : (0 : X) ∈ V := mem_iInter₂.2 fun a ha => Seminorm.mem_ball_self _ (hr a (hFA a ha))
  have disj : Disjoint (A + V) B := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, v, hv, rfl⟩ hb
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hF hx)
    have h1 : (s a).sup p (x - a) < r a := hxa
    have h2 : (s a).sup p v < r a := by simpa [Seminorm.mem_ball_zero] using mem_iInter₂.1 hv a ha
    have h3 := hs a (hFA a ha) _ hb
    have h4 := map_add_le_add ((s a).sup p) (x - a) v
    rw [show x - a + v = x + v - a by abel] at h4
    change 2 * r a ≤ (s a).sup p (x + v - a) at h3
    linarith
  obtain ⟨f, c', h1, h2⟩ := separate_open hp (hA.add convV) hB disj
    (neA.add ⟨0, zeroV⟩) neB openV.add_left
  -- `f` has a maximum on `A`
  obtain ⟨m, hm, hmax⟩ := cA.exists_isMaxOn neA f.continuous.continuousOn
  exact ⟨f, f m, c', fun a ha => hmax ha,
    by simpa using h1 (m + 0) (add_mem_add hm zeroV), h2⟩

/-- `ana.duality.separation.proof`. Let the topology of the real vector space `X` be given by a
separating family `p` of seminorms. (a) A linear function is continuous exactly if it is bounded
by a multiple of the maximum of finitely many of them. (b) An open convex set and (c) a compact
convex set are separated from a disjoint convex set, which is closed in (c). -/
theorem separation (hp : WithSeminorms p) (_separating : ∀ x : X, x ≠ 0 → ∃ i, p i x ≠ 0) :
    (∀ f : X →ₗ[ℝ] ℝ, Continuous f ↔
      ∃ (s : Finset ι) (C : ℝ), ∀ x, |f x| ≤ C * s.sup p x) ∧
    (∀ A B : Set X, Convex ℝ A → Convex ℝ B → Disjoint A B → A.Nonempty → B.Nonempty →
      IsOpen A → ∃ (f : X →L[ℝ] ℝ) (c : ℝ), (∀ a ∈ A, f a < c) ∧ ∀ b ∈ B, c ≤ f b) ∧
    (∀ A B : Set X, Convex ℝ A → Convex ℝ B → Disjoint A B → A.Nonempty → B.Nonempty →
      IsCompact A → IsClosed B → ∃ (f : X →L[ℝ] ℝ) (c c' : ℝ),
        (∀ a ∈ A, f a ≤ c) ∧ c < c' ∧ ∀ b ∈ B, c' ≤ f b) :=
  ⟨continuous_iff_bound hp, fun _ _ hA hB d nA nB o => separate_open hp hA hB d nA nB o,
    fun _ _ hA hB d nA nB cA cB => separate_compact hp hA hB d nA nB cA cB⟩

end Arche.Lessons.Duality.Separation
