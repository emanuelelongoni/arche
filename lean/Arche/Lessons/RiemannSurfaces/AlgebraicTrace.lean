import Arche.Lessons.RiemannSurfaces.Sphere
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! Expressions that are symmetric in the points of a fibre are meromorphic functions of the
base point; on the sphere they are rational. Used in `geo.riemann-surfaces.algebraic.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.AlgebraicTrace
noncomputable section
open Set Filter Metric Polynomial
open Arche.Lessons.RiemannSurfaces Shared Functions Degree EgSphereTorus
open scoped Topology Manifold ContDiff
set_option linter.unusedSectionVars false

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Near `p` the function `h` grows at most like a power of the coordinate. -/
lemma tame_of_mero {h : X → ℂ} {p : X} (hh : MeroAt h p) {u : OpenPartialHomeomorph X ℂ}
    (hu : u ∈ Charts X) (hp : p ∈ u.source) (u0 : u p = 0) :
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 p, ‖u x‖ ^ N * ‖h x‖ ≤ C := by
  obtain ⟨N, a⟩ := (meroAt_iff hu hp).mp hh
  rw [u0] at a
  have b := a.continuousAt.norm.eventually_le_const (lt_add_one _)
  refine ⟨N, _, of_near_chart (e := u) hp (P := fun x => ‖u x‖ ^ N * ‖h x‖ ≤
    ‖((0 : ℂ) - 0) ^ N • h (u.symm 0)‖ + 1) ?_⟩
  rw [u0]
  filter_upwards [b, u.open_target.mem_nhds (u0 ▸ u.map_source hp)] with z hz ht
  simpa [u.right_inv ht, norm_smul] using hz

/-- A function that is holomorphic near `p` except at `p` and grows at most like a power of the
coordinate is meromorphic: a high power of the coordinate removes the singularity. -/
lemma mero_of_tame {h : X → ℂ} {p : X} {u : OpenPartialHomeomorph X ℂ}
    (hu : u ∈ Charts X) (hp : p ∈ u.source) (u0 : u p = 0) (hol : ∀ᶠ x in 𝓝[≠] p, HoloAt h x)
    {N : ℕ} {C : ℝ} (ht : ∀ᶠ x in 𝓝[≠] p, ‖u x‖ ^ N * ‖h x‖ ≤ C) : MeroAt h p := by
  rw [meroAt_iff hu hp, u0]
  have tg := u.open_target.mem_nhds (u0 ▸ u.map_source hp : (0 : ℂ) ∈ u.target)
  have h1 := near_chart_ne hp hol
  have h2 := near_chart_ne hp ht
  rw [u0] at h1 h2
  refine ⟨N + 1, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
  · filter_upwards [h1, mem_nhdsWithin_of_mem_nhds tg] with z hz ht
    have := HoloAt.analytic hz hu (IsManifold.chart_mem_maximalAtlas _) (u.map_target ht)
      (mem_chart_source ℂ _)
    rw [u.right_inv ht] at this
    exact ((differentiableAt_id.sub_const _).pow _).smul this.differentiableAt
  · rw [continuousAt_iff_punctured_nhds]
    simp only [sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_smul]
    refine squeeze_zero_norm' (a := fun z : ℂ => ‖z‖ * C) ?_ ?_
    · filter_upwards [h2, mem_nhdsWithin_of_mem_nhds tg] with z hz ht
      rw [u.right_inv ht] at hz
      rw [norm_smul, norm_pow, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    · have : Tendsto (fun z : ℂ => ‖z‖ * C) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ * C)) := by
        exact (continuous_norm.mul continuous_const).tendsto _
      rw [norm_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds

variable [T2Space X] [ConnectedSpace X] [CompactSpace X] [T2Space Y] [ConnectedSpace Y]
  {f : X → Y} (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q)

include hf in
/-- Points over values close to `s` are close to the fibre over `s`. -/
lemma near_fibre {s : Y} {V : Set X} (hV : ∀ p, f p = s → V ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 s, ∀ x, f x = y → x ∈ V := by
  have cl : IsClosed (f '' (interior V)ᶜ) :=
    (isOpen_interior.isClosed_compl.isCompact.image hf.continuous).isClosed
  have : s ∉ f '' (interior V)ᶜ := by
    rintro ⟨x, hx, e⟩
    exact hx (mem_interior_iff_mem_nhds.mpr (hV x e))
  filter_upwards [cl.isOpen_compl.mem_nhds this] with y hy x hx
  by_contra h
  exact hy ⟨x, fun h' => h (interior_subset h'), hx⟩

include hf hn in
/-- A meromorphic function on `X` grows at most like a power of the coordinate below,
uniformly on the fibres. -/
lemma fibre_tame {h : X → ℂ} (hh : Mero h) {s : Y} {c : OpenPartialHomeomorph Y ℂ}
    (hc : c ∈ Charts Y) (hs : s ∈ c.source) (c0 : c s = 0) :
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ y in 𝓝 s, ‖c y‖ ≤ 1 ∧ ∀ x, f x = y → ‖c y‖ ^ N * ‖h x‖ ≤ C := by
  have fin := fibre hf hn s
  have loc (p : X) (hp : f p = s) : ∃ (N : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 p,
      ‖c (f x)‖ ^ N * ‖h x‖ ≤ C := by
    obtain ⟨u, r, hr, ⟨hu, -, pu, -, u0, -, k⟩, -, tu⟩ :=
      powerAt (p := p) hf hn hc (hp ▸ hs) (hp ▸ c0) univ_mem
    obtain ⟨N, C, hN⟩ := tame_of_mero (hh p) hu pu u0
    have small : ∀ᶠ x in 𝓝 p, ‖u x‖ ≤ 1 := by
      have := (u.continuousAt pu).norm
      rw [ContinuousAt, u0, norm_zero] at this
      exact this.eventually_le_const zero_lt_one
    refine ⟨N, C, ?_⟩
    filter_upwards [hN, small, u.open_source.mem_nhds pu] with x h1 h2 h3
    rw [(k x h3).2, norm_pow, ← pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h1
    exact pow_le_pow_of_le_one (norm_nonneg _) h2
      (Nat.le_mul_of_pos_left N (ram_pos hf hn p))
  choose! N C hNC using loc
  let M := ∑ p ∈ fin.toFinset, N p
  let K := ∑ p ∈ fin.toFinset, |C p|
  have small : ∀ᶠ y in 𝓝 s, ‖c y‖ ≤ 1 := by
    have := (c.continuousAt hs).norm
    rw [ContinuousAt, c0, norm_zero] at this
    exact this.eventually_le_const zero_lt_one
  refine ⟨M, K, small.and ?_⟩
  have := near_fibre hf (s := s) (V := {x | ‖c (f x)‖ ≤ 1 → ‖c (f x)‖ ^ M * ‖h x‖ ≤ K}) (by
    intro p hp
    have mem : p ∈ fin.toFinset := by simpa using hp
    filter_upwards [hNC p hp] with x hx h1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hx.trans ?_)
    · exact pow_le_pow_of_le_one (norm_nonneg _) h1
        (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) mem)
    · exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _) mem))
  filter_upwards [this, small] with y h1 h2 x hx
  subst hx
  exact h1 x rfl h2

include hf hn in
/-- Over an unramified value the fibre is given by finitely many holomorphic sections. -/
lemma sections {s : Y} (hs : ∀ p, f p = s → ram f p = 1) :
    ∃ σ : ↥(f ⁻¹' {s}) → Y → X, (∀ p, σ p s = p ∧ HoloAt (σ p) s) ∧
      ∀ᶠ y in 𝓝 s, Function.Injective (fun p => σ p y) ∧
        ∀ x, f x = y ↔ ∃ p, σ p y = x := by
  obtain ⟨c, hc, sc, c0⟩ := centred s
  have fin := fibre hf hn s
  have : Finite ↥(f ⁻¹' {s}) := fin
  obtain ⟨U, hU, dU⟩ := fin.t2_separation
  have loc (p : ↥(f ⁻¹' {s})) := powerAt (p := p.1) hf hn hc
    (by rw [show f p.1 = s from p.2]; exact sc) (by rw [show f p.1 = s from p.2]; exact c0)
    ((hU p.1).2.mem_nhds (hU p.1).1)
  choose u r hr hp hV ht using loc
  have near (p) : ∀ᶠ y in 𝓝 s, y ∈ c.source ∧ c y ∈ (u p).target := by
    refine Filter.Eventually.and (c.open_source.mem_nhds sc) ((c.continuousAt sc) ?_)
    rw [c0]
    exact (u p).open_target.mem_nhds (by rw [ht]; exact mem_ball_self (hr p))
  have one (p : ↥(f ⁻¹' {s})) : ram f p.1 = 1 := hs p.1 p.2
  have co (p x) (hx : x ∈ (u p).source) : f x ∈ c.source ∧ c (f x) = u p x := by
    have := (hp p).2.2.2.2.2.2 x hx
    rwa [one, pow_one] at this
  have sec (p) {y} (hy : y ∈ c.source ∧ c y ∈ (u p).target) :
      f ((u p).symm (c y)) = y := by
    have := co p _ ((u p).map_target hy.2)
    rw [(u p).right_inv hy.2] at this
    exact c.injOn this.1 hy.1 this.2
  refine ⟨fun p y => (u p).symm (c y), fun p => ⟨?_, ?_⟩, ?_⟩
  · have : c s = u p p.1 := by rw [c0, (hp p).2.2.2.2.1]
    simp only [this]
    exact (u p).left_inv (hp p).2.2.1
  · refine ContMDiffAt.comp s (g := (u p).symm) ?_ (contMDiffAt_of_mem_maximalAtlas hc sc)
    exact contMDiffAt_symm_of_mem_maximalAtlas (hp p).1 (near p).self_of_nhds.2
  · have cov := near_fibre hf (s := s) (V := ⋃ p, (u p).source) (by
      intro p hp'
      exact mem_of_superset ((u ⟨p, hp'⟩).open_source.mem_nhds (hp ⟨p, hp'⟩).2.2.1)
        (subset_iUnion (fun p => (u p).source) ⟨p, hp'⟩))
    filter_upwards [cov, eventually_all.mpr near] with y h1 h2
    refine ⟨fun p q e => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · by_contra ne
      have := dU p.2 q.2 (fun e => ne (Subtype.ext e))
      refine Set.disjoint_left.mp this (hV p ((u p).map_target (h2 p).2)) ?_
      have e' : (u p).symm (c y) = (u q).symm (c y) := e
      rw [e']
      exact hV q ((u q).map_target (h2 q).2)
    · obtain ⟨p, hx'⟩ := mem_iUnion.mp (h1 x hx)
      refine ⟨p, ?_⟩
      have := (co p x hx').2
      rw [hx] at this
      simp only [this]
      exact (u p).left_inv hx'
    · rintro ⟨p, rfl⟩
      exact sec p (h2 p)

include hf hn in
/-- Outside finitely many points of `X` nothing is ramified and `h` is holomorphic. -/
lemma bad_finite {h : X → ℂ} (hh : Mero h) :
    {x | ¬ (ram f x = 1 ∧ HoloAt h x)}.Finite :=
  finite_of_near fun p => by
    filter_upwards [ram_near hf (ram_pos hf hn p).ne', nearHolo (hh p)] with x h1 h2 h3
    exact h3 ⟨h1, h2⟩

/-- An expression in the values of `h` on the fibres. -/
structure Symm (f : X → Y) (h : X → ℂ) (g : Y → ℂ) : Prop where
  /-- It is holomorphic where the fibre has holomorphic sections and `h` is holomorphic. -/
  holo : ∀ s, (∀ p, f p = s → ram f p = 1 ∧ HoloAt h p) → HoloAt g s
  /-- It grows at most like a power if `h` does so on the fibres. -/
  grow : ∀ (N : ℕ) (C : ℝ), 0 ≤ C → ∃ (M : ℕ) (K : ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y,
    (∀ x, f x = y → t ^ N * ‖h x‖ ≤ C) → t ^ M * ‖g y‖ ≤ K

include hf hn in
/-- Symmetric expressions are meromorphic functions of the base point. -/
theorem Symm.mero {h : X → ℂ} (hh : Mero h) {g : Y → ℂ} (hg : Symm f h g) : Mero g := by
  intro s
  obtain ⟨c, hc, sc, c0⟩ := centred s
  obtain ⟨N, C, hNC⟩ := fibre_tame hf hn hh hc sc c0
  have bad := (bad_finite hf hn hh).image f
  have good : ∀ᶠ y in 𝓝[≠] s, HoloAt g y := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((bad.sdiff (t := {s})).isClosed.isOpen_compl.mem_nhds
      (x := s) (by simp)), self_mem_nhdsWithin] with y h1 h2
    refine hg.holo y fun p hp => ?_
    by_contra h
    exact h1 ⟨⟨p, h, hp⟩, h2⟩
  obtain ⟨M, K, hMK⟩ := hg.grow N |C| (abs_nonneg _)
  refine mero_of_tame hc sc c0 good (N := M) (C := K) ?_
  filter_upwards [hNC.filter_mono nhdsWithin_le_nhds] with y hy
  exact hMK _ (norm_nonneg _) hy.1 y fun x hx => (hy.2 x hx).trans (le_abs_self _)

lemma holo_sum {ι : Type*} (I : Finset ι) {g : ι → Y → ℂ} {s : Y} (h : ∀ i ∈ I, HoloAt (g i) s) :
    HoloAt (fun y => ∑ i ∈ I, g i y) s := by
  classical
  induction I using Finset.induction with
  | empty => simpa using contMDiffAt_const
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact ContMDiffAt.add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma holo_prod {ι : Type*} (I : Finset ι) {b : ι → Y → ℂ} {s : Y} (h : ∀ i ∈ I, HoloAt (b i) s)
    (k : ℕ) : HoloAt (fun y => (∏ i ∈ I, (Polynomial.X - C (b i y))).coeff k) s := by
  classical
  induction I using Finset.induction generalizing k with
  | empty => simpa using contMDiffAt_const
  | insert a I ha ih =>
    have ih' := ih fun i hi => h i (by simp [hi])
    have ba := h a (by simp)
    simp only [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_C_mul]
    refine ContMDiffAt.sub ?_ (ContMDiffAt.mul ba (ih' k))
    cases k with
    | zero => simpa using contMDiffAt_const
    | succ k => simpa only [coeff_X_mul] using ih' k

lemma grow_step (n : ℕ) {t C₀ A B D M : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h0 : 0 ≤ C₀) (hA : 0 ≤ A)
    (_ : 0 ≤ B) (hD : 0 ≤ D) (_ : 0 ≤ M) (e1 : t ^ n * A ≤ M) (e2 : t * B ≤ C₀)
    (e3 : t ^ n * D ≤ M) : t ^ (n + 1) * (A + B * D) ≤ (1 + C₀) * M := by
  have k1 := mul_le_mul t1 e1 (by positivity) zero_le_one
  have k2 := mul_le_mul e2 e3 (by positivity) h0
  calc t ^ (n + 1) * (A + B * D) = t * (t ^ n * A) + t * B * (t ^ n * D) := by ring
    _ ≤ 1 * M + C₀ * M := add_le_add k1 k2
    _ = (1 + C₀) * M := by ring

lemma grow_prod {ι : Type*} (I : Finset ι) {b : ι → ℂ} {t C₀ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h0 : 0 ≤ C₀) (h : ∀ i ∈ I, t * ‖b i‖ ≤ C₀) (k : ℕ) :
    t ^ I.card * ‖(∏ i ∈ I, (Polynomial.X - C (b i))).coeff k‖ ≤ (1 + C₀) ^ I.card := by
  classical
  induction I using Finset.induction generalizing k with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul, coeff_one]
    split_ifs <;> simp
  | insert a I ha ih =>
    have ih' := ih fun i hi => h i (by simp [hi])
    have ba := h a (by simp)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, sub_mul, coeff_sub, coeff_C_mul]
    generalize ∏ i ∈ I, (Polynomial.X - C (b i)) = P at ih'
    have e1 : t ^ I.card * ‖(Polynomial.X * P).coeff k‖ ≤ (1 + C₀) ^ I.card := by
      cases k with
      | zero => simp only [mul_coeff_zero, coeff_X_zero, zero_mul, norm_zero, mul_zero]; positivity
      | succ k => rw [coeff_X_mul]; exact ih' k
    have e3 := grow_step I.card t0 t1 h0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (by positivity) e1 ba (ih' k)
    rw [pow_succ (1 + C₀), mul_comm ((1 + C₀) ^ I.card)]
    refine le_trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) (by positivity)) e3
    rw [norm_mul]

section Two
variable {d : ℕ} (hd : IsDegree f d)
include hf hn hd

lemma fibre_card (y : Y) : (f ⁻¹' {y}).ncard ≤ d := by
  obtain ⟨fi, e⟩ := hd y
  rw [← e, finsum_mem_eq_finite_toFinset_sum _ fi, ncard_eq_toFinset_card _ fi,
    Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p _ => ram_pos hf hn p

/-- The sum of the values on a fibre. -/
lemma symm_sum (h : X → ℂ) : Symm f h fun y => ∑ᶠ x ∈ f ⁻¹' {y}, h x := by
  constructor
  · intro s hs
    obtain ⟨σ, h1, h2⟩ := sections hf hn fun p hp => (hs p hp).1
    have fin : Finite ↥(f ⁻¹' {s}) := fibre hf hn s
    have := Fintype.ofFinite ↥(f ⁻¹' {s})
    have : HoloAt (fun y => ∑ p, h (σ p y)) s := holo_sum _ fun p _ =>
      ContMDiffAt.comp s (g := h) (by rw [(h1 p).1]; exact (hs p p.2).2) (h1 p).2
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [h2] with y hy
    have e : f ⁻¹' {y} = range fun p => σ p y := by ext x; exact hy.2 x
    rw [e, finsum_mem_range hy.1, finsum_eq_sum_of_fintype]
  · intro N K hK
    refine ⟨N, d * K, fun t t0 t1 y hy => ?_⟩
    have fi := (hd y).1
    rw [finsum_mem_eq_finite_toFinset_sum _ fi]
    calc t ^ N * ‖∑ x ∈ fi.toFinset, h x‖ ≤ t ^ N * ∑ x ∈ fi.toFinset, ‖h x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ∑ x ∈ fi.toFinset, t ^ N * ‖h x‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ x ∈ fi.toFinset, K := Finset.sum_le_sum fun x hx => hy x (by simpa using hx)
      _ = (f ⁻¹' {y}).ncard * K := by rw [Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card _ fi]
      _ ≤ d * K := mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_card hf hn hd y) hK

/-- The coefficients of the polynomial whose zeros are the values on a fibre. -/
lemma symm_prod (h : X → ℂ) (k : ℕ) :
    Symm f h fun y => (∏ᶠ x ∈ f ⁻¹' {y}, (Polynomial.X - C (h x))).coeff k := by
  constructor
  · intro s hs
    obtain ⟨σ, h1, h2⟩ := sections hf hn fun p hp => (hs p hp).1
    have fin : Finite ↥(f ⁻¹' {s}) := fibre hf hn s
    have := Fintype.ofFinite ↥(f ⁻¹' {s})
    have : HoloAt (fun y => (∏ p, (Polynomial.X - C (h (σ p y)))).coeff k) s :=
      holo_prod _ (fun p _ =>
        ContMDiffAt.comp s (g := h) (by rw [(h1 p).1]; exact (hs p p.2).2) (h1 p).2) k
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [h2] with y hy
    have e : f ⁻¹' {y} = range fun p => σ p y := by ext x; exact hy.2 x
    rw [e, finprod_mem_range hy.1, finprod_eq_prod_of_fintype]
  · intro N K hK
    refine ⟨N * d, (1 + K) ^ d, fun t t0 t1 y hy => ?_⟩
    have fi := (hd y).1
    have cd := fibre_card hf hn hd y
    rw [ncard_eq_toFinset_card _ fi] at cd
    rw [finprod_mem_eq_finite_toFinset_prod _ fi, pow_mul]
    have tN : t ^ N ≤ 1 := pow_le_one₀ t0 t1
    calc (t ^ N) ^ d * _ ≤ (t ^ N) ^ fi.toFinset.card * _ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) tN cd) (norm_nonneg _)
      _ ≤ (1 + K) ^ fi.toFinset.card := grow_prod _ (by positivity) tN hK
          (fun x hx => hy x (by simpa using hx)) k
      _ ≤ (1 + K) ^ d := pow_le_pow_right₀ (by linarith) cd
end Two

/-- A function on the sphere that is meromorphic in the charts is a quotient of polynomials
outside a finite set. -/
lemma rational {g : OnePoint ℂ → ℂ} (hg : Mero g) :
    ∃ P Q : ℂ[X], Q ≠ 0 ∧ {a : ℂ | ¬ (Q.eval a ≠ 0 ∧ g a * Q.eval a = P.eval a)}.Finite := by
  obtain ⟨F, hF, ne, near, -, -⟩ := fill hg
  obtain ⟨P, Q, ⟨hQ, e⟩, -⟩ := Sphere.rational hF ne
  refine ⟨P, Q, hQ, ?_⟩
  have f1 : {x | ¬ (toC ∘ F) x = g x}.Finite := finite_of_near fun p => (near p).mono fun x hx h => h hx
  refine ((Q.roots.toFinset.finite_toSet).union (f1.preimage (f := ((↑) : ℂ → OnePoint ℂ))
    OnePoint.coe_injective.injOn)).subset fun a ha => ?_
  by_cases h : Q.eval a = 0
  · left; simpa [hQ] using h
  · right
    intro h1
    refine ha ⟨h, ?_⟩
    rw [← h1, Function.comp, e a h, toC_coe]
    field_simp

end
end Arche.Lessons.RiemannSurfaces.AlgebraicTrace
