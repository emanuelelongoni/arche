import Arche.Lessons.LieStructure.SerreIdeal
import Arche.Lessons.RootSystems.CartanMatrix

/-! `ring.lie-structure.serre.proof`, steps 5 and 6: in an algebra with Serre's relations the
Weyl group moves the weights, and the weights are 0 and the roots. -/
namespace Arche.Lessons.LieStructure.SerreWeights
open Module LieAlgebra LieAlgebras.Sl2 Triangular Presentation SerreIdeal
attribute [local instance 100] LieRing.ofAssociativeRing

section Local
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {H E F : End ℂ V}
  (rhe : ∀ x, H (E x) = E (H x) + (2 : ℂ) • E x)
  (rhf : ∀ x, H (F x) = F (H x) + (-2 : ℂ) • F x)
  (ref : ∀ x, E (F x) = F (E x) + H x)

include rhf ref in
lemma raise {z : V} {d : ℂ} (hz : H z = d • z) (a : ℕ) : E (chain F z (a + 1)) =
    chain F (E z) (a + 1) + ((a + 1 : ℂ) * (d - a)) • chain F z a := by
  induction a with
  | zero => simp [chain, ref, hz]
  | succ a ih =>
    rw [show chain F z (a + 1 + 1) = F (chain F z (a + 1)) from rfl, ref, ih, shift H F _ rhf hz,
      map_add, map_smul, show F (chain F (E z) (a + 1)) = chain F (E z) (a + 1 + 1) from rfl,
      show F (chain F z a) = chain F z (a + 1) from rfl, Nat.cast_succ]
    module

include rhe rhf ref in
/-- Step 5: if `e` and `f` are locally nilpotent, an eigenvector of `h` lies in an invariant
subspace of finite dimension: the span of the `f ^ a e ^ b y`. -/
theorem exists_local {y : V} {c : ℂ} (hy : H y = c • y) (nE : ∃ n, chain E y n = 0)
    (nF : ∀ z, ∃ n, chain F z n = 0) :
    ∃ W : Submodule ℂ V, W.FG ∧ y ∈ W ∧ (∀ z ∈ W, E z ∈ W) ∧ ∀ z ∈ W, F z ∈ W := by
  obtain ⟨M, hM⟩ := nE
  choose N hN using fun b => nF (chain E y b)
  have stay {A : End ℂ V} {z : V} {n : ℕ} (h : chain A z n = 0) (k : ℕ) : chain A z (n + k) = 0 := by
    induction k with
    | zero => exact h
    | succ k ih => change A (chain A z (n + k)) = 0; rw [ih, map_zero]
  let N' := (Finset.range M).sup N
  let S : Set V := (fun p : ℕ × ℕ => chain F (chain E y p.2) p.1) '' (Set.Iio N' ×ˢ Set.Iio M)
  let W := Submodule.span ℂ S
  have mem (a b : ℕ) : chain F (chain E y b) a ∈ W := by
    rcases Nat.lt_or_ge b M with hb | hb
    · rcases Nat.lt_or_ge a N' with ha | ha
      · exact Submodule.subset_span ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      · have : N b ≤ N' := Finset.le_sup (f := N) (Finset.mem_range.mpr hb)
        have := stay (hN b) (a - N b)
        rw [Nat.add_sub_cancel' (by omega)] at this
        rw [this]; exact W.zero_mem
    · have := stay hM (b - M)
      rw [Nat.add_sub_cancel' hb] at this
      rw [this, show chain F (0 : V) a = 0 by
        clear * -
        induction a with
        | zero => rfl
        | succ a ih => rw [chain, ih, map_zero]]
      exact W.zero_mem
  have st (A : End ℂ V) (h : ∀ a b, A (chain F (chain E y b) a) ∈ W) : ∀ z ∈ W, A z ∈ W := by
    have le : W ≤ W.comap A := by
      rw [Submodule.span_le]
      rintro _ ⟨p, -, rfl⟩
      exact h _ _
    exact fun z hz => le hz
  refine ⟨W, Submodule.fg_span ((Set.finite_Iio _).prod (Set.finite_Iio _) |>.image _), mem 0 0,
    st E fun a b => ?_, st F fun a b => mem (a + 1) b⟩
  cases a with
  | zero => exact mem 0 (b + 1)
  | succ a =>
    rw [raise rhf ref (shift H E 2 rhe hy b)]
    exact W.add_mem (mem (a + 1) (b + 1)) (W.smul_mem _ (mem a b))
end Local

variable {ι : Type} {C : ι → ι → ℤ} {G : Type*} [LieRing G] [LieAlgebra ℂ G] {e f h : ι → G}

lemma Rel4.swap (g4 : Rel4 C e f) : Rel4 C f e := fun i j ij => (g4 i j ij).symm

/-- Step 5: `ad e_j` is locally nilpotent, since the elements it kills in the end form a
subalgebra. -/
theorem nilpotent (g : Rel C e f h) (g4 : Rel4 C e f) (j : ι) (x : G) :
    ∃ n, chain (ad ℂ G (e j)) x n = 0 := by
  have : LieSubalgebra.engel ℂ (e j) = ⊤ := by
    refine g.gen _ fun i => ⟨?_, ?_⟩ <;> rw [LieSubalgebra.mem_engel_iff]
    · by_cases ij : i = j
      · subst ij; exact ⟨1, by rw [pow_one, ad_apply, lie_self]⟩
      · exact ⟨_, (g4 i j ij).1⟩
    · by_cases ij : i = j
      · subst ij
        refine ⟨3, ?_⟩
        rw [pow_succ, pow_two, mul_apply_eq_comp, mul_apply_eq_comp]
        simp only [ad_apply]
        rw [g.ef, ← lie_skew (e i) (h i), g.he, lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
      · exact ⟨1, by rw [pow_one, ad_apply, g.cross j i (Ne.symm ij)]⟩
  have m : x ∈ LieSubalgebra.engel ℂ (e j) := by rw [this]; trivial
  obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff _ _ _).mp m
  exact ⟨n, by rw [Opposite.chain_pow]; exact hn⟩

lemma pow_mem {χ ψ : ι → ℂ} {x : G} (hx : x ∈ Wt h ψ) (n : ℕ) :
    ∀ y ∈ Wt h χ, (ad ℂ G x ^ n) y ∈ Wt h (χ + (n : ℂ) • ψ) := by
  intro y hy
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := lie_Wt hx ih
    rwa [show ψ + (χ + (n : ℂ) • ψ) = χ + ((n + 1 : ℕ) : ℂ) • ψ by push_cast; module] at this

/-- Step 5: a power of `ad e_j` or `ad f_j` maps the space of `χ` injectively into that of
`s_j χ = χ - χ_j α_j`. -/
theorem move (hC : IsCartan C) (g : Rel C e f h) (g4 : Rel4 C e f) (j : ι) {χ : ι → ℂ} {z : ℤ}
    (hz : χ j = z) : ∃ T : End ℂ G, (∀ y ∈ Wt h χ, T y ∈ Wt h (χ - χ j • r C j)) ∧
      (∀ y ∈ Wt h χ, T y = 0 → y = 0) ∧ ∀ A : LieIdeal ℂ G, ∀ y ∈ A, T y ∈ A := by
  have id (x : G) (n : ℕ) (A : LieIdeal ℂ G) : ∀ y ∈ A, (ad ℂ G x ^ n) y ∈ A := by
    intro y hy
    induction n with
    | zero => exact hy
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact A.lie_mem ih
  have loc {y : G} (hy : y ∈ Wt h χ) := exists_local (op_he hC g j) (op_hf hC g j) (op_ef g j)
    (hy j) (nilpotent g g4 j y) (nilpotent g.swap (Rel4.swap g4) j)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · refine ⟨ad ℂ G (f j) ^ n, fun y hy => ?_, fun y hy z => ?_, id _ n⟩
    · have := pow_mem (g.f_mem j) n y hy
      rwa [smul_neg, ← sub_eq_add_neg, show (n : ℂ) = χ j by rw [hz]; rfl] at this
    · obtain ⟨W, fg, m, sE, sF⟩ := loc hy
      exact (Opposite.pow_ne_local (op_he hC g j) (op_hf hC g j) (op_ef g j) fg sE sF n m).1
        (by rw [ad_apply, hy j, hz]; rfl) z
  · refine ⟨ad ℂ G (e j) ^ n, fun y hy => ?_, fun y hy z => ?_, id _ n⟩
    · have := pow_mem (g.e_mem j) n y hy
      rwa [show (n : ℂ) = -χ j by rw [hz]; push_cast; ring, neg_smul, ← sub_eq_add_neg] at this
    · obtain ⟨W, fg, m, sE, sF⟩ := loc hy
      exact (Opposite.pow_ne_local (op_he hC g j) (op_hf hC g j) (op_ef g j) fg sE sF n m).2
        (by rw [ad_apply, hy j, hz]; push_cast; rfl) z

/-! ### Step 6 -/
section Roots
open RootSystems.Shared RootSystems.Simple RootSystems.WeylGroup
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {v : E}
  (rs : IsRootSystem Φ) (reg : Regular Φ v) (a : ι ≃ simple Φ v)
  (hn : ∀ i j, n (a i : E) (a j : E) = C i j)

/-- The weight that belongs to a vector `x`: `χ_j = n(x, α_j)`. -/
noncomputable def χ (a : ι ≃ simple Φ v) (x : E) : ι → ℂ := fun j => (n x (a j : E) : ℂ)

lemma χ_add (x y : E) : χ a (x + y) = χ a x + χ a y := by
  funext j; simp only [χ, n_add, Pi.add_apply]; push_cast; rfl
lemma χ_smul (c : ℝ) (x : E) : χ a (c • x) = (c : ℂ) • χ a x := by
  funext j; simp only [χ, n_smul, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
lemma χ_zero : χ a (0 : E) = 0 := by
  have := χ_smul a 0 (0 : E)
  rwa [zero_smul, Complex.ofReal_zero, zero_smul] at this
include hn in
lemma χ_simple (i : ι) : χ a (a i : E) = r C i := by
  funext j; simp only [χ, hn, r]; norm_cast
include hn in
lemma χ_s (j : ι) (x : E) : χ a (s (a j : E) x) = χ a x - χ a x j • r C j := by
  rw [s_apply, sub_eq_add_neg, ← neg_smul, χ_add, χ_smul, χ_simple a hn]
  simp only [χ]; push_cast; module
include hn in
lemma χ_sum [Fintype ι] (k : ι → ℝ) : χ a (∑ i, k i • (a i : E)) = ∑ i, (k i : ℂ) • r C i := by
  let F : E →+ (ι → ℂ) := ⟨⟨χ a, χ_zero a⟩, χ_add a⟩
  change F _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change χ a _ = _
    rw [χ_smul, χ_simple a hn]

include rs reg in
lemma χ_inj : Function.Injective (χ a) := by
  intro x y h
  have z (j : ι) : ⟪x - y, (a j : E)⟫ = 0 := by
    rw [← n_eq_zero_iff (rs.ne_zero (simple_subset (a j).2)), n_sub, sub_eq_zero]
    have := congrFun h j
    simp only [χ] at this
    exact_mod_cast this
  have all (u : E) : ⟪x - y, u⟫ = 0 := by
    have m : u ∈ Submodule.span ℝ (Set.range fun α : simple Φ v => (α : E)) := by
      rw [span_simple rs reg]; trivial
    induction m using Submodule.span_induction with
    | mem _ h => obtain ⟨α, rfl⟩ := h; obtain ⟨j, rfl⟩ := a.surjective α; exact z j
    | zero => exact inner_zero_right _
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (all (x - y)))

include rs reg hn in
/-- The Cartan matrix of a root system has the properties that were used. -/
theorem isCartan [Fintype ι] : IsCartan C := by
  classical
  have ne (i : ι) : (a i : E) ≠ 0 := rs.ne_zero (simple_subset (a i).2)
  have rows : LinearIndependent ℂ (r C) := by
    rw [Fintype.linearIndependent_iff]
    have real (c : ι → ℝ) (hc : ∑ i, (c i : ℂ) • r C i = 0) (i : ι) : c i = 0 := by
      rw [← χ_sum a hn, ← χ_zero a] at hc
      have := χ_inj rs reg a hc
      have li : LinearIndependent ℝ fun i => (a i : E) := (independent rs reg).comp a a.injective
      exact Fintype.linearIndependent_iff.mp li c this i
    intro c hc i
    have co (j : ι) : ∑ i, c i * (C i j : ℝ) = 0 := by
      have := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, r, smul_eq_mul, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by norm_cast
    have re := real (fun i => (c i).re) (by
      funext j
      have := congrArg Complex.re (co j)
      simp only [Complex.re_sum, Complex.re_mul_ofReal, Complex.zero_re] at this
      simp only [Finset.sum_apply, Pi.smul_apply, r, smul_eq_mul, Pi.zero_apply]
      exact_mod_cast this) i
    have im := real (fun i => (c i).im) (by
      funext j
      have := congrArg Complex.im (co j)
      simp only [Complex.im_sum, Complex.im_mul_ofReal, Complex.zero_im] at this
      simp only [Finset.sum_apply, Pi.smul_apply, r, smul_eq_mul, Pi.zero_apply]
      exact_mod_cast this) i
    exact Complex.ext re im
  refine ⟨fun i => ?_, fun i j ij => ?_, fun i j z => ?_, rows, ?_⟩
  · have := hn i i
    rw [n_self (ne i)] at this
    exact_mod_cast this.symm
  · have h1 := inner_nonpos rs reg (a i).2 (a j).2 fun h => ij (a.injective (Subtype.ext h))
    by_contra! p
    have : 0 < n (a i : E) (a j : E) := by rw [hn]; exact_mod_cast p
    exact absurd ((n_pos_iff (ne j)).mp this) (not_lt.mpr h1)
  · have h1 : n (a i : E) (a j : E) = 0 := by rw [hn, z, Int.cast_zero]
    rw [n_eq_zero_iff (ne j), real_inner_comm, ← n_eq_zero_iff (ne i), hn] at h1
    exact_mod_cast h1
  · intro inst c hc
    have u : IsUnit (Matrix.of fun i j => (C i j : ℂ)) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp 
        (show LinearIndependent ℂ (Matrix.of fun i j => (C i j : ℂ)).row from rows)
    refine Matrix.mulVec_injective_iff_isUnit.mpr u ?_
    rw [Matrix.mulVec_zero]
    funext i
    rw [Pi.zero_apply, ← hc i]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

variable [Fintype ι] [DecidableEq ι] (g : Rel C e f h) (g4 : Rel4 C e f)
include rs reg hn g g4

omit rs reg hn g4 [DecidableEq ι] in
lemma χ_int [DecidableEq ι] {x : E} (ne : Wt h (χ a x) ≠ ⊥) (j : ι) : ∃ z : ℤ, χ a x j = z := by
  obtain ⟨k, hk | hk⟩ := Wt_sign g ne
  · refine ⟨∑ i, k i * C i j, ?_⟩
    rw [hk]; simp [r]
  · refine ⟨-∑ i, k i * C i j, ?_⟩
    rw [hk]; simp [r]

/-- Step 5: the Weyl group moves the weights in any ideal. -/
theorem weyl_ideal (A : LieIdeal ℂ G) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ weyl Φ) (x : E) :
    A.toSubmodule ⊓ Wt h (χ a x) ≠ ⊥ ↔ A.toSubmodule ⊓ Wt h (χ a (w x)) ≠ ⊥ := by
  have hC := isCartan rs reg a hn
  have one (j : ι) (x : E) (ne : A.toSubmodule ⊓ Wt h (χ a x) ≠ ⊥) :
      A.toSubmodule ⊓ Wt h (χ a (s (a j : E) x)) ≠ ⊥ := by
    obtain ⟨y, ⟨yA, hy⟩, ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    obtain ⟨z, hz⟩ := χ_int a g (x := x) (fun b => ny (by
      have hy : y ∈ Wt h (χ a x) := hy
      rw [b] at hy; exact (Submodule.mem_bot ℂ).mp hy)) j
    obtain ⟨T, h1, h2, h3⟩ := move hC g g4 j hz
    intro b
    refine ny (h2 y hy ?_)
    have : T y ∈ A.toSubmodule ⊓ Wt h (χ a (s (a j : E) x)) :=
      ⟨h3 A y yA, by rw [χ_s a hn]; exact h1 y hy⟩
    rw [b] at this
    exact (Submodule.mem_bot ℂ).mp this
  rw [← simpleWeyl_eq rs reg] at hw
  induction hw using Subgroup.closure_induction generalizing x with
  | mem _ h =>
    obtain ⟨α, hα, rfl⟩ := h
    obtain ⟨j, hj⟩ := a.surjective ⟨α, hα⟩
    have : α = a j := by rw [hj]
    rw [this]
    exact ⟨one j x, fun h => by have := one j _ h; rwa [s_s] at this⟩
  | one => rfl
  | mul u v _ _ hu hv => exact (hv x).trans (hu (v x))
  | inv u _ hu =>
    have := hu (u⁻¹ x)
    rw [app_inv] at this
    exact this.symm

/-- Step 5: weight spaces for `x` and `w x` have the same dimension. -/
theorem weyl_dim {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ weyl Φ) (x : E) :
    finrank ℂ (Wt h (χ a (w x))) = finrank ℂ (Wt h (χ a x)) := by
  have hC := isCartan rs reg a hn
  have one (j : ι) (x : E) : finrank ℂ (Wt h (χ a x)) ≤ finrank ℂ (Wt h (χ a (s (a j : E) x))) := by
    by_cases b : Wt h (χ a x) = ⊥
    · rw [b, finrank_bot]; exact Nat.zero_le _
    obtain ⟨z, hz⟩ := χ_int a g b j
    obtain ⟨T, h1, h2, -⟩ := move hC g g4 j hz
    rw [← χ_s a hn] at h1
    have := Wt_finite hC.rows g (χ a (s (a j : E) x))
    refine LinearMap.finrank_le_finrank_of_injective (f := T.restrict h1) ?_
    rw [injective_iff_map_eq_zero]
    exact fun y hy => Subtype.ext (h2 y y.2 (congrArg Subtype.val hy))
  rw [← simpleWeyl_eq rs reg] at hw
  induction hw using Subgroup.closure_induction generalizing x with
  | mem _ h =>
    obtain ⟨α, hα, rfl⟩ := h
    obtain ⟨j, hj⟩ := a.surjective ⟨α, hα⟩
    have : α = a j := by rw [hj]
    rw [this]
    refine le_antisymm ?_ (one j x)
    have := one j (s (a j : E) x)
    rwa [s_s] at this
  | one => rfl
  | mul u v _ _ hu hv => exact (hu (v x)).trans (hv x)
  | inv u _ hu =>
    have := hu (u⁻¹ x)
    rw [app_inv] at this
    exact this.symm

omit g4 in
/-- The space of a root has dimension 1. -/
theorem root_dim (g4 : Rel4 C e f) (he : ∀ i, e i ≠ 0) {β : E} (hβ : β ∈ Φ) :
    finrank ℂ (Wt h (χ a β)) = 1 := by
  obtain ⟨w, hw, α, hα, rfl⟩ := root_orbit rs reg hβ
  obtain ⟨i, hi⟩ := a.surjective ⟨α, hα⟩
  rw [weyl_dim rs reg a hn g g4 hw, show α = a i by rw [hi], χ_simple a hn,
    Wt_simple (isCartan rs reg a hn).rows g]
  exact finrank_span_singleton (he i)

/-- Step 6: a weight that is not 0 is a root. -/
theorem weight_root {x : E} (x0 : x ≠ 0) (ne : Wt h (χ a x) ≠ ⊥) : x ∈ Φ := by
  have hC := isCartan rs reg a hn
  have moved {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ weyl Φ) : Wt h (χ a (w x)) ≠ ⊥ := by
    have := (weyl_ideal rs reg a hn g g4 ⊤ hw x).mp (by simpa using ne)
    simpa using this
  by_cases mult : ∃ β ∈ Φ, ∃ c : ℝ, x = c • β
  · obtain ⟨β, hβ, c, rfl⟩ := mult
    obtain ⟨w, hw, α, hα, rfl⟩ := root_orbit rs reg hβ
    obtain ⟨i, hi⟩ := a.surjective ⟨α, hα⟩
    have := moved (inv_mem hw)
    rw [map_smul, inv_app, show α = a i by rw [hi], χ_smul, χ_simple a hn] at this
    rcases Wt_multiple hC.rows g this with h | h | h
    · have : c = 0 := by exact_mod_cast h
      rw [this, zero_smul] at x0; exact absurd rfl x0
    · have : c = 1 := by exact_mod_cast h
      rw [this, one_smul]; exact hβ
    · have : c = -1 := by exact_mod_cast h
      rw [this, neg_one_smul]; exact rs.neg_mem hβ
  · -- a regular vector orthogonal to x
    exfalso
    push Not at mult
    let K := (ℝ ∙ x)ᗮ
    obtain ⟨μ, hμ⟩ : ∃ μ : K, Regular Φ (μ : E) := by
      by_contra! hc
      have hne : (⋃ p ∈ rs.finite.toFinset.image
          (fun β => (innerₛₗ ℝ β).ker.comap K.subtype), (p : Set K)) ≠ Set.univ := by
        classical
        apply Subspace.biUnion_ne_univ_of_top_notMem
        intro hT
        obtain ⟨β, hβ, h2⟩ := Finset.mem_image.1 hT
        have hβ := rs.finite.mem_toFinset.1 hβ
        have : β ∈ Kᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          have : (⟨u, hu⟩ : K) ∈ (innerₛₗ ℝ β).ker.comap K.subtype := h2 ▸ Submodule.mem_top
          rw [real_inner_comm]
          simpa using this
        rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at this
        obtain ⟨c, hc⟩ := this
        have c0 : c ≠ 0 := by rintro rfl; exact rs.ne_zero hβ (by rw [← hc, zero_smul])
        exact mult β hβ c⁻¹ (by rw [← hc, inv_smul_smul₀ c0])
      apply hne
      ext u
      have := hc u
      simp only [Regular, not_forall, not_not] at this
      obtain ⟨β, hβ, h3⟩ := this
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨_, Finset.mem_image_of_mem _ (rs.finite.mem_toFinset.2 hβ),
        by simpa [real_inner_comm] using h3⟩
    obtain ⟨w, hw, hwC⟩ := exists_to_C rs reg hμ
    have z : ⟪w μ, w x⟫ = 0 := by
      rw [inner_map, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp μ.2 x (Submodule.mem_span_singleton_self x)
    obtain ⟨k, hk⟩ := Wt_sign g (moved hw)
    let y := ∑ i, (k i : ℝ) • (a i : E)
    have hy : w x = y ∨ w x = (-1 : ℝ) • y := by
      refine hk.imp (fun h => χ_inj rs reg a ?_) (fun h => χ_inj rs reg a ?_)
      · rw [h, χ_sum a hn]; push_cast; rfl
      · rw [h, χ_smul, χ_sum a hn]; push_cast; rw [neg_one_smul]
    have z' : ⟪w μ, y⟫ = 0 := by
      rcases hy with h | h
      · rwa [h] at z
      · rw [h, real_inner_smul_right] at z; linarith
    have pos (i : ι) : 0 < ⟪w μ, (a i : E)⟫ := hwC _ (a i).2
    rw [inner_sum] at z'
    simp only [real_inner_smul_right] at z'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by have := pos i; positivity] at z'
    have y0 : y = 0 := Finset.sum_eq_zero fun i hi => by
      rw [(mul_eq_zero.mp (z' i hi)).resolve_right (pos i).ne', zero_smul]
    have : w x = 0 := by
      rcases hy with h | h
      · rw [h, y0]
      · rw [h, y0, smul_zero]
    exact x0 (w.map_eq_zero_iff.mp this)

omit rs reg g4 in
/-- Every weight belongs to a vector. -/
lemma exists_vec {ψ : ι → ℂ} (ne : Wt h ψ ≠ ⊥) : ∃ x, ψ = χ a x := by
  obtain ⟨k, hk | hk⟩ := Wt_sign g ne
  · exact ⟨∑ i, (k i : ℝ) • (a i : E), by rw [hk, χ_sum a hn]; push_cast; rfl⟩
  · exact ⟨(-1 : ℝ) • ∑ i, (k i : ℝ) • (a i : E), by
      rw [hk, χ_smul, χ_sum a hn]; push_cast; rw [neg_one_smul]⟩

/-- Step 6: the space of 0 and those of the roots form a direct sum that is the whole algebra. -/
theorem decomposition :
    iSupIndep (fun o : Option Φ => Wt h (χ a (o.elim 0 Subtype.val))) ∧
      ⨆ o : Option Φ, Wt h (χ a (o.elim 0 Subtype.val)) = ⊤ := by
  constructor
  · refine (Triangular.indep g).comp (f := fun o : Option Φ => χ a (o.elim 0 Subtype.val))
      ((χ_inj rs reg a).comp ?_)
    rintro (_ | β) (_ | γ) h
    · rfl
    · exact absurd h.symm (rs.ne_zero γ.2)
    · exact absurd h (rs.ne_zero β.2)
    · exact congrArg some (Subtype.ext h)
  · rw [eq_top_iff, ← sum_Wt g]
    refine iSup_le fun ψ => ?_
    by_cases ne : Wt h ψ = ⊥
    · rw [ne]; exact bot_le
    obtain ⟨x, rfl⟩ := exists_vec a hn g ne
    by_cases x0 : x = 0
    · exact le_iSup_of_le none (by rw [x0]; exact le_rfl)
    · exact le_iSup_of_le (some ⟨x, weight_root rs reg a hn g g4 x0 ne⟩) le_rfl

omit g4 in
/-- Step 6: the dimension is `r + |Φ|`. -/
theorem dimension (g4 : Rel4 C e f) (hi : LinearIndependent ℂ h) :
    FiniteDimensional ℂ G ∧ finrank ℂ G = Fintype.card ι + Φ.ncard := by
  classical
  have hC := isCartan rs reg a hn
  have := rs.finite.fintype
  obtain ⟨ind, top⟩ := decomposition rs reg a hn g g4
  have int := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind top
  have fin (o : Option Φ) := Wt_finite hC.rows g (χ a (o.elim 0 Subtype.val))
  let T := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun o : Option Φ =>
    Wt h (χ a (o.elim 0 Subtype.val))) int
  have he (i : ι) : e i ≠ 0 := fun z => hi.ne_zero i (by rw [← g.ef, z, zero_lie])
  refine ⟨Module.Finite.equiv T, ?_⟩
  rw [← T.finrank_eq, finrank_directSum, Fintype.sum_option]
  congr 1
  · change finrank ℂ (Wt h (χ a 0)) = _
    rw [χ_zero, Wt_zero hC.rows g]
    exact finrank_span_eq_card hi
  · rw [Finset.sum_congr rfl fun β _ => root_dim rs reg a hn g g4 he β.2]
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
end Roots

end Arche.Lessons.LieStructure.SerreWeights
