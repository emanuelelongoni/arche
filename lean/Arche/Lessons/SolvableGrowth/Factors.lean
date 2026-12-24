import Arche.Lessons.SolvableGrowth.Kernels
import Arche.Lessons.SolvableGrowth.Collection
import Arche.Lessons.SolvableGrowth.Eigenvalues

/-!
Step 5 of the proof of `grp.geometric.polynomial-growth`: the action of `G` by conjugation on the
factors `γ_i(M)/γ_{i+1}(M)` of a normal subgroup `M`. In a group without exponential growth a power
of each element acts unipotently.
-/

noncomputable section

namespace Arche.Lessons.SolvableGrowth.Factors

open Shared Kernels Subgroup
open Arche.Lessons.LieRings.Filtration
open scoped commutatorElement

variable {G : Type*} [Group G] (M : Subgroup G) [M.Normal]

/-- The terms `γ_i(M)`, as subgroups of `M`. -/
abbrev F (i : ℕ+) : Subgroup M := (lower M).F i

/-- The factor `γ_i(M)/γ_{i+1}(M)`, written additively. -/
abbrev B (i : ℕ+) : Type _ := (lower M).L i

lemma conj_mem (g : G) (i : ℕ+) {x : M} (hx : x ∈ F M i) : MulAut.conjNormal g x ∈ F M i := by
  have hc : (F M i).Characteristic :=
    lowerCentralSeries_characteristic (⊤ : Subgroup M) i.natPred
  exact characteristic_iff_le_comap.1 hc (MulAut.conjNormal g) hx

/-- The action of `g ∈ G` on a factor by conjugation. -/
def actHom (g : G) (i : ℕ+) : B M i →+ B M i :=
  Series.lift (fun x => (lower M).cls i ⟨MulAut.conjNormal g (x : M), conj_mem M g i x.2⟩)
    (fun x y => by
      rw [← Series.cls_mul]; congr 1; apply Subtype.ext; exact map_mul _ _ _)
    (fun x hx => Series.cls_eq_zero.2 (conj_mem M g (i + 1) hx))

lemma actHom_cls (g : G) (i : ℕ+) (x : F M i) : actHom M g i ((lower M).cls i x)
    = (lower M).cls i ⟨MulAut.conjNormal g (x : M), conj_mem M g i x.2⟩ := rfl

/-- The action of `G` on a factor. -/
def ρ (i : ℕ+) : G →* Module.End ℤ (B M i) where
  toFun g := (actHom M g i).toIntLinearMap
  map_one' := by
    ext v; obtain ⟨x, rfl⟩ := Series.cls_surj v
    change actHom M 1 i _ = _
    rw [actHom_cls]
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := Series.cls_surj v
    change actHom M (g * h) i ((lower M).cls i x)
      = actHom M g i (actHom M h i ((lower M).cls i x))
    rw [actHom_cls, actHom_cls, actHom_cls]
    simp

lemma ρ_cls (i : ℕ+) (g : G) (x : F M i) : ρ M i g ((lower M).cls i x)
    = (lower M).cls i ⟨MulAut.conjNormal g (x : M), conj_mem M g i x.2⟩ := rfl

omit [M.Normal] in
/-- The factors are finitely generated, by the brackets of the first step. -/
lemma factor_finite [hM : Group.FG M] (i : ℕ+) : Module.Finite ℤ (B M i) := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 hM
  set j := i.natPred with hj
  have hij : i = j.succPNat := (PNat.succPNat_natPred i).symm
  let K : AddSubgroup (B M i) :=
    AddSubgroup.closure {v | ∃ (x : F M i), (x : M) ∈ Collection.Br S (j + 1) ∧
      (lower M).cls i x = v}
  have h1 : ∀ x ∈ Collection.lcs M j, ∃ h : x ∈ F M i, (lower M).cls i ⟨x, h⟩ ∈ K := by
    intro x hx
    rw [← Collection.closure_Br hS j] at hx
    induction hx using closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · have h : x ∈ F M i := Collection.Br_le S j hx
        exact ⟨h, AddSubgroup.subset_closure ⟨⟨x, h⟩, hx, rfl⟩⟩
      · have h : x ∈ F M (i + 1) := by
          have : (i + 1).natPred = j + 1 := by
            have := i.pos
            simp only [hj, PNat.natPred, PNat.add_coe, PNat.one_coe]; omega
          change x ∈ (⊤ : Subgroup M).lowerCentralSeries (i + 1).natPred
          rw [this]; exact hx
        refine ⟨(lower M).anti i h, ?_⟩
        rw [Series.cls_eq_zero.2 h]; exact zero_mem _
    | one => exact ⟨one_mem _, zero_mem _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨mul_mem a b, add_mem ha hb⟩
    | inv x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨inv_mem a, neg_mem ha⟩
  have hK : K = ⊤ := by
    refine top_le_iff.1 fun v _ => ?_
    obtain ⟨x, rfl⟩ := Series.cls_surj v
    exact (h1 x x.2).2
  refine Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff.2 ⟨_, hK, ?_⟩)
  refine ((Collection.Br_finite hSf (j + 1)).preimage
    (f := fun x : F M i => (x : M)) Subtype.val_injective.injOn).image ((lower M).cls i) |>.subset ?_
  rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

/-- The products `c_0^{ε_0} ⋯ c_n^{ε_n}` are mapped to the sums `∑ ε_k τ^k v`. -/
lemma pr_cls (i : ℕ+) (t : G) (x : F M i) (ε : ℕ → Bool) : ∀ n, ∃ y : F M i,
    ((y : M) : G) = pr (cj t ((x : M) : G)) ε n ∧ (lower M).cls i y
      = ∑ k ∈ Finset.range (n + 1), (if ε k then 1 else 0 : ℤ) • (ρ M i t ^ k) ((lower M).cls i x) := by
  have hfac (k : ℕ) : ∃ y : F M i,
      ((y : M) : G) = (if ε k then cj t ((x : M) : G) k else 1) ∧ (lower M).cls i y
        = (if ε k then 1 else 0 : ℤ) • (ρ M i t ^ k) ((lower M).cls i x) := by
    split
    · refine ⟨⟨MulAut.conjNormal (t ^ k) (x : M), conj_mem M _ i x.2⟩,
        MulAut.conjNormal_apply _ _, ?_⟩
      rw [one_smul, ← map_pow, ρ_cls]
    · exact ⟨1, rfl, by rw [zero_smul]; rfl⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨y, h1, h2⟩ := hfac 0
    exact ⟨y, h1, by rw [h2]; simp⟩
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := ih
    obtain ⟨z, h3, h4⟩ := hfac (n + 1)
    refine ⟨y * z, ?_, ?_⟩
    · rw [pr, ← h1, ← h3]; rfl
    · rw [Series.cls_mul, h2, h4, Finset.sum_range_succ _ (n + 1)]

/-- Step 5: some power of `t` acts unipotently on the factor. -/
theorem step5 (h : NoExp G) [Group.FG M] (t : G) (i : ℕ+) :
    ∃ q s : ℕ, 1 ≤ q ∧ (ρ M i t ^ q - 1) ^ s = 0 := by
  have := factor_finite M i
  refine Eigenvalues.unipotent (ρ M i t) (ρ M i t⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one])
    (by rw [← map_mul, mul_inv_cancel, map_one]) fun p _ v => ?_
  obtain ⟨x, rfl⟩ := Series.cls_surj v
  obtain ⟨m, ε, ε', hne, he⟩ := collision h (t ^ p) ((x : M) : G)
  obtain ⟨y, h1, h2⟩ := pr_cls M i (t ^ p) x ε m
  obtain ⟨y', h3, h4⟩ := pr_cls M i (t ^ p) x ε' m
  have hy : y = y' := Subtype.ext (Subtype.ext (by rw [h1, h3, he]))
  refine ⟨m, fun k => (if ε k then 1 else 0) - (if ε' k then 1 else 0), fun k => ?_, ?_, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; split_ifs with a b b <;> simp_all
  · simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← map_pow, ← h2, ← h4, hy, sub_self]

end Arche.Lessons.SolvableGrowth.Factors
