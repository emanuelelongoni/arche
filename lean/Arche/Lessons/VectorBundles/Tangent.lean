import Arche.Lessons.VectorBundles.Projections
import Arche.Lessons.VectorBundles.Sections
import Arche.Lessons.Degree.HairyBallDegree

/-! top.bundles.tangent.proof. -/

noncomputable section
open Set Topology Matrix Metric
namespace Arche.Lessons.VectorBundles.Tangent
open Shared Shared.VBundle Cocycles Projections
open scoped RealInnerProductSpace

/-- The unit sphere `Sⁿ` in `ℝ^(n+1)`. -/
abbrev S (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

variable {n : ℕ}

/-- The point `x` as a column of numbers. -/
abbrev col (x : S n) : Fin (n + 1) → ℝ := x.1.ofLp

lemma continuous_col : Continuous (col (n := n)) :=
  (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal

lemma col_dot (x : S n) : col x ⬝ᵥ col x = 1 := by
  have h : ⟪x.1, x.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2]; norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa using h

/-- `q(x) = x xᵀ`, the orthogonal projection onto the line `ℝx`. -/
def q (x : S n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := vecMulVec (col x) (col x)

lemma q_apply (x : S n) (v : Fin (n + 1) → ℝ) : q x *ᵥ v = (v ⬝ᵥ col x) • col x := by
  ext i
  rw [q, vecMulVec_mulVec, dotProduct_comm]
  simp [mul_comm]

lemma q_mul (x : S n) : q x * q x = q x := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, q_apply, q_apply, smul_dotProduct, col_dot]; simp

/-- The family `p = 1 - q`. -/
def p (n : ℕ) : C(S n, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  ⟨fun x => 1 - q x, continuous_const.sub
    (continuous_col.matrix_vecMulVec continuous_col)⟩

lemma p_mul (x : S n) : p n x * p n x = p n x := by
  change (1 - q x) * (1 - q x) = 1 - q x
  simp [sub_mul, mul_sub, q_mul]

/-- The vectors that are perpendicular to `x`. -/
def tan (x : S n) : Submodule ℝ (Fin (n + 1) → ℝ) where
  carrier := {v | v ⬝ᵥ col x = 0}
  add_mem' {v w} hv hw := by
    change v ⬝ᵥ col x = 0 at hv; change w ⬝ᵥ col x = 0 at hw
    change (v + w) ⬝ᵥ col x = 0
    rw [add_dotProduct, hv, hw, add_zero]
  zero_mem' := zero_dotProduct _
  smul_mem' a v hv := by
    change v ⬝ᵥ col x = 0 at hv; change (a • v) ⬝ᵥ col x = 0
    rw [smul_dotProduct, hv, smul_zero]

/-- `TSⁿ = E_p`, fibre by fibre. -/
lemma tan_eq : tan (n := n) = fun x => fix (p n x) := by
  funext x
  ext v
  change v ⬝ᵥ col x = 0 ↔ (1 - q x) *ᵥ v = v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self, q_apply]
  constructor
  · intro h; rw [h, zero_smul]
  · intro h
    have := congrArg (· ⬝ᵥ col x) h
    simpa [smul_dotProduct, col_dot] using this

/-- `TSⁿ` as a subspace of `Sⁿ × ℝ^(n+1)`. -/
instance tanTop : TopologicalSpace (Pt fun x : S n => tan x) :=
  .induced (fun e => (e.base, e.vec.1)) inferInstance

lemma tan_continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → Pt fun x : S n => tan x} :
    Continuous f ↔ Continuous (fun z => (f z).base) ∧ Continuous fun z => (f z).vec.1 :=
  continuous_induced_rng.trans continuous_prodMk

/-- A family of subspaces that is `E_p` has frames. -/
lemma frames_of_eq {A : S n → Submodule ℝ (Fin (n + 1) → ℝ)} (h : A = fun x => fix (p n x)) (x : S n) :
    ∃ U : Set (S n), IsOpen U ∧ x ∈ U ∧ ∃ k,
      letI : TopologicalSpace (Pt fun x : S n => A x) :=
        .induced (fun e => (e.base, e.vec.1)) inferInstance
      Nonempty (Frame ℝ (fun x => A x) U k) := by
  subst h; exact exists_projFrame (p n) p_mul x

/-- The tangent bundle `TSⁿ = {(x, v) : v · x = 0}`. -/
def TS (n : ℕ) : VBundle.{0, 0} ℝ (S n) where
  Fib x := tan x
  top := tanTop
  cont_base := (tan_continuous_iff.1 continuous_id).1
  exists_frame := frames_of_eq tan_eq

/-- `TSⁿ = E_p`. -/
def isoP (n : ℕ) : Iso (TS n) (proj (p n) p_mul) where
  lin x := LinearEquiv.ofEq _ _ (congrFun tan_eq x)
  cont := proj_continuous_iff.2 (tan_continuous_iff.1 continuous_id)
  cont_symm := tan_continuous_iff.2 (proj_continuous_iff.1 continuous_id)

/-- The normal line: `(x, c) ↦ (x, c x)` is an isomorphism from `1` to `E_q`. -/
lemma normal (n : ℕ) :
    Isom (trivial ℝ (S n) 1) (proj (compl (p n)) (compl_mul p_mul)) := by
  have hq : ∀ x v, compl (p n) x *ᵥ v = (v ⬝ᵥ col x) • col x := fun x v => by
    rw [← q_apply]; change (1 - (1 - q x)) *ᵥ v = _; rw [sub_sub_cancel]
  let f : Hom (trivial ℝ (S n) 1) (proj (compl (p n)) (compl_mul p_mul)) :=
    { lin := fun x =>
        { toFun := fun c => ⟨c 0 • col x, by
            rw [mem_fix, hq, smul_dotProduct, col_dot]; simp⟩
          map_add' := fun c d => Subtype.ext (add_smul _ _ _)
          map_smul' := fun c d => Subtype.ext (mul_smul _ _ _) }
      cont := by
        have h := trivial_continuous_iff.1 (continuous_id (X := (trivial ℝ (S n) 1).Total))
        exact proj_continuous_iff.2 ⟨h.1,
          ((continuous_apply 0).comp h.2).smul (continuous_col.comp h.1)⟩ }
  refine isom_of_bijective f fun x => ⟨fun c d h => ?_, fun v => ?_⟩
  · have h1 : c 0 • col x = d 0 • col x := congrArg Subtype.val h
    have h2 := congrArg (· ⬝ᵥ col x) h1
    funext i
    rw [Subsingleton.elim i 0]
    simpa [smul_dotProduct, col_dot] using h2
  · exact ⟨fun _ => v.1 ⬝ᵥ col x, Subtype.ext ((hq x v.1).symm.trans v.2)⟩

/-- top.bundles.tangent.proof, step 1: `TSⁿ ⊕ 1 ≅ n + 1`. -/
theorem stable (n : ℕ) : Isom ((TS n).sum (trivial ℝ (S n) 1)) (trivial ℝ (S n) (n + 1)) :=
  (Isom.sum ⟨isoP n⟩ (normal n)).trans (sum_compl (p n) p_mul)

/-- top.bundles.tangent.proof, step 1: `TSⁿ` has the rank `n`. -/
theorem rank (n : ℕ) : (TS n).HasRank n := by
  obtain ⟨f⟩ := stable n
  intro x
  have h := (f.lin x).finrank_eq
  have h1 : Module.finrank ℝ (((TS n).sum (trivial ℝ (S n) 1)).Fib x) =
      Module.finrank ℝ ((TS n).Fib x) + Module.finrank ℝ (Fin 1 → ℝ) := Module.finrank_prod
  have h2 : Module.finrank ℝ ((trivial ℝ (S n) (n + 1)).Fib x) = n + 1 := Module.finrank_fin_fun ℝ
  rw [h1, h2, Module.finrank_fin_fun] at h
  omega

/-- top.bundles.tangent.proof, step 2: for an even `n` the bundle `TSⁿ` is not trivial. -/
theorem not_trivial (hn : 1 ≤ n) (even : Even n) : ¬ (TS n).IsTrivial := by
  rintro ⟨k, ⟨f⟩⟩
  have hS : Nonempty (S n) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hk : k = n := by
    obtain ⟨x⟩ := hS
    have h := (f.lin x).finrank_eq
    rw [rank n x] at h
    exact (h.trans (Module.finrank_fin_fun ℝ)).symm
  subst hk
  -- the field `v(x)` that is the image of the first basis vector
  let e₁ : Fin k → ℝ := Pi.single ⟨0, hn⟩ 1
  have he : e₁ ≠ 0 := by simp [e₁]
  let v : S k → EuclideanSpace ℝ (Fin (k + 1)) := fun x => WithLp.toLp 2 ((f.lin x).symm e₁).1
  have cv : Continuous v := by
    have h : Continuous fun x : S k => (⟨x, (f.lin x).symm e₁⟩ : (TS k).Total) :=
      f.cont_symm.comp (trivial_continuous_iff.2 ⟨continuous_id, continuous_const⟩ :
        Continuous fun x : S k => (⟨x, e₁⟩ : (trivial ℝ (S k) k).Total))
    exact (PiLp.continuous_toLp 2 _).comp (tan_continuous_iff.1 h).2
  have odd : Odd k := (Degree.HairyBallDegree.hairy_ball k hn).1 ⟨v, cv, fun x => ⟨?_, fun h => ?_⟩⟩
  · exact (Nat.not_even_iff_odd.2 odd) even
  · have h : ((f.lin x).symm e₁).1 ⬝ᵥ col x = 0 := ((f.lin x).symm e₁).2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa [v] using h
  · have h0 : ((f.lin x).symm e₁).1 = 0 := by simpa [v] using h
    exact he ((f.lin x).symm.map_eq_zero_iff.1 (Subtype.ext h0))

/-- top.bundles.tangent.proof. The tangent bundle `TSⁿ` is a bundle of rank `n`, its sum with a
trivial line is trivial, and for an even `n` it is not trivial. -/
theorem tangent (n : ℕ) (hn : 1 ≤ n) :
    ((TS n).HasRank n ∧ Isom ((TS n).sum (trivial ℝ (S n) 1)) (trivial ℝ (S n) (n + 1))) ∧
      (Even n → ¬ (TS n).IsTrivial) :=
  ⟨⟨rank n, stable n⟩, not_trivial hn⟩

end Arche.Lessons.VectorBundles.Tangent
