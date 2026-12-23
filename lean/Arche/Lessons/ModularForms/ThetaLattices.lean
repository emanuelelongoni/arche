import Mathlib
import Arche.Lessons.ModularForms.ThetaInversion
import Arche.Lessons.ModularForms.Generators

set_option linter.unusedSectionVars false

namespace Arche.Lessons.ModularForms.ThetaLattices
open Matrix Complex Filter Topology
open scoped Real
open Poisson (Q r)
open HalfPlane (HP)
open ThetaInversion
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The number `r_L(m)` of the vectors with `|x|² = 2m`. -/
def number (L : Set (ι → ℝ)) (m : ℕ) : ℕ := {x ∈ L | x ⬝ᵥ x = 2 * (m : ℝ)}.ncard

/-- nt.modforms.theta-lattices.proof, step 4: the expansion of the theta series in `q`. -/
theorem expansion (h : EvenUnimodular A) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m : ℕ => (number (lattice A) m : ℂ) * cexp (2*π*I*z)^m) (Θ (lattice A) z) := by
  have ex (x : lattice A) : ∃ m : ℕ, x.val ⬝ᵥ x.val = 2 * (m : ℝ) := by
    obtain ⟨m,hm⟩ := h.even x x.property
    have : 0 ≤ x.val ⬝ᵥ x.val := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have p : (0:ℝ) ≤ m := by linarith
    refine ⟨m.toNat, ?_⟩
    rw [hm]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast p)).symm
  choose N hN using ex
  have f := (summable_theta h.det hz).hasSum.tsum_fiberwise N
  suffices e : (fun m : ℕ => (number (lattice A) m : ℂ) * cexp (2*π*I*z)^m) = _ by
    rw [e]; exact f
  funext m
  have t (b : N ⁻¹' {m}) : cexp (π * I * z * (b.val.val ⬝ᵥ b.val.val : ℝ)) = cexp (2*π*I*z)^m := by
    have hb : N b.val = m := b.property
    rw [hN, hb, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have s : {x ∈ lattice A | x ⬝ᵥ x = 2 * (m : ℝ)} = Subtype.val '' (N ⁻¹' {m}) := by
    ext x
    constructor
    · rintro ⟨hx,e⟩
      refine ⟨⟨x,hx⟩, ?_, rfl⟩
      have := hN ⟨x,hx⟩
      dsimp only at this
      rw [e] at this
      exact_mod_cast (mul_left_cancel₀ two_ne_zero this).symm
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property, by rw [hN x, show N x = m from hx]⟩
  rw [tsum_congr t, tsum_const, nsmul_eq_mul, number, s,
    Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_coe_set_eq] 

/-- Only the vector `0` has the length `0`. -/
lemma number_zero (L : Set (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ L) : number L 0 = 1 := by
  have : {x ∈ L | x ⬝ᵥ x = 2 * ((0:ℕ) : ℝ)} = {0} := by
    ext x
    simp only [Nat.cast_zero, mul_zero, dotProduct_self_eq_zero, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
  rw [number, this, Set.ncard_singleton]

lemma zero_mem : (0 : ι → ℝ) ∈ lattice A := ⟨0, by
  have : (castZ ∘ (0 : ι → ℤ)) = 0 := by ext; simp
  dsimp only
  rw [this, mulVec_zero]⟩

open UpperHalfPlane hiding I
open ModularGroup ModularForm
open scoped MatrixGroups

variable (A) in
/-- The theta series on the upper half-plane. -/
def f (z : ℍ) : ℂ := Θ (lattice A) z

lemma expansionH (h : EvenUnimodular A) (z : ℍ) :
    HasSum (fun m : ℕ => (number (lattice A) m : ℂ) • Function.Periodic.qParam 1 z ^ m) (f A z) := by
  simpa [Function.Periodic.qParam] using! expansion h z.im_pos

/-- The series begins with `1`. -/
lemma limit (h : EvenUnimodular A) : Tendsto (f A) atImInfty (𝓝 1) := by
  have := tendsto_atImInfty_of_hasSum_qExpansion one_pos (expansionH h)
  simpa [number_zero _ zero_mem] using this

lemma fT (h : EvenUnimodular A) (z : ℍ) : f A (T • z) = f A z := by
  rw [f, modular_T_smul, coe_vadd, add_comm]
  exact_mod_cast translation h (z : ℂ)

lemma fS (h : EvenUnimodular A) {k : ℕ} (hk : Fintype.card ι = 2*k) (z : ℍ) :
    f A (S • z) = (z/I)^k * f A z := by
  have := inversion h z.im_pos
  rw [hk, show ((2*k : ℕ) : ℂ)/2 = (k:ℕ) by push_cast; ring, cpow_natCast] at this
  rw [f, modular_S_smul, f, ← this]
  congr 1
  simp [neg_div, inv_neg]

/-- nt.modforms.theta-lattices.proof, step 4: the dimension is not `4` modulo `8`. Else the
two generators act by `f|S = -f` and `f|T = f`, and `(ST)³ = -1`. -/
lemma notFour (h : EvenUnimodular A) : Fintype.card ι % 8 ≠ 4 := by
  intro e
  obtain ⟨j,hj⟩ : ∃ j, Fintype.card ι = 2*(4*j+2) := ⟨Fintype.card ι / 8, by omega⟩
  let k : ℤ := (4*j+2 : ℕ)
  have ik : (I:ℂ)^(4*j+2) = -1 := by rw [pow_add, pow_mul, I_pow_four, one_pow, one_mul, I_sq]
  have s : f A ∣[k] S = -f A := by
    funext z
    rw [SL_slash_apply, denom_S, fS h hj, div_pow, ik, _root_.zpow_neg, zpow_natCast]
    have := pow_ne_zero (4*j+2) z.ne_zero
    simp only [Pi.neg_apply]
    field_simp
  have t : f A ∣[k] T = f A := by
    funext z
    rw [SL_slash_apply, fT h]
    simp [denom_apply]
  have st : f A ∣[k] (S*T) = -f A := by rw [SlashAction.slash_mul, s, SlashAction.neg_slash, t]
  have cube : f A ∣[k] ((S*T)^3) = -f A := by
    generalize S*T = g at st
    rw [pow_succ, pow_two, SlashAction.slash_mul, SlashAction.slash_mul, st, SlashAction.neg_slash,
      st, neg_neg, st]
  have rel : (S*T)^3 = (-1 : SL(2, ℤ)) := by decide
  have one : f A ∣[k] (-1 : SL(2, ℤ)) = f A := by
    funext z
    rw [SL_slash_apply, SL_neg_smul, one_smul]
    have : Even k := ⟨2*j+1, by simp only [k]; push_cast; ring⟩
    simp [denom, Matrix.SpecialLinearGroup.toGL, this.neg_one_zpow]
  have zero : f A = 0 := by
    rw [rel, one] at cube
    funext z
    have := congrFun cube z
    simp only [Pi.neg_apply] at this
    change f A z = 0
    linear_combination this/2
  have l := limit h
  rw [zero] at l
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds l)

/-- The matrix of `L ⊕ L`. -/
def double (A : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks A 0 0 A

/-- The lattice `L ⊕ L` has the same properties. -/
lemma double_good (h : EvenUnimodular A) : EvenUnimodular (double A) := by
  have mem {x} (hx : x ∈ lattice (double A)) :
      ∃ u ∈ lattice A, ∃ v ∈ lattice A, x = Sum.elim u v := by
    obtain ⟨m,rfl⟩ := hx
    refine ⟨_, ⟨m ∘ Sum.inl, rfl⟩, _, ⟨m ∘ Sum.inr, rfl⟩, ?_⟩
    dsimp only
    rw [double, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  refine ⟨?_, fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [double, det_fromBlocks_zero₂₁, abs_mul, h.det, one_mul]
  · obtain ⟨u,hu,v,hv,rfl⟩ := mem hx
    obtain ⟨u',hu',v',hv',rfl⟩ := mem hy
    obtain ⟨a,ha⟩ := h.int _ hu _ hu'
    obtain ⟨b,hb⟩ := h.int _ hv _ hv'
    exact ⟨a+b, by rw [sumElim_dotProduct_sumElim, ← ha, ← hb]; push_cast; rfl⟩
  · obtain ⟨u,hu,v,hv,rfl⟩ := mem hx
    obtain ⟨a,ha⟩ := h.even _ hu
    obtain ⟨b,hb⟩ := h.even _ hv
    exact ⟨a+b, by rw [sumElim_dotProduct_sumElim, ha, hb]; push_cast; ring⟩

/-- nt.modforms.theta-lattices.proof, step 4: `8 ∣ n`. -/
theorem eight (h : EvenUnimodular A) : 8 ∣ Fintype.card ι := by
  have a := notFour h
  have b := notFour (double_good h)
  have c := notFour (double_good (double_good h))
  simp only [Fintype.card_sum] at b c
  omega

/-- nt.modforms.theta-lattices.proof. An even unimodular lattice `L = A ℤⁿ` has a dimension
divisible by `8`; the numbers `r_L(m)` count finite sets; and the theta series, which converges
absolutely, is a modular form of weight `n/2` with the expansion `∑ r_L(m) q^m`. -/
theorem thetaLattices {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : EvenUnimodular A) :
    8 ∣ n ∧ (∀ m : ℕ, {x ∈ lattice A | x ⬝ᵥ x = 2 * (m : ℝ)}.Finite) ∧
    ∃ F : ModularForm 𝒮ℒ (n/2 : ℕ), ∀ z : ℍ,
      HasSum (fun x : lattice A => cexp (π * I * z * (x.val ⬝ᵥ x.val : ℝ))) (F z) ∧
      HasSum (fun m : ℕ => (number (lattice A) m : ℂ) * cexp (2*π*I*z)^m) (F z) := by
  have e : 8 ∣ n := by simpa using eight h
  refine ⟨e, finite_shell A h.det h.int, ?_⟩
  obtain ⟨j,hj⟩ := e
  have hk : n/2 = 4*j := by omega
  have sl : ∀ g : SL(2, ℤ), f A ∣[((n/2 : ℕ) : ℤ)] g = f A := by
    refine (Generators.test _ _).mpr ⟨fT h, fun z => ?_⟩
    rw [fS h (k := 4*j) (by rw [Fintype.card_fin]; omega), hk, div_pow, pow_mul I, I_pow_four,
      one_pow, div_one, zpow_natCast]
  let F : ModularForm 𝒮ℒ (n/2 : ℕ) :=
    { toFun := f A
      slash_action_eq' := fun _ ⟨g, hg⟩ => hg ▸ sl g
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        refine (holo h.det).congr fun z hz => ?_
        simp [f, ofComplex_apply_of_im_pos hz]
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro g _
        rw [sl g]
        exact (limit h).isBigO_one ℝ }
  exact ⟨F, fun z => ⟨(summable_theta h.det z.im_pos).hasSum, expansion h z.im_pos⟩⟩

end
end Arche.Lessons.ModularForms.ThetaLattices
