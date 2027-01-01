import Mathlib
import Arche.Lessons.Next.N11Centres.TurningHalf
import Arche.Lessons.Next.N11Centres.Count

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate

/-!
Use the Euclidean plane and the crystallographic groups of the
Bieberbach certificate. Each row specifies an actual subgroup of motions.
-/

abbrev Orth := ℂ ≃ₗᵢ[ℝ] ℂ
abbrev Group2 := Subgroup Motion
abbrev Iso (Γ Δ : Group2) := Nonempty (Γ ≃* Δ)

def R (n : ℕ) : Orth := rotation (ζ n)
def C (n : ℕ) := Subgroup.zpowers (R n)
def ρ (n : ℕ) : Motion := mot (R n)
def κ := σ₀
def τ : Orth := R 2 * κ
def mirrorLift (σ : Orth) (x : ℂ) : Motion := tr x * mot σ
def ω : ℂ := ζ 3
def c : ℂ := 1/2 + 1/2 * Complex.I
def d : ℂ := 1/2 - 1/2 * Complex.I
def h₃ : ℂ := (2+ω)/3

inductive Grid | square | centred | hex
  deriving DecidableEq, Fintype

def P : Grid → ℂ
  | .centred => c
  | _ => 1

def Q : Grid → ℂ
  | .centred => d
  | .square => Complex.I
  | .hex => ω

def L (b : Grid) : AddSubgroup ℂ := (lc (P b) (Q b)).range

/-- A standard lattice with the indicated rotation symmetry. -/
inductive Fits : Grid → ℕ → Prop
  | plain (b : Grid) : Fits b 1
  | twoSq : Fits .square 2
  | twoCe : Fits .centred 2
  | three : Fits .hex 3
  | four : Fits .square 4
  | six : Fits .hex 6

def Base (b : Grid) (n : ℕ) : Group2 :=
  Subgroup.closure {tr (P b), tr (Q b), ρ n}

def Full (b : Grid) (n : ℕ) (σ : Orth) (x : ℂ) : Group2 :=
  Subgroup.closure {tr (P b), tr (Q b), ρ n, mirrorLift σ x}

def Cong (b : Grid) (x y : ℂ) := x-y ∈ L b
def Peak (b : Grid) (n : ℕ) (x : ℂ) := x - R n x ∈ L b

structure Admissible (b : Grid) (n : ℕ) (σ : Orth) (x : ℂ) : Prop where
  fits : Fits b n
  neg : dt σ = -1
  stable : ∀ v ∈ L b, σ v ∈ L b
  peak : Peak b n x
  square : x + σ x ∈ L b

inductive Row | pmm | pmg | pgg | cmm | p3m1 | p31m | p4m | p4g | p6m
  deriving DecidableEq, Fintype

def Row.n : Row → ℕ
  | .pmm | .pmg | .pgg | .cmm => 2
  | .p3m1 | .p31m => 3
  | .p4m | .p4g => 4
  | .p6m => 6

def Row.grid : Row → Grid
  | .cmm => .centred
  | .p3m1 | .p31m | .p6m => .hex
  | _ => .square

def Row.reflect : Row → Orth
  | .p3m1 => τ
  | _ => κ

def Row.offset : Row → ℂ
  | .pmg => 1/2
  | .pgg | .p4g => c
  | _ => 0

def Row.group (r : Row) := Full r.grid r.n r.reflect r.offset

def Mixed (Γ : Group2) : Prop :=
  (∃ σ ∈ pointGroup Γ, dt σ = -1) ∧ (∃ A ∈ pointGroup Γ, dt A = 1 ∧ A ≠ 1)

def PointData (Γ : Group2) (n : ℕ) : Prop :=
  pointGroup (half Γ) = C n ∧
  (∃ σ : Orth, dt σ = -1 ∧ pointGroup Γ = Subgroup.closure {R n, σ}) ∧
  Nat.card (pointGroup Γ) = 2*n

variable {Γ Δ Θ : Group2} {b : Grid} {n : ℕ} {σ : Orth} {x y z : ℂ}

lemma iso_refl (Γ : Group2) : Iso Γ Γ := ⟨MulEquiv.refl Γ⟩
lemma iso_symm (h : Iso Γ Δ) : Iso Δ Γ := h.map MulEquiv.symm
lemma iso_trans (h : Iso Γ Δ) (j : Iso Δ Θ) : Iso Γ Θ :=
  h.elim fun f => j.map f.trans

lemma Fits.allowed (u : Fits b n) : allowed n := by unfold Arche.Lessons.Reflections.Crystal.allowed; cases u <;> decide
lemma Fits.pos (u : Fits b n) : 0 < n := by cases u <;> decide

lemma R_apply (n : ℕ) (z : ℂ) : R n z = (ζ n : ℂ) * z := rfl
@[simp] lemma R_sign (n : ℕ) : dt (R n) = 1 := det_rotation _
@[simp] lemma R_one : R 1 = 1 := by ext z; rw [R_apply,ζ_one,one_mul]; rfl
@[simp] lemma R_two (z : ℂ) : R 2 z = -z := by rw [R_apply,ζ_two,neg_one_mul]
@[simp] lemma κ_apply (z : ℂ) : κ z = conj z := rfl
@[simp] lemma τ_apply (z : ℂ) : τ z = -conj z := by rw [τ,mul_app,R_two,κ_apply]
@[simp] lemma κ_sign : dt κ = -1 := dt_σ₀
@[simp] lemma τ_sign : dt τ = -1 := by rw [τ,dt_mul,R_sign,κ_sign,one_mul]
@[simp] lemma lin_ρ (n : ℕ) : lin (ρ n) = R n := lin_mot _
@[simp] lemma lin_mirror (σ : Orth) (x : ℂ) : lin (mirrorLift σ x) = σ := by
  rw [mirrorLift,map_mul,lin_tr,one_mul,lin_mot]
lemma mirror_apply (σ : Orth) (x z : ℂ) : mirrorLift σ x z = x + σ z := rfl
@[simp] lemma mirror_zero (σ : Orth) (x : ℂ) : mirrorLift σ x 0 = x := by
  rw [mirror_apply,map_zero,add_zero]
@[simp] lemma ρ_zero (n : ℕ) : ρ n 0 = 0 := mot_zero _

lemma eq_mirror (a : Motion) : a = mirrorLift (lin a) (a 0) :=
  motion_ext (by rw [lin_mirror]) (by rw [mirror_zero])

lemma tr_mul (v w : ℂ) : tr v * tr w = tr (v+w) := by ext; simp [add_assoc]
lemma tr_neg (v : ℂ) : tr (-v) = (tr v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [tr_mul,neg_add_cancel]
  ext; simp

lemma refl_form (p : dt σ = -1) : ∃ a : Circle, ∀ z, σ z = a * conj z := by
  rcases rot_or_refl σ with h|h
  · linarith [h.1]
  · exact h.2

lemma refl_sq (p : dt σ = -1) : σ * σ = 1 := by
  rw [← pow_two,← sq_of_reflection p]; exact pow_orderOf_eq_one _
lemma refl_self (p : dt σ = -1) (z : ℂ) : σ (σ z) = z := by
  rw [← mul_app,refl_sq p]; rfl
lemma refl_inv (p : dt σ = -1) : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (refl_sq p)

lemma mem_L : x ∈ L b ↔ ∃ v, lc (P b) (Q b) v = x := Iff.rfl
lemma comb (b : Grid) (i j : ℤ) : (i : ℂ)*P b + (j : ℂ)*Q b ∈ L b :=
  ⟨(i,j),rfl⟩
lemma mem_P (b : Grid) : P b ∈ L b := by simpa using comb b 1 0
lemma mem_Q (b : Grid) : Q b ∈ L b := by simpa using comb b 0 1

lemma Cong.refl (b : Grid) (z : ℂ) : Cong b z z := by simp [Cong]
lemma Cong.symm (e : Cong b x y) : Cong b y x := by
  unfold Cong; rw [← neg_sub]; exact neg_mem e
lemma Cong.trans (e : Cong b x y) (f : Cong b y z) : Cong b x z := by
  unfold Cong; rw [← sub_add_sub_cancel x y z]; exact add_mem e f
lemma Cong.shift (e : Cong b x y) (z : ℂ) : Cong b (x+z) (y+z) := by
  rwa [Cong,add_sub_add_right_eq_sub]

end Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
