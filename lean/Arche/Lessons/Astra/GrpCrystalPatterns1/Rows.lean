import Arche.Lessons.Astra.GrpCrystalPatterns1.Linear
import Arche.Lessons.Astra.GrpCrystalPatterns1.Negative

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Rows
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Lattices Negative Arche.Lessons.Astra.GrpCrystalPatterns1.Positive Arche.Lessons.Astra.GrpCrystalPatterns1.Linear

variable {Γ Δ : Group2} {φ : Γ ≃* Δ} {b : Grid} {n : ℕ} {σ A : Orth} {x : ℂ} {g : Motion}

lemma row_crystal (r : Row) : IsCrystallographic r.group := full_crystal (data r)
lemma row_lattice (r : Row) : lattice r.group = L r.grid := full_lattice (data r)
lemma row_point (r : Row) : PointData r.group r.n := full_point (data r)
lemma rev_point (b : Grid) (n : ℕ) (σ : Orth) (x : ℂ) :
    σ ∈ pointGroup (Full b n σ x) := ⟨_,rev_mem b n σ x,lin_mirror _ _⟩
lemma rot_point (b : Grid) (n : ℕ) (σ : Orth) (x : ℂ) :
    R n ∈ pointGroup (Full b n σ x) := ⟨_,base_le b n σ x (rot_base b n),lin_ρ _⟩

lemma R_ne (h : 1 < n) : R n ≠ 1 := by
  intro e
  have a : orderOf (R n) = n := ζ_order (by omega)
  rw [e,orderOf_one] at a
  omega

lemma row_mixed (r : Row) : Mixed r.group :=
  ⟨⟨_,rev_point r.grid r.n r.reflect r.offset,(data r).neg⟩,
    ⟨_,rot_point r.grid r.n r.reflect r.offset,R_sign _,R_ne (by cases r <;> decide)⟩⟩

lemma short_pow (h : 0 < n) (m : A ∈ C n) : ∃ k : ℕ, k < n ∧ R n ^ k = A := by
  obtain ⟨k,rfl⟩ := as_pow h m
  refine ⟨k%n,Nat.mod_lt _ h,?_⟩
  have a : orderOf (R n) = n := ζ_order h.ne'
  simpa only [a] using pow_mod_orderOf (R n) k

lemma one_case (e : A ∈ C 1) : A = 1 := by
  obtain ⟨i,r,rfl⟩ := short_pow (by decide) e
  rw [R_one,one_pow]

lemma two_case (e : A ∈ C 2) : A = 1 ∨ A = R 2 := by
  obtain ⟨i,r,rfl⟩ := short_pow (by decide) e
  interval_cases i <;> simp

lemma rev_class (e : Admissible b n σ x) (m : g ∈ Full b n σ x) (s : dt (lin g) = -1) :
    lin g * σ ∈ C n ∧ Cong b (g 0) x := by
  apply ((full_iff e).mp m).resolve_left
  intro d
  linarith [pos_sign e.fits.pos d.1]

lemma only_κ (e : Admissible b 1 κ x) (m : g ∈ Full b 1 κ x) (s : dt (lin g) = -1) :
    lin g = κ := by
  have w := one_case (rev_class e m s).1
  apply mul_right_cancel (b := κ)
  exact w.trans (refl_sq κ_sign).symm

lemma axes (e : Admissible b 2 κ x) (m : A ∈ pointGroup (Full b 2 κ x)) (s : dt A = -1) :
    A = κ ∨ A = τ := by
  have w := two_case (neg_case (rev_point b 2 κ x) κ_sign (full_point e).1 m s)
  have f : A = A * κ * κ := by rw [mul_assoc,refl_sq κ_sign,mul_one]
  rw [f]; rcases w with r|r <;> rw [r]
  · simp
  · exact Or.inr rfl

lemma rev_τ (b : Grid) (x : ℂ) : τ ∈ pointGroup (Full b 2 κ x) :=
  mul_mem (rot_point b 2 κ x) (rev_point b 2 κ x)

lemma τ_offset (e : Admissible b 2 κ x) : mirrorLift τ x ∈ Full b 2 κ x := by
  apply (full_iff e).mpr
  right
  rw [lin_mirror,mirror_zero,τ,mul_assoc,refl_sq κ_sign,mul_one]
  exact ⟨Subgroup.mem_zpowers _,Cong.refl _ _⟩

lemma back (φ : Γ ≃* Δ) {B : Orth} (m : B ∈ pointGroup Δ) :
    ∃ g : Γ, lin (φ g : Motion) = B := by
  obtain ⟨b,v,rfl⟩ := m
  obtain ⟨g,w⟩ := φ.surjective ⟨b,v⟩
  exact ⟨g,by rw [w]⟩

lemma same_iff (E : Extension φ) (a b : Γ) :
    lin (φ a : Motion) = lin (φ b : Motion) ↔ lin (a : Motion) = lin (b : Motion) := by
  constructor
  · intro w
    ext x
    apply E.F.injective
    rw [E.acts,E.acts,w]
  · intro w
    ext x
    obtain ⟨y,rfl⟩ := E.F.surjective x
    rw [← E.acts,← E.acts,w]

end Arche.Lessons.Astra.GrpCrystalPatterns1.Rows
