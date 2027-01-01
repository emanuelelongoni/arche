import Arche.Lessons.Astra.GrpCrystalPatterns1.Lattices
import Arche.Lessons.Astra.GrpCrystalPatterns1.Point

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Positive
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Lattices

variable {b : Grid} {n : ℕ} {u v w : ℂ} {g : Motion} {A : Orth}

lemma stable (f : Fits b n) (a : A ∈ C n) {v : ℂ} (e : v ∈ L b) : A v ∈ L b := by
  obtain ⟨k,rfl⟩ := as_pow f.pos a
  clear a
  induction k with
  | zero => rw [pow_zero]; exact e
  | succ k ih => rw [pow_succ',mul_app]; exact R_mem f _ ih

lemma peak (f : Fits b n) (a : A ∈ C n) (h : Peak b n v) : v - A v ∈ L b := by
  obtain ⟨k,rfl⟩ := as_pow f.pos a
  clear a
  induction k with
  | zero => rw [pow_zero]; change v-v ∈ L b; simp
  | succ k ih =>
    rw [pow_succ',mul_app,← sub_add_sub_cancel v (R n v),← map_sub]
    exact add_mem h (R_mem f _ ih)

def plusGroup (f : Fits b n) : Group2 where
  carrier := {g | lin g ∈ C n ∧ g 0 ∈ L b}
  one_mem' := ⟨by rw [map_one]; exact one_mem _,(L b).zero_mem⟩
  mul_mem' {g h} ug uh := by
    refine ⟨by rw [map_mul]; exact mul_mem ug.1 uh.1,?_⟩
    rw [mul_zero']
    exact add_mem ug.2 (stable f ug.1 uh.2)
  inv_mem' {g} ug := by
    refine ⟨by rw [map_inv]; exact inv_mem ug.1,?_⟩
    rw [inv_zero']
    exact neg_mem (stable f (inv_mem ug.1) ug.2)

lemma shifts {Γ : Group2} (p : tr (P b) ∈ Γ) (q : tr (Q b) ∈ Γ) (z : ℂ) (e : z ∈ L b) :
    tr z ∈ Γ := by
  obtain ⟨v,rfl⟩ := mem_L.mp e
  rw [lc_apply,← zsmul_eq_mul,← zsmul_eq_mul]
  exact add_mem ((lattice Γ).zsmul_mem (mem_lattice.mpr p) _)
    ((lattice Γ).zsmul_mem (mem_lattice.mpr q) _)

lemma tr_base {z : ℂ} (e : z ∈ L b) (n : ℕ) : tr z ∈ Base b n :=
  shifts (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) z e

lemma rot_base (b : Grid) (n : ℕ) : ρ n ∈ Base b n := Subgroup.subset_closure (by simp)

lemma mot_base (f : Fits b n) (h : A ∈ C n) : mot A ∈ Base b n := by
  obtain ⟨k,rfl⟩ := as_pow f.pos h
  rw [← mot_pow]; exact pow_mem (rot_base b n) k

theorem base_iff (f : Fits b n) : g ∈ Base b n ↔ lin g ∈ C n ∧ g 0 ∈ L b := by
  constructor
  · have sub : Base b n ≤ plusGroup f := by
      rw [Base,Subgroup.closure_le]
      intro h e
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
      change lin h ∈ C n ∧ h 0 ∈ L b
      rcases e with rfl|rfl|rfl
      · simpa using mem_P b
      · simpa using mem_Q b
      · rw [lin_ρ,ρ_zero]; exact ⟨Subgroup.mem_zpowers _,zero_mem _⟩
    exact fun e => sub e
  · rintro ⟨a,l⟩
    rw [eq_mirror g]
    exact mul_mem (tr_base l _) (mot_base f a)

lemma base_sign (f : Fits b n) (e : g ∈ Base b n) : sgn g = 1 :=
  pos_sign f.pos ((base_iff f).mp e).1

lemma base_lattice (f : Fits b n) : lattice (Base b n) = L b := by
  ext z; simp [mem_lattice,base_iff f]

lemma base_point (f : Fits b n) : pointGroup (Base b n) = C n := by
  ext A; constructor
  · rintro ⟨g,e,rfl⟩; exact ((base_iff f).mp e).1
  · intro h; exact ⟨mot A,mot_base f h,lin_mot _⟩

lemma discrete {Γ : Group2} (sub : ∀ g ∈ Γ, lin g ∈ C n)
    (l : ∀ g ∈ Γ, g 0 ∈ L b) (p : 0 < n) (r : ℝ) :
    {g | g ∈ Γ ∧ ‖g 0‖ ≤ r}.Finite := by
  have : Finite (C n) := Nat.finite_of_card_ne_zero (by rw [size p.ne']; exact p.ne')
  have finite := ((Set.toFinite (C n : Set Orth)).prod (lc_finite (nondegenerate b) r)).image
    (fun z => mirrorLift z.1 (lc (P b) (Q b) z.2))
  refine finite.subset ?_
  rintro g ⟨u,v⟩
  obtain ⟨z,eq⟩ := mem_L.mp (l g u)
  exact ⟨(lin g,z),⟨sub g u,by change ‖lc _ _ z‖ ≤ r; rwa [eq]⟩,by
    simp only [eq,← eq_mirror]⟩

theorem base_crystal (f : Fits b n) : IsCrystallographic (Base b n) := by
  refine ⟨discrete (fun _ e => ((base_iff f).mp e).1)
    (fun _ e => ((base_iff f).mp e).2) f.pos,‖P b‖+‖Q b‖,fun z => ?_⟩
  obtain ⟨v,hv⟩ := lc_cover (nondegenerate b) z
  exact ⟨tr (lc (P b) (Q b) v),tr_base (mem_L.mpr ⟨v,rfl⟩) n,by simpa using hv⟩

lemma base_le (b : Grid) (n : ℕ) (σ : Orth) (x : ℂ) : Base b n ≤ Full b n σ x := by
  rw [Base,Subgroup.closure_le]
  exact fun g e => Subgroup.subset_closure (by simp at e ⊢; tauto)

lemma rev_mem (b : Grid) (n : ℕ) (σ : Orth) (x : ℂ) :
    mirrorLift σ x ∈ Full b n σ x := Subgroup.subset_closure (by simp)

end Arche.Lessons.Astra.GrpCrystalPatterns1.Positive
