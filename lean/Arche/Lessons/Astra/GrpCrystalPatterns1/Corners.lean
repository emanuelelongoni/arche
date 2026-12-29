import Arche.Lessons.Astra.GrpCrystalPatterns1.Peaks
import Arche.Lessons.Astra.GrpCrystalPatterns1.Mirrors

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Corners
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Arche.Lessons.Astra.GrpCrystalPatterns1.Distribution Marks Bundles Point Rows Negative Flip Peaks Lattices Residues

variable {b : Grid} {n : ℕ} {σ : Orth} {x z y : ℂ}

lemma fixed_class (m : ∀ t ∈ L b, σ t ∈ L b) (p : Cong b z y) (a : Cong b (σ y) y) :
    Cong b (σ z) z := by
  have v := m _ p
  rw [map_sub] at v
  exact Cong.trans (Cong.trans v a) p.symm

lemma sq_fixed (w : Peak .square 2 z) : Cong .square (κ z) z := by
  rcases two_square w with p|p|p|p <;> apply fixed_class (kappa_mem _) p
  · simp [Cong]
  · norm_num [Cong]
  · rw [Cong,κ_apply,map_div₀,star_two,Complex.conj_I,
      show -Complex.I/2 - Complex.I/2 = -Complex.I by ring]
    exact neg_mem sqI
  · rw [Cong,κ_c,← neg_sub,minus]
    exact neg_mem sqI

lemma fourth_fixed (w : Peak .square 4 z) : Cong .square (κ z) z :=
  Cong.symm (Fours.kappa_peak w)

lemma third_fixed (w : Peak .hex 3 z) : Cong .hex (τ z) z := by
  have m : ∀ t ∈ L .hex, τ t ∈ L .hex := (data .p3m1).stable
  rcases three w with p|p|p <;> apply fixed_class m p
  · simp [Cong]
  · rw [Cong,τ_apply,third_conj,show -(1-h₃)-h₃ = -1 by ring]
    exact neg_mem he1
  · rw [Cong,map_neg,τ_apply,third_conj,show - -(1-h₃)- -h₃ = 1 by ring]
    exact he1

lemma no_shift (e : Admissible b n κ x) (t : x ∉ L b)
    (w : ∀ z, Peak b n z → Cong b (κ z) z) :
    (Classes (Full b n κ x) n True).ncard = 0 := by
  apply all_paired
  intro z _ h a
  have p := (at_top e).mp h
  have v := (on_peak e p).mp a
  have d := sub_mem (show x+κ z-z ∈ L b from v) (show κ z-z ∈ L b from w z p)
  apply t
  rwa [show x+κ z-z-(κ z-z) = x by abel] at d

lemma all_at (e : Admissible b n σ 0) (w : ∀ z, Peak b n z → Cong b (σ z) z) :
    (Classes (Full b n σ 0) n True).ncard = (orders n).count n := by
  have u := (all_fixed (n := n) (full_crystal e) (reversed e) (by
    intro z _ h
    have d := (at_top e).mp h
    rw [on_peak e d,zero_add]; exact w z d)).2
  exact u.trans (direct_orders (full_crystal e) (full_point e).1 e.fits.pos _)

lemma on_origin (e : Admissible b n σ 0) : On (Full b n σ 0) 0 :=
  (on_peak e (peak_zero _ _)).mpr (by simp [Cong])

lemma centred_fixed (w : Peak .centred 2 z) (v : Cong .centred (κ z) z) :
    Cong .centred z 0 ∨ Cong .centred z (1/2) := by
  rcases two_centred w with p|p|p|p
  · exact Or.inl p
  · have a := fixed_class (kappa_mem _) p.symm v
    rw [Cong,show κ (c/2) = d/2 by
      rw [κ_apply,map_div₀,star_two]; exact congrArg (· / 2) κ_c] at a
    apply False.elim
    apply half_not_ce
    rw [show (1:ℂ)/2 = (d/2-c/2)+c by linear_combination -(1/2:ℂ)*plus]
    exact add_mem a ce_c
  · have a := fixed_class (kappa_mem _) p.symm v
    rw [Cong,show κ (d/2) = c/2 by
      rw [κ_apply,map_div₀,star_two]; exact congrArg (· / 2) κ_d] at a
    apply False.elim
    apply half_not_ce
    rw [show (1:ℂ)/2 = (c/2-d/2)+d by linear_combination -(1/2:ℂ)*plus]
    exact add_mem a ce_d
  · exact Or.inr p

lemma cmm : (Classes Row.cmm.group 2 True).ncard = 2 := by
  have e := kappa_zero .twoCe
  have a := on_origin e
  have p : Peak .centred 2 (1/2) := by
    rw [Peak,R_two,show (1:ℂ)/2 - -(1/2) = 1 by ring]; exact ce1
  have v := (on_peak e p).mpr (by norm_num [Cong])
  have eq : Classes Row.cmm.group 2 True =
      {fold Row.cmm.group 0,fold Row.cmm.group (1/2)} := by
    ext q
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨z,_,h,u,rfl⟩
      have m := (at_top e).mp h
      have d := (on_peak e m).mp (u.mpr trivial)
      rw [zero_add] at d
      rcases centred_fixed m d with h|h
      · exact Or.inl ((same_place e (peak_zero _ _) a).mpr h).symm
      · exact Or.inr ((same_place e p v).mpr h).symm
    · rintro (rfl|rfl)
      · exact corner e (by decide) (peak_zero _ _) a
      · exact corner e (by decide) p v
  rw [eq]
  apply Set.ncard_pair
  intro t
  have m := (same_place e (peak_zero _ _) a).mp t
  exact half_not_ce (by simpa [Cong] using m)

lemma hex_fixed (w : Peak .hex 3 z) (v : Cong .hex (κ z) z) : Cong .hex z 0 := by
  have a := third_fixed w
  rw [Cong,τ_apply] at a
  have l := add_mem (show conj z - z ∈ L .hex from v) a
  rw [Cong,sub_zero,show z = 3*z+((conj z-z)+(-conj z-z)) by ring]
  exact add_mem (Reduce.triple w) l

lemma p31m : (Classes Row.p31m.group 3 True).ncard = 1 := by
  have e := kappa_zero .three
  have a := on_origin e
  have eq : Classes Row.p31m.group 3 True = {fold Row.p31m.group 0} := by
    ext q
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨z,_,h,u,rfl⟩
      have m := (at_top e).mp h
      have d := (on_peak e m).mp (u.mpr trivial)
      rw [zero_add] at d
      exact ((same_place e (peak_zero _ _) a).mpr (hex_fixed m d)).symm
    · rintro rfl; exact corner e (by decide) (peak_zero _ _) a
  rw [eq,Set.ncard_singleton]

end Arche.Lessons.Astra.GrpCrystalPatterns1.Corners
