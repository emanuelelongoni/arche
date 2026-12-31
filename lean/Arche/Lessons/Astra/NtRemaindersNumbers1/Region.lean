import Arche.Lessons.Astra.NtRemaindersNumbers1.Rows
import Arche.Lessons.Astra.NtRemaindersNumbers1.Positive

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Region
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
open Finset
open Arche.Lessons.Astra.NtRemaindersNumbers1 Arche.Lessons.Astra.NtRemaindersNumbers1.Rows


variable {P : Form} {g : Numbering}


def R (g : Numbering) (n : ℕ) := (Finset.range (n+1)).map g.symm.toEmbedding

theorem mem {z : Grid} {n : ℕ} : z ∈ R g n ↔ g z ≤ n := by
  simp only [R,Finset.mem_map,Finset.mem_range,Equiv.toEmbedding_apply]
  exact ⟨by rintro ⟨i,hi,rfl⟩; rw [g.apply_symm_apply]; omega,
    fun k => ⟨g z,by omega,g.symm_apply_apply _⟩⟩

theorem card (g : Numbering) (n : ℕ) : (R g n).card = n+1 := by
  rw [R,Finset.card_map, Finset.card_range]

theorem conv (h : Fits P g) (n y : ℕ) : Consecutive (row (R g n) y) := by
  intro x hx z hz w xw wz
  rcases xw.eq_or_lt with rfl|a
  · exact hx
  have xz := a.trans_le wz
  rw [mem_row, mem] at hx hz ⊢
  have h1 : P.val x y ≤ n := (h x y) ▸ (Nat.cast_le (α := ℝ)).mpr hx
  have h2 : P.val z y ≤ n := (h z y) ▸ (Nat.cast_le (α := ℝ)).mpr hz
  have aa := (Positive.positive h).a
  have l : 0 ≤ (w:ℝ)-x := sub_nonneg.mpr (by exact_mod_cast xw)
  have r : 0 ≤ (z:ℝ)-w := sub_nonneg.mpr (by exact_mod_cast wz)
  have d : 0 < (z:ℝ)-x := sub_pos.mpr (by exact_mod_cast xz)
  have e : ((z:ℝ)-x)*(P.val w y - n) =
      ((z:ℝ)-w)*(P.val x y-n)+((w:ℝ)-x)*(P.val z y-n) -
      P.a/2*((w:ℝ)-x)*((z:ℝ)-w)*((z:ℝ)-x) := by
    unfold Form.val Form.Q Form.L
    ring
  apply (Nat.cast_le (α := ℝ)).mp
  rw [h w y]
  apply le_of_not_gt
  intro bad
  have pos := mul_pos d (sub_pos.mpr bad)
  rw [e] at pos
  exact pos.not_ge (sub_nonpos.mpr (le_trans
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos r (sub_nonpos.mpr h1))
      (mul_nonpos_of_nonneg_of_nonpos l (sub_nonpos.mpr h2))) (by positivity)))

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem swap_card (g : Numbering) (n : ℕ) (u : Classes q) :
    (box (R ((Equiv.prodComm _ _).trans g) n) u.swap).card = (box (R g n) u).card := by
  have e : box (R ((Equiv.prodComm _ _).trans g) n) u.swap =
      (box (R g n) u).map (Equiv.prodComm _ _).toEmbedding := by
    ext z
    simp only [Rows.box, Finset.mem_filter,mem, Finset.mem_map, Equiv.toEmbedding_apply,
      Equiv.trans_apply,Equiv.prodComm_apply]
    constructor
    · rintro ⟨m,r⟩
      exact ⟨z.swap,⟨m,congrArg Prod.swap r⟩, rfl⟩
    · rintro ⟨w,⟨m,rfl⟩,rfl⟩
      exact ⟨m,rfl⟩
  rw [e,Finset.card_map]

theorem equal_shares (h : Fits P g) :
    ∃ C : ℕ, ∀ n t : ℕ, 1 ≤ t → n ≤ t^2 → ∀ u v : Classes q,
      (box (R g n) u).card ≤ (box (R g n) v).card + C*t := by
  obtain ⟨C,c⟩ := Positive.bound h
  refine ⟨2*(C+1),?_⟩
  intro n t ht hn u v
  have thin (z : Grid) (m : z ∈ R g n) : z.2 ≤ C*t :=
    le_trans (Nat.le_add_left _ _) (c t z.1 z.2 ht ((mem.mp m).trans hn))
  have thin' (z : Grid) (m : z ∈ R ((Equiv.prodComm _ _).trans g) n) :
      z.2 ≤ C*t := le_trans (Nat.le_add_right _ _)
        (c t z.2 z.1 ht ((mem.mp m).trans hn))
  have a := move_row thin (conv h n) u.1 v.1 u.2
  have b := move_row thin' (conv h.swap n) u.2 v.2 v.1
  have b' : (box (R g n) (v.1,u.2)).card ≤ (box (R g n) v).card + (C*t+1) := by
    rw [← swap_card g n (v.1,u.2),← swap_card g n v]
    exact b
  rw [mul_assoc, add_mul,one_mul]
  change (box (R g n) u).card ≤ (box (R g n) (v.1,u.2)).card + (C*t+1) at a
  omega
end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Region

