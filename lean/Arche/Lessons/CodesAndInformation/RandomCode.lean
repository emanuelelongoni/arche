import Mathlib

namespace Arche.Lessons.CodesAndInformation.RandomCode
open Finset
noncomputable section

abbrev W (K : Type) (n : ℕ) := Fin n → K
variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n r : ℕ}

def ball (K : Type) [Field K] [DecidableEq K] [Fintype K] (n t : ℕ) :=
  univ.filter (fun x : W K n => hammingNorm x ≤ t)

lemma volume (K : Type) [Field K] [DecidableEq K] [Fintype K] (n t : ℕ) :
    #(ball K n t) ≤ ∑ i ∈ range (t+1), n.choose i * (Fintype.card K - 1)^i := by
  let extend (s : Finset (Fin n)) (a : s → {x : K // x ≠ 0}) : W K n :=
    fun j => if e : j ∈ s then (a ⟨j,e⟩).val else 0
  let layer (s : Finset (Fin n)) := univ.image (extend s)
  let shell (i : ℕ) := (univ.powersetCard i).biUnion layer
  have cover : ball K n t ⊆ (range (t+1)).biUnion shell := by
    intro x hx
    let s := univ.filter (fun j => x j ≠ 0)
    have hs : s.card ≤ t := (mem_filter.mp hx).2
    refine mem_biUnion.mpr ⟨s.card, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨s, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩, ?_⟩⟩
    refine mem_image.mpr ⟨fun j => ⟨x j.val,(mem_filter.mp j.property).2⟩,mem_univ _,?_⟩
    ext j
    by_cases h : x j = 0 <;> simp [extend,s,h]
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _s ∈ (univ : Finset (Fin n)).powersetCard i, (Fintype.card K - 1)^i := by
      apply sum_le_sum
      intro s hs
      apply card_image_le.trans
      simp [Fintype.card_subtype_compl,(mem_powersetCard.mp hs).2]
    _ = _ := by simp [card_powersetCard]
abbrev B (m : ℕ) := Fin m → ZMod 2
variable {k n : ℕ}

def coin (p : ℝ) (b : ZMod 2) := if b = 0 then 1-p else p
def noise (p : ℝ) (z : B n) := ∏ i, coin p (z i)

lemma norm (p : ℝ) (n : ℕ) : ∑ z : B n, noise p z = 1 := by
  have pair : ∑ b : ZMod 2, coin p b = 1 := by
    rw [show (univ : Finset (ZMod 2)) = {0,1} by decide, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp [coin]
  unfold noise
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : ZMod 2) => coin p b)]
  simp [pair]

lemma nn {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (z : B n) : 0 ≤ noise p z := by
  apply prod_nonneg
  intro i _
  unfold coin
  split <;> linarith

lemma size (n : ℕ) : Fintype.card (B n) = 2^n := by simp [B,ZMod.card]
abbrev Mat (k n : ℕ) := Fin k → B n
def enc (G : Mat k n) := Fintype.linearCombination (ZMod 2) G

open scoped Classical in
def ind (P : Prop) : ℝ := if P then 1 else 0

def fail (G : Mat k n) (t : ℕ) (u : B k) (z : B n) :=
  ¬ (∀ v, hammingNorm (enc G v - (enc G u + z)) ≤ t ↔ v = u)

def bad (G : Mat k n) (t : ℕ) (z : B n) :=
  t < hammingNorm z ∨ ∃ w : B k, w ≠ 0 ∧ hammingNorm (enc G w - z) ≤ t

lemma same (G : Mat k n) (t : ℕ) (u : B k) (z : B n) :
    fail G t u z ↔ bad G t z := by
  have neg : hammingNorm (-z) = hammingNorm z := by simp [hammingNorm]
  constructor
  · intro h
    by_contra hb
    unfold bad at hb
    push Not at hb
    apply h
    intro v
    constructor
    · intro hv
      by_contra e
      have hh := hb.2 (v-u) (sub_ne_zero.mpr e)
      rw [map_sub, sub_sub] at hh
      omega
    · rintro rfl
      simpa [neg] using hb.1
  · rintro (h|⟨w,hw,hh⟩) he
    · have a := (he u).mpr rfl
      simp [neg] at a
      omega
    have e := (he (w+u)).mp (by rw [map_add, add_comm (enc G u) z, add_sub_add_right_eq_sub]; exact hh)
    exact hw (by simpa using e)

lemma shift (G : Mat k n) (w : B k) (j : Fin k) (hj : w j = 1) (a : B n) :
    enc (G + Pi.single j a) w = enc G w + a := by
  simp only [enc, Fintype.linearCombination_apply, Pi.add_apply, smul_add, sum_add_distrib]
  congr 1
  rw [sum_eq_single j]
  · simp [hj]
  · intro i _ hi
    simp [hi]
  · simp

lemma uniform (w : B k) (hw : w ≠ 0) (z : B n) (f : B n → ℝ) :
    ∑ G : Mat k n, f (enc G w - z) =
      (Fintype.card (Mat k n) : ℝ) * (∑ a, f a) / 2^n := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  have one : w j = 1 := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hj
  have row (a : B n) : ∑ G : Mat k n, f (enc G w - z) =
      ∑ G : Mat k n, f (enc G w - z + a) := by
    symm
    apply Fintype.sum_equiv (Equiv.addRight (Pi.single j a))
    intro G
    simp [shift G w j one, sub_add_eq_add_sub]
  have H := sum_congr (s₁ := univ) rfl (fun a _ => row a)
  conv_rhs at H => rw [sum_comm]
  have hu (G : Mat k n) : (∑ a, f (enc G w - z + a)) = ∑ a, f a :=
    Fintype.sum_equiv (Equiv.addLeft (enc G w - z)) _ _ (by intros; rfl)
  simp_rw [hu] at H
  simp only [sum_const,card_univ,nsmul_eq_mul,size,Nat.cast_pow,Nat.cast_ofNat] at H
  exact (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; exact H)

def term (k n t : ℕ) := (2:ℝ)^k / 2^n * ∑ i ∈ range (t+1), (n.choose i : ℝ)

lemma unionBound (k t : ℕ) (z : B n) :
    (∑ G : Mat k n, ind (bad G t z)) ≤
      (Fintype.card (Mat k n) : ℝ) * (ind (t < hammingNorm z) + term k n t) := by
  let f (a : B n) := ind (hammingNorm a ≤ t)
  let S := (univ : Finset (B k)).erase 0
  have pos (a : B n) : 0 ≤ f a := by unfold f ind; split <;> norm_num
  have point (G : Mat k n) : ind (bad G t z) ≤ ind (t < hammingNorm z) +
      ∑ w ∈ S, f (enc G w - z) := by
    have h := sum_nonneg (s := S) (fun w _ => pos (enc G w - z))
    by_cases e : t < hammingNorm z
    · simpa [ind,bad,e] using h
    by_cases b : bad G t z
    · obtain ⟨w,hw,hh⟩ := Or.resolve_left b e
      have a := single_le_sum (f := fun w => f (enc G w - z)) (fun w _ => pos _)
        (show w ∈ S by simp [S,hw])
      simpa [ind,b,e,f,hh] using a
    · simpa [ind,b,e] using h
  apply (sum_le_sum (s := univ) (fun G _ => point G)).trans
  rw [sum_add_distrib, sum_const, card_univ,nsmul_eq_mul,mul_add,sum_comm]
  apply add_le_add_right
  have vol : (∑ a, f a) ≤ ∑ i ∈ range (t+1), (n.choose i : ℝ) := by
    have v := volume (ZMod 2) n t
    simp [ZMod.card] at v
    have he : (∑ a, f a) = (#(ball (ZMod 2) n t) : ℝ) := by
      simp [ball,f,ind,B,W,card_filter,-sum_boole]
      apply sum_congr rfl
      intro a _
      by_cases ha : hammingNorm a ≤ t <;> simp [ha]
    rw [he]
    exact_mod_cast v
  calc
    _ = ∑ _w ∈ S, (Fintype.card (Mat k n) : ℝ) * (∑ a, f a) / 2^n :=
      sum_congr rfl fun w hw => uniform w (mem_erase.mp hw).1 z f
    _ ≤ (2:ℝ)^k * ((Fintype.card (Mat k n) : ℝ) *
        (∑ i ∈ range (t+1), (n.choose i : ℝ)) / 2^n) := by
      rw [sum_const,nsmul_eq_mul]
      have h : S.card ≤ 2^k := (card_le_univ _).trans (size k).le
      have hf : 0 ≤ ∑ a, f a := sum_nonneg fun a _ => pos a
      gcongr
      exact_mod_cast h
    _ = _ := by unfold term; ring

/-- prob.codes.random-code.proof. A single matrix works for every input. -/
theorem certify (k n t : ℕ) (_hk : 1 ≤ k) (_hn : 1 ≤ n) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ∃ G : Mat k n, ∀ u, (∑ z, noise p z * ind (fail G t u z)) ≤
      (∑ z : B n, noise p z * ind (t < hammingNorm z)) + term k n t := by
  let err (G : Mat k n) := ∑ z, noise p z * ind (bad G t z)
  let bound := (∑ z : B n, noise p z * ind (t < hammingNorm z)) + term k n t
  have mean : ∑ G, err G ≤ ∑ _ : Mat k n, bound := by
    unfold err
    rw [sum_comm]
    calc
      _ ≤ ∑ z : B n, noise p z * ((Fintype.card (Mat k n) : ℝ) *
          (ind (t < hammingNorm z) + term k n t)) := by
        apply sum_le_sum
        intro z _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (unionBound k t z) (nn hp hq _)
      _ = _ := by
        simp_rw [← mul_assoc, mul_comm (noise p _) (Fintype.card (Mat k n) : ℝ), mul_assoc]
        rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, norm, one_mul]
        rfl
  obtain ⟨G,_,h⟩ := exists_le_of_sum_le univ_nonempty mean
  exact ⟨G,fun u => by simp_rw [same]; exact h⟩
end
end Arche.Lessons.CodesAndInformation.RandomCode
