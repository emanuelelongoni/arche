import Arche.Lessons.Sumsets.Kneser
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Integers with very few sums

`nt.sumsets.freiman-small.proof`: reduce modulo the largest element, and count the residues with
Kneser's theorem.
-/

open scoped Pointwise
open Finset
open Arche.Lessons.Sumsets.Kneser

namespace Arche.Lessons.Sumsets.FreimanSmall

/-- Two finite nonempty sets of integers have at least `|S| + |T| - 1` sums: the sums `s₁ + t` and
`s + t_q` are different except for `s₁ + t_q`. -/
lemma sums (S T : Finset ℤ) (hS : S.Nonempty) (hT : T.Nonempty) : #S + #T ≤ #(S + T) + 1 := by
  let P := T.image fun t => S.min' hS + t
  let Q := S.image fun s => s + T.max' hT
  have hP : #P = #T := card_image_of_injective _ (add_right_injective _)
  have hQ : #Q = #S := card_image_of_injective _ (add_left_injective _)
  have hsub : P ∪ Q ⊆ S + T := by
    refine union_subset (image_subset_iff.2 fun t ht => ?_) (image_subset_iff.2 fun s hs => ?_)
    · exact add_mem_add (S.min'_mem hS) ht
    · exact add_mem_add hs (T.max'_mem hT)
  have hint : #(P ∩ Q) ≤ 1 := by
    refine card_le_one.2 ?_
    have : ∀ x ∈ P ∩ Q, x = S.min' hS + T.max' hT := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_inter.1 hx
      obtain ⟨t, ht, rfl⟩ := mem_image.1 h1
      obtain ⟨s, hs, h⟩ := mem_image.1 h2
      have := S.min'_le s hs
      have := T.le_max' t ht
      omega
    intro x hx y hy
    rw [this x hx, this y hy]
  have := card_union_add_card_inter P Q
  have := card_le_card hsub
  omega

/-! ### Step 2 -/

section Residues

variable {m : ℕ} {A : Finset ℤ}

/-- The residues of the elements of `A`. -/
abbrev res (m : ℕ) (A : Finset ℤ) : Finset (ZMod m) := A.image (Int.cast : ℤ → ZMod m)

lemma res_add : res m (A + A) = res m A + res m A :=
  Finset.image_add (Int.castAddHom (ZMod m))

/-- Only `0` and `m` have the same residue. -/
lemma cast_eq (hA : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m) {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A)
    (h : (x : ZMod m) = y) (hxy : x < y) : x = 0 ∧ y = m := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).1 h
  have h1 := hA x hx
  have h2 := hA y hy
  have : 0 < c := by
    by_contra hneg
    nlinarith
  have : c < 2 := by
    by_contra hneg
    nlinarith
  obtain rfl : c = 1 := by omega
  constructor <;> omega

/-- The elements of `A` in a set of residues that contains `0` or not. -/
lemma card_filter_res (hm : 0 < m) (hA : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m) (h0 : 0 ∈ A) (h1 : (m : ℤ) ∈ A)
    (p : ZMod m → Prop) [DecidablePred p] :
    #(A.filter fun x : ℤ => p x) = #((res m A).filter p) + if p 0 then 1 else 0 := by
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod m) (A.erase m) := by
    intro x hx y hy h
    simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hx hy
    rcases lt_trichotomy x y with hl | hl | hl
    · exact absurd (cast_eq hA hx.1 hy.1 h hl).2 hy.2
    · exact hl
    · exact absurd (cast_eq hA hy.1 hx.1 h.symm hl).2 hx.2
  have himg : res m A = (A.erase m).image (Int.cast : ℤ → ZMod m) := by
    refine Subset.antisymm (fun y hy => ?_) (image_subset_image (erase_subset _ _))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    by_cases hxm : x = m
    · refine mem_image.2 ⟨0, mem_erase.2 ⟨by omega, h0⟩, by simp [hxm]⟩
    · exact mem_image_of_mem _ (mem_erase.2 ⟨hxm, hx⟩)
  have hf : #((res m A).filter p) = #((A.erase (m : ℤ)).filter fun x : ℤ => p x) := by
    rw [himg, filter_image, card_image_of_injOn]
    exact hinj.mono (coe_subset.2 (filter_subset _ _))
  rw [hf, filter_erase]
  by_cases hp : p 0
  · have hmem : (m : ℤ) ∈ A.filter fun x : ℤ => p x := mem_filter.2 ⟨h1, by simpa using hp⟩
    rw [ite_eq_left hp, card_erase_add_one hmem]
  · rw [ite_eq_right hp, erase_eq_of_notMem]; · rfl
    simp [hp]

lemma card_res (hm : 0 < m) (hA : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m) (h0 : 0 ∈ A) (h1 : (m : ℤ) ∈ A) :
    #A = #(res m A) + 1 := by
  simpa using card_filter_res hm hA h0 h1 (fun _ => True)

/-- Step 2. The sums are at least `|A|` more than their residues. -/
lemma sums_residues (hm : 0 < m) (hA : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m) (h0 : 0 ∈ A) (h1 : (m : ℤ) ∈ A) :
    #(res m A + res m A) + #A ≤ #(A + A) := by
  have z0 : (0 : ZMod m) ∈ res m A := mem_image.2 ⟨0, h0, by simp⟩
  have hsub : res m A ⊆ res m A + res m A := fun y hy => mem_add.2 ⟨y, hy, 0, z0, add_zero y⟩
  have hfib : ∀ r ∈ res m A + res m A,
      1 + (if r ∈ res m A then 1 else 0) + (if r = 0 then 1 else 0)
        ≤ #((A + A).filter fun x : ℤ => (x : ZMod m) = r) := by
    intro r hr
    by_cases hr0 : r = 0
    · -- the elements `0, m, 2m`
      subst hr0
      rw [ite_eq_left z0, ite_eq_left rfl]
      have h3 : #({0, (m : ℤ), (m : ℤ) + m} : Finset ℤ) = 3 := by
        rw [card_eq_three]; refine ⟨0, m, m + m, ?_, ?_, ?_, rfl⟩ <;> omega
      rw [show 1 + 1 + 1 = 3 from rfl, ← h3]
      refine card_le_card fun x hx => ?_
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_filter.2 ⟨mem_add.2 ⟨0, h0, 0, h0, rfl⟩, by simp⟩
      · exact mem_filter.2 ⟨mem_add.2 ⟨0, h0, m, h1, by simp⟩, by simp⟩
      · exact mem_filter.2 ⟨mem_add.2 ⟨m, h1, m, h1, rfl⟩, by simp⟩
    · rw [ite_eq_right hr0]
      by_cases hrB : r ∈ res m A
      · -- the elements `a` and `m + a`
        rw [ite_eq_left hrB]
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hrB
        have h2 : #({a, (m : ℤ) + a} : Finset ℤ) = 2 := card_pair (by omega)
        rw [add_zero, one_add_one_eq_two, ← h2]
        refine card_le_card fun x hx => ?_
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.2 ⟨mem_add.2 ⟨0, h0, x, ha, by simp⟩, rfl⟩
        · exact mem_filter.2 ⟨mem_add.2 ⟨m, h1, a, ha, rfl⟩, by simp⟩
      · rw [ite_eq_right hrB]
        rw [← res_add] at hr
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hr
        exact card_pos.2 ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩
  have hsum := sum_le_sum hfib
  rw [← res_add, ← card_eq_sum_card_image, res_add, sum_add_distrib, sum_add_distrib,
    sum_ite_mem, inter_eq_right.2 hsub, sum_ite_eq' , ite_eq_left (hsub z0)] at hsum
  have := card_res hm hA h0 h1
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  omega

end Residues

/-! ### Step 4 -/

/-- The counting of the pairs `(i, j)` in step 4, for a finite set `K` in a group `Q`, a set `R` of
`|K| - 1` elements of `K + K` outside `K`, and a weight `e ≥ 0`. A weight `e c` with `c ≠ 0` occurs
at most `|K|` times. -/
lemma weights {Q : Type*} [AddCommGroup Q] [DecidableEq Q] (K R : Finset Q) (f g : Q → Q)
    (hR : #R + 1 = #K) (hf : ∀ r ∈ R, f r ∈ K.erase 0) (hg : ∀ r ∈ R, g r ∈ K.erase 0)
    (hfg : ∀ r ∈ R, f r + g r = r) (e : Q → ℤ) (he : ∀ c ∈ K, 0 ≤ e c) :
    ∑ r ∈ R, (e (f r) + e (g r)) ≤ #K * ∑ c ∈ K.erase 0, e c := by
  have swap : ∀ f : Q → Q, (∀ r ∈ R, f r ∈ K.erase 0) →
      ∑ r ∈ R, e (f r) = ∑ c ∈ K.erase 0, (#(R.filter fun r => f r = c) : ℤ) * e c := by
    intro f hf
    rw [← sum_fiberwise_of_maps_to hf]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_congr rfl (fun r hr => by rw [(mem_filter.1 hr).2] : ∀ r ∈ R.filter (fun r => f r = c),
      e (f r) = e c)]
    simp
  rw [sum_add_distrib, swap f hf, swap g hg, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun c hc => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (he c (mem_of_mem_erase hc))
  have hun : #((R.filter fun r => f r = c) ∪ R.filter fun r => g r = c) ≤ #(R) := card_le_card
    (union_subset (filter_subset _ _) (filter_subset _ _))
  -- the pair `(c, c)` occurs at most once
  have hin : #((R.filter fun r => f r = c) ∩ R.filter fun r => g r = c) ≤ 1 := by
    refine card_le_one.2 ?_
    have : ∀ r ∈ (R.filter fun r => f r = c) ∩ R.filter (fun r => g r = c), r = c + c := by
      intro r hr
      simp only [mem_inter, mem_filter] at hr
      rw [← hfg r hr.1.1, hr.1.2, hr.2.2]
    intro x hx y hy
    rw [this x hx, this y hy]
  have := card_union_add_card_inter (R.filter fun r => f r = c) (R.filter fun r => g r = c)
  norm_cast
  omega

/-- Step 4, the count by cosets. `H` is a finite subgroup of `ℤ/m` with `h` elements, the set of
residues meets `k ≥ 2` cosets, the residues of sums meet at least `2k - 1`, and less than `h`
elements are missing in the `k` cosets. -/
lemma count_by_cosets {m : ℕ} {A : Finset ℤ} (hm : 0 < m) (hA : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m)
    (h0 : 0 ∈ A) (h1 : (m : ℤ) ∈ A) (H : AddSubgroup (ZMod m)) [DecidableEq (ZMod m ⧸ H)]
    (k : ℕ) (hk : #((res m A).image (QuotientAddGroup.mk : ZMod m → ZMod m ⧸ H)) = k) (hk2 : 2 ≤ k)
    (hKK : 2 * k ≤ #((res m A + res m A).image (QuotientAddGroup.mk : ZMod m → ZMod m ⧸ H)) + 1)
    (hη : k * Nat.card H < #(res m A) + Nat.card H) :
    3 * #A ≤ #(A + A) + 3 := by
  have : NeZero m := ⟨hm.ne'⟩
  let q : ℤ → ZMod m ⧸ H := fun x => ((x : ZMod m) : ZMod m ⧸ H)
  have qadd : ∀ x y, q (x + y) = q x + q y := fun x y => by simp [q]
  set B := res m A with hB
  set K := B.image (QuotientAddGroup.mk : ZMod m → ZMod m ⧸ H) with hK
  set L := (B + B).image (QuotientAddGroup.mk : ZMod m → ZMod m ⧸ H) with hL
  have zB : (0 : ZMod m) ∈ B := mem_image.2 ⟨0, h0, by simp⟩
  have zK : 0 ∈ K := mem_image.2 ⟨0, zB, rfl⟩
  have hLK : L = K + K := Finset.image_add (QuotientAddGroup.mk' H)
  have hKL : K ⊆ L := by
    rw [hLK]; exact fun y hy => mem_add.2 ⟨y, hy, 0, zK, add_zero y⟩
  have hqL : ∀ x ∈ A + A, q x ∈ L := fun x hx => mem_image_of_mem _ (by
    rw [hB, ← res_add]; exact mem_image_of_mem _ hx)
  -- the numbers `b c` of residues in the cosets
  let b : ZMod m ⧸ H → ℕ := fun c => #(B.filter fun y : ZMod m => (y : ZMod m ⧸ H) = c)
  let AA : ZMod m ⧸ H → Finset ℤ := fun c => A.filter fun x => q x = c
  have hAA0 : #(AA 0) = b 0 + 1 := by
    have := card_filter_res hm hA h0 h1 (fun y : ZMod m => (y : ZMod m ⧸ H) = 0)
    rwa [ite_eq_left (QuotientAddGroup.mk_zero H)] at this
  have hAA : ∀ c, c ≠ 0 → #(AA c) = b c := fun c hc => by
    have := card_filter_res hm hA h0 h1 (fun y : ZMod m => (y : ZMod m ⧸ H) = c)
    rwa [ite_eq_right (by rw [QuotientAddGroup.mk_zero]; exact hc.symm), add_zero] at this
  have hne : ∀ c ∈ K, (AA c).Nonempty := fun c hc => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  have hbh : ∀ c, b c ≤ Nat.card H := fun c => by
    rcases (B.filter fun y : ZMod m => (y : ZMod m ⧸ H) = c).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · simp [b, h]
    · change #(B.filter fun y : ZMod m => (y : ZMod m ⧸ H) = c) ≤ _
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      refine Nat.card_le_card_of_injective (fun y => (⟨-z + y.1, ?_⟩ : H)) fun y y' h => ?_
      · have hy := (mem_filter.1 (mem_coe.1 y.2)).2
        exact QuotientAddGroup.eq.1 ((mem_filter.1 hz).2.trans hy.symm)
      · exact Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  have hbsum : #B = ∑ c ∈ K, b c := card_eq_sum_card_image _ _
  -- sums in the coset `c + d`
  let F : ZMod m ⧸ H → Finset ℤ := fun c => (A + A).filter fun x => q x = c
  have hF : ∀ c ∈ K, ∀ d ∈ K, #(AA c) + #(AA d) ≤ #(F (c + d)) + 1 := fun c hc d hd => by
    refine (sums _ _ (hne c hc) (hne d hd)).trans (Nat.add_le_add_right (card_le_card ?_) 1)
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨add_mem_add hy1 hz1, by rw [qadd, hy2, hz2]⟩
  -- `k - 1` further cosets, and a pair for each
  obtain ⟨R, hRsub, hRcard⟩ : ∃ R ⊆ L \ K, #R = k - 1 := exists_subset_card_eq (by
    rw [card_sdiff_of_subset hKL]; omega)
  have hpairs : ∀ r, ∃ y : (ZMod m ⧸ H) × (ZMod m ⧸ H), r ∈ R →
      y.1 ∈ K.erase 0 ∧ y.2 ∈ K.erase 0 ∧ y.1 + y.2 = r := fun r => by
    by_cases hr : r ∈ R
    · obtain ⟨hrL, hrK⟩ := mem_sdiff.1 (hRsub hr)
      rw [hLK] at hrL
      obtain ⟨c, hc, d, hd, rfl⟩ := mem_add.1 hrL
      refine ⟨(c, d), fun _ => ⟨mem_erase.2 ⟨?_, hc⟩, mem_erase.2 ⟨?_, hd⟩, rfl⟩⟩
      · rintro rfl; exact hrK (by simpa using hd)
      · rintro rfl; exact hrK (by simpa using hc)
    · exact ⟨0, fun h => absurd h hr⟩
  choose y hy using hpairs
  -- the total
  have htot : ∑ c ∈ K, #(F c) + ∑ r ∈ R, #(F r) ≤ #(A + A) := by
    rw [card_eq_sum_card_fiberwise hqL, ← sum_union]
    · exact sum_le_sum_of_subset (union_subset hKL (hRsub.trans sdiff_subset))
    · exact disjoint_right.2 fun r hr => (mem_sdiff.1 (hRsub hr)).2
  -- the first group
  have hfirst : k * b 0 + #B + 1 ≤ ∑ c ∈ K, #(F c) := by
    have h2 : ∀ c ∈ K, b 0 + b c + (if c = 0 then 1 else 0) ≤ #(F c) := fun c hc => by
      have := hF 0 zK c hc
      rw [zero_add, hAA0] at this
      split_ifs with h
      · rw [h] at this ⊢; rw [hAA0] at this; omega
      · rw [hAA c h] at this; omega
    refine le_trans (le_of_eq ?_) (sum_le_sum h2)
    rw [sum_add_distrib, sum_add_distrib, ← hbsum, sum_ite_eq', ite_eq_left zK, sum_const, hk,
      smul_eq_mul]
  -- the second group
  have hsecond : ∀ r ∈ R, b (y r).1 + b (y r).2 ≤ #(F r) + 1 := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := hy r hr
    have := hF _ (mem_of_mem_erase h1) _ (mem_of_mem_erase h2)
    rwa [h3, hAA _ (ne_of_mem_erase h1), hAA _ (ne_of_mem_erase h2)] at this
  -- the missing elements
  set h := Nat.card H
  let e : ZMod m ⧸ H → ℤ := fun c => h - b c
  have hw := weights K R (fun r => (y r).1) (fun r => (y r).2) (by omega)
    (fun r hr => (hy r hr).1) (fun r hr => (hy r hr).2.1) (fun r hr => (hy r hr).2.2) e
    (fun c _ => by have := hbh c; simp only [e]; omega)
  have hη' : (h : ℤ) - b 0 + ∑ c ∈ K.erase 0, e c = k * h - #B := by
    have : e 0 + ∑ c ∈ K.erase 0, e c = ∑ c ∈ K, e c := add_sum_erase K e zK
    rw [show (h : ℤ) - b 0 = e 0 from rfl, this, sum_sub_distrib, hbsum, sum_const, hk]
    simp
  have hsecond' : ∑ r ∈ R, ((2 * h - 1 : ℤ) - (e (y r).1 + e (y r).2)) ≤ ∑ r ∈ R, (#(F r) : ℤ) :=
    sum_le_sum fun r hr => by have := hsecond r hr; simp only [e]; omega
  rw [sum_sub_distrib, sum_const, hRcard, nsmul_eq_mul, Nat.cast_sub (by omega)] at hsecond'
  rw [hk] at hw
  have hcA := card_res hm hA h0 h1
  rw [← hB] at hcA
  zify at htot hfirst hη hk2 hcA ⊢
  set η' := ∑ c ∈ K.erase 0, e c
  rw [hcA]
  have hfin : 0 ≤ ((k : ℤ) - 2) * (h - 1 - (k * h - #B)) :=
    mul_nonneg (by linarith) (by linarith)
  have hb0 : (k : ℤ) * b 0 = k * (h + η' - (k * h - #B)) := by rw [← hη']; ring
  push_cast at hsecond'
  nlinarith

/-! ### Steps 3 and 4 together: the alternative (1) -/

/-- The alternative (1) for a set in normal form. -/
lemma alternative (m : ℕ) (A : Finset ℤ) (hA : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m) (h0 : 0 ∈ A)
    (h1 : (m : ℤ) ∈ A) (hgcd : ∀ d : ℤ, (∀ x ∈ A, d ∣ x) → IsUnit d) (h3 : 3 ≤ #A) :
    3 * #A ≤ #(A + A) + 3 ∨ #A + m ≤ #(A + A) := by
  classical
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exfalso
      have : A ⊆ {0} := fun x hx => by
        have := hA x hx
        rw [mem_singleton]; omega
      have := card_le_card this
      simp at this; omega
    · exact h
  have : NeZero m := ⟨hm.ne'⟩
  have s2 := sums_residues hm hA h0 h1
  have hcA := card_res hm hA h0 h1
  set B := res m A with hB
  have hBn : B.Nonempty := ⟨_, mem_image_of_mem _ h0⟩
  have hC := hBn.add hBn
  obtain ⟨hmem, -, -, hkn, htriv⟩ := kneser B B hBn hBn
  -- Step 3
  by_cases hbot : Per (B + B) = ⊥
  · left
    have := htriv fun x hx => by
      have := (mem_periods hC).1 ((hmem x).2 hx)
      rwa [hbot, AddSubgroup.mem_bot] at this
    omega
  by_cases htop : Per (B + B) = ⊤
  · right
    have huniv : B + B = univ := by
      obtain ⟨c, hc⟩ := hC
      refine eq_univ_iff_forall.2 fun x => ?_
      have := mem_Per.1 (show x - c ∈ Per (B + B) by rw [htop]; trivial) c hc
      simpa using this
    rw [huniv, card_univ, ZMod.card] at s2
    omega
  -- Step 4
  left
  have hP := card_add_subgroup (Per (B + B)) (periods (B + B)) B (fun x => mem_periods hC)
  have hcard := card_periods hC
  have hLcard := card_cosets (Per (B + B)) (B + B) (fun n hn u hu => mem_Per.1 hn u hu)
  have z : (0 : ZMod m) ∈ periods (B + B) := (mem_periods hC).2 (zero_mem _)
  have hpos : 0 < Nat.card (Per (B + B)) := by rw [← hcard]; exact card_pos.2 ⟨0, z⟩
  rw [hP] at hkn
  obtain ⟨k, hk⟩ : ∃ k, #(B.image (QuotientAddGroup.mk : ZMod m → ZMod m ⧸ Per (B + B))) = k :=
    ⟨_, rfl⟩
  rw [hk, hcard] at hkn
  -- `B` generates `ℤ/m`, so `k ≥ 2`
  have hk2 : 2 ≤ k := by
    by_contra hlt
    apply htop
    have hone : #(B.image (QuotientAddGroup.mk : ZMod m → ZMod m ⧸ Per (B + B))) ≤ 1 := by omega
    have hall : ∀ x ∈ A, (x : ZMod m) ∈ Per (B + B) := fun x hx => by
      have e := card_le_one.1 hone _ (mem_image_of_mem _ (mem_image_of_mem _ h0))
        _ (mem_image_of_mem _ (mem_image_of_mem _ hx))
      have := QuotientAddGroup.eq.1 e
      simpa using this
    obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq
      ((Per (B + B)).comap (Int.castAddHom (ZMod m)))).1 inferInstance
    have hu : IsUnit d := hgcd d fun x hx => by
      have : x ∈ (Per (B + B)).comap (Int.castAddHom (ZMod m)) := hall x hx
      rw [← hd] at this
      exact Int.mem_zmultiples_iff.1 this
    refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    have : n ∈ (Per (B + B)).comap (Int.castAddHom (ZMod m)) := by
      rw [← hd]
      exact Int.mem_zmultiples_iff.2 hu.dvd
    exact this
  by_cases hη : k * Nat.card (Per (B + B)) < #B + Nat.card (Per (B + B))
  · refine count_by_cosets hm hA h0 h1 (Per (B + B)) k hk hk2 ?_ hη
    rw [hLcard] at hkn
    refine Nat.le_of_mul_le_mul_right (c := Nat.card (Per (B + B))) ?_ hpos
    linarith
  · omega

/-! ### Steps 1 and 5 -/

/-- `nt.sumsets.freiman-small.proof`. If a finite nonempty set `A` of integers satisfies
`|A + A| ≤ 3|A| - 4`, then it lies in a progression `a, a + q, …, a + (L - 1)q` with `q ≥ 1` and
`L = |A + A| - |A| + 1`. -/
theorem freiman (A : Finset ℤ) (hne : A.Nonempty) (h : (#(A + A) : ℤ) ≤ 3 * #A - 4) :
    ∃ a q : ℤ, 1 ≤ q ∧ ∃ L : ℕ, (L : ℤ) = #(A + A) - #A + 1 ∧
      A ⊆ (range L).image fun i : ℕ => a + i * q := by
  -- Step 1: the normal form
  have h3 : 3 ≤ #A := by have := sums A A hne hne; omega
  set s := A.min' hne with hs
  have hsA : s ∈ A := A.min'_mem hne
  set g := A.gcd fun x => x - s with hg
  have hdvd : ∀ x ∈ A, g ∣ x - s := fun x hx => Finset.gcd_dvd hx
  have hg0 : g ≠ 0 := fun h0 => by
    have : A ⊆ {s} := fun x hx => by
      have := hdvd x hx
      rw [h0, zero_dvd_iff] at this
      rw [mem_singleton]; omega
    have := card_le_card this
    simp at this; omega
  have hgpos : 0 < g := lt_of_le_of_ne (by
    have : normalize g = g := Finset.normalize_gcd
    rw [← this, ← Int.abs_eq_normalize]; exact abs_nonneg _) (Ne.symm hg0)
  let A' := A.image fun x => (x - s) / g
  have hback : ∀ x ∈ A, s + g * ((x - s) / g) = x := fun x hx => by
    rw [Int.mul_ediv_cancel' (hdvd x hx)]; ring
  have hA' : A = A'.image fun x => s + g * x := by
    rw [image_image]
    ext x
    rw [mem_image]
    constructor
    · intro hx; exact ⟨x, hx, hback x hx⟩
    · rintro ⟨y, hy, rfl⟩
      have := hback y hy
      simp only [Function.comp_apply, this, hy]
  have hinj : ∀ t : ℤ, Function.Injective fun x : ℤ => t + g * x := fun t x y hxy =>
    mul_left_cancel₀ hg0 (add_left_cancel hxy)
  have hc1 : #A = #A' := by
    conv_lhs => rw [hA']
    exact card_image_of_injective _ (hinj s)
  have hc2 : #(A + A) = #(A' + A') := by
    have : A + A = (A' + A').image fun x => (s + s) + g * x := by
      ext x
      simp only [mem_image, mem_add]
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        refine ⟨_, ⟨_, mem_image_of_mem _ hy, _, mem_image_of_mem _ hz, rfl⟩, ?_⟩
        have := hback y hy
        have := hback z hz
        linarith
      · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
        refine ⟨s + g * y, ?_, s + g * z, ?_, by ring⟩ <;>
        · rw [hA']; exact mem_image_of_mem _ (by assumption)
    rw [this]
    exact card_image_of_injective _ (hinj _)
  have hne' : A'.Nonempty := hne.image _
  have h0' : 0 ∈ A' := mem_image.2 ⟨s, hsA, by simp⟩
  have hnn : ∀ x ∈ A', 0 ≤ x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have := A.min'_le y hy
    exact Int.ediv_nonneg (by omega) hgpos.le
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hnn _ (A'.max'_mem hne'))
  have hmA : (m : ℤ) ∈ A' := by rw [← hm]; exact A'.max'_mem hne'
  have hbd : ∀ x ∈ A', 0 ≤ x ∧ x ≤ m := fun x hx => ⟨hnn x hx, by rw [← hm]; exact A'.le_max' x hx⟩
  have hgcd : ∀ d : ℤ, (∀ x ∈ A', d ∣ x) → IsUnit d := fun d hd => by
    have : g * d ∣ g := Finset.dvd_gcd fun x hx => by
      have h1 := mul_dvd_mul_left g (hd _ (mem_image_of_mem _ hx))
      rwa [Int.mul_ediv_cancel' (hdvd x hx)] at h1
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg0).1 (by simpa using this))
  have alt := alternative m A' hbd h0' hmA hgcd (by omega)
  -- Step 5
  have hle : #A + m ≤ #(A + A) := by omega
  refine ⟨s, g, by omega, #(A + A) - #A + 1, by omega, fun x hx => ?_⟩
  have hx' := hbd _ (mem_image_of_mem (fun x => (x - s) / g) hx)
  refine mem_image.2 ⟨((x - s) / g).toNat, mem_range.2 (by omega), ?_⟩
  rw [Int.toNat_of_nonneg hx'.1, mul_comm]
  exact hback x hx

end Arche.Lessons.Sumsets.FreimanSmall
