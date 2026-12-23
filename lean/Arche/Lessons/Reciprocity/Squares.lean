import Mathlib

namespace Arche.Lessons.Reciprocity.Squares
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

open scoped Classical
def U (p : ℕ) [Fact p.Prime] := (univ : Finset (ZMod p)).erase 0
noncomputable def S (p : ℕ) [Fact p.Prime] := (U p).filter IsSquare

private lemma unitMem (x : ZMod p) : x ∈ U p ↔ x ≠ 0 := by simp [U]
private lemma squareMem (x : ZMod p) : x ∈ S p ↔ x ≠ 0 ∧ IsSquare x := by
  simp only [S, mem_filter, unitMem]
private lemma sizeU : (U p).card = p - 1 := by simp [U, ZMod.card]

private lemma roots (ho : Odd p) (b : ZMod p) (hb : b ≠ 0) :
    b ≠ -b ∧ ∀ x : ZMod p, x ^ 2 = b ^ 2 ↔ x = b ∨ x = -b :=
  ⟨ZMod.ne_neg_self ho hb, fun _ => sq_eq_sq_iff_eq_or_eq_neg⟩

private lemma sizeS (ho : Odd p) : (S p).card = (p - 1) / 2 := by
  have cnt := card_eq_sum_card_fiberwise (s := U p) (t := S p) (f := fun x => x ^ 2)
    (fun x hx => (squareMem _).mpr ⟨pow_ne_zero _ ((unitMem x).mp hx), x, pow_two _⟩)
  have fiber : ∀ y ∈ S p, #{x ∈ U p | x ^ 2 = y} = 2 := by
    intro y hy
    obtain ⟨ne, sq⟩ := (squareMem y).mp hy
    rw [isSquare_iff_exists_sq] at sq
    obtain ⟨b,rfl⟩ := sq
    have nz : b ≠ 0 := by intro e; simp [e] at ne
    obtain ⟨diff,eq⟩ := roots ho b nz
    have pair : {x ∈ U p | x ^ 2 = b ^ 2} = {b,-b} := by
      ext x
      simp only [mem_filter, unitMem, eq, mem_insert, mem_singleton]
      exact and_iff_right_of_imp (by rintro (rfl|rfl) <;> simp [nz])
    rw [pair, card_pair diff]
  rw [sum_congr rfl fiber, sum_const, smul_eq_mul, sizeU] at cnt
  omega

/-- nt.reciprocity.half.proof -/
theorem half (ho : Odd p) :
    (S p).card = (p - 1) / 2 ∧
    (∀ b : ZMod p, b ≠ 0 → b ≠ -b ∧ ∀ x, x ^ 2 = b ^ 2 ↔ x = b ∨ x = -b) ∧
    (∑ x : ZMod p, legendreSym p x.val) = 0 ∧
    ∀ a b : ℤ, legendreSym p (a*b) = legendreSym p a * legendreSym p b := by
  refine ⟨sizeS ho, roots ho, ?_⟩
  let N := (U p).filter fun x => ¬ IsSquare x
  have nm (x : ZMod p) : x ∈ N ↔ x ≠ 0 ∧ ¬ IsSquare x := by
    simp only [N, mem_filter, unitMem]
  have equal : N.card = (S p).card := by
    have c : (S p).card + N.card = (U p).card :=
      card_filter_add_card_filter_not IsSquare
    rw [sizeU] at c
    have := Nat.odd_iff.mp ho
    have := sizeS ho
    omega
  constructor
  · -- Step 2.
    let f := fun x : ZMod p => legendreSym p x.val
    have z : f 0 = 0 := (legendreSym.eq_zero_iff p _).mpr (by simp)
    have pos : ∀ x ∈ S p, f x = 1 := by
      intro x hx
      obtain ⟨ne,s⟩ := (squareMem x).mp hx
      exact (legendreSym.eq_one_iff p (a := x.val) (by simpa)).mpr (by simpa)
    have neg : ∀ x ∈ N, f x = -1 := by
      intro x hx
      obtain ⟨_,s⟩ := (nm x).mp hx
      exact (legendreSym.eq_neg_one_iff p).mpr (by simpa)
    have total : (∑ x ∈ S p, f x) + (∑ x ∈ N, f x) = ∑ x ∈ U p, f x :=
      sum_filter_add_sum_filter_not _ _ _
    rw [sum_congr rfl pos, sum_congr rfl neg, sum_const, sum_const, equal] at total
    have e := sum_erase_add (univ : Finset (ZMod p)) f (mem_univ 0)
    change (∑ x ∈ U p, f x) + f 0 = _ at e
    rw [← total, z] at e
    simpa [f] using e.symm
  -- Step 3. Multiplication by a nonsquare fills the complement.
  have swap (n : ZMod p) (hn : ¬ IsSquare n) (x : ZMod p) (hx : x ≠ 0) :
      IsSquare (n*x) ↔ ¬ IsSquare x := by
    have ne : n ≠ 0 := by rintro rfl; simp at hn
    have into (r : ZMod p) (hr : r ∈ S p) : n*r ∈ N := by
      obtain ⟨nr,s⟩ := (squareMem r).mp hr
      refine (nm _).mpr ⟨mul_ne_zero ne nr, fun t => hn ?_⟩
      simpa [nr] using t.div s
    have onto : (S p).image (n * ·) = N := by
      apply eq_of_subset_of_card_le (image_subset_iff.mpr into)
      rw [card_image_of_injOn (fun _ _ _ _ e => mul_left_cancel₀ ne e), equal]
    constructor
    · exact fun s r => ((nm _).mp (into x ((squareMem x).mpr ⟨hx,r⟩))).2 s
    · intro ns
      by_contra t
      have m := (nm _).mpr ⟨mul_ne_zero ne hx,t⟩
      rw [← onto] at m
      obtain ⟨r,hr,e⟩ := mem_image.mp m
      exact ns ((mul_left_cancel₀ ne e) ▸ ((squareMem r).mp hr).2)
  -- Step 4.
  intro a b
  by_cases ha : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ha, zero_mul, legendreSym.eq_zero_iff]
    simp [ha]
  by_cases hb : (b : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p b).mpr hb, mul_zero, legendreSym.eq_zero_iff]
    simp [hb]
  have ab : ((a*b : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_mul]; exact mul_ne_zero ha hb
  by_cases sa : IsSquare (a : ZMod p) <;> by_cases sb : IsSquare (b : ZMod p)
  · rw [(legendreSym.eq_one_iff p ha).mpr sa, (legendreSym.eq_one_iff p hb).mpr sb,
      one_mul, legendreSym.eq_one_iff p ab, Int.cast_mul]
    exact sa.mul sb
  · rw [(legendreSym.eq_one_iff p ha).mpr sa, (legendreSym.eq_neg_one_iff p).mpr sb,
      one_mul, legendreSym.eq_neg_one_iff, Int.cast_mul, mul_comm, swap _ sb _ ha]
    exact not_not.mpr sa
  · rw [(legendreSym.eq_neg_one_iff p).mpr sa, (legendreSym.eq_one_iff p hb).mpr sb,
      mul_one, legendreSym.eq_neg_one_iff, Int.cast_mul, swap _ sa _ hb]
    exact not_not.mpr sb
  · rw [(legendreSym.eq_neg_one_iff p).mpr sa, (legendreSym.eq_neg_one_iff p).mpr sb,
      neg_mul_neg, one_mul, legendreSym.eq_one_iff p ab, Int.cast_mul, swap _ sa _ hb]
    exact sb


open Polynomial

/-- nt.reciprocity.euler-criterion.proof-the-roots-are-used-up -/
theorem byRoots (ho : Odd p) (a : ℤ) :
    (legendreSym p a : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) := by
  let h := (p - 1) / 2
  have he := Nat.odd_iff.mp ho
  have hp2 := hp.out.two_le
  have pos : 0 < h := by omega
  -- Step 1.
  have squares (x : ZMod p) (hx : x ∈ S p) : x ^ h = 1 := by
    obtain ⟨ne,s⟩ := (squareMem x).mp hx
    rw [isSquare_iff_exists_sq] at s
    obtain ⟨b,rfl⟩ := s
    rw [← pow_mul, show 2*h = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (by intro e; simp [e] at ne)
  -- Step 2.
  let R := ((X : (ZMod p)[X]) ^ h - C 1).roots.toFinset
  have root (x : ZMod p) : x ∈ R ↔ x ^ h = 1 := by
    simp only [R, Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero pos _),
      IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  have full : S p = R := by
    apply eq_of_subset_of_card_le (fun x hx => (root x).mpr (squares x hx))
    rw [sizeS ho]
    exact (Multiset.toFinset_card_le _).trans (card_roots_X_pow_sub_C pos _)
  -- Step 3.
  have nonsq (x : ZMod p) (ne : x ≠ 0) (s : ¬ IsSquare x) : x ^ h = -1 := by
    have e : (x ^ h) ^ 2 = 1 ^ 2 := by
      rw [← pow_mul, show h*2 = p-1 by omega, ZMod.pow_card_sub_one_eq_one ne, one_pow]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left fun eq => s ?_
    exact ((squareMem x).mp (full.symm ▸ (root x).mpr eq : x ∈ S p)).2
  -- Step 4.
  by_cases ne : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ne, ne, zero_pow pos.ne', Int.cast_zero]
  by_cases s : IsSquare (a : ZMod p)
  · rw [(legendreSym.eq_one_iff p ne).mpr s, squares _ ((squareMem _).mpr ⟨ne,s⟩),
      Int.cast_one]
  · rw [(legendreSym.eq_neg_one_iff p).mpr s, nonsq _ ne s, Int.cast_neg, Int.cast_one]


-- Remove one two-element orbit, retaining closure on the remaining classes.
private lemma paired (a : ZMod p) (s : Finset (ZMod p))
    (nz : ∀ x ∈ s, x ≠ 0) (cl : ∀ x ∈ s, a / x ∈ s)
    (free : ∀ x ∈ s, x ^ 2 ≠ a) :
    (∏ x ∈ s, x) = a ^ (s.card / 2) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    let y := a / x
    have hy : y ∈ s := cl x hx
    have xy : y * x = a := div_mul_cancel₀ _ (nz _ hx)
    have diff : y ≠ x := fun e => free x hx (by rw [pow_two, ← xy, e])
    let t := (s.erase x).erase y
    have hy' : y ∈ s.erase x := mem_erase.mpr ⟨diff,hy⟩
    have sub : t ⊂ s := (erase_ssubset hy').trans (erase_ssubset hx)
    have ct : ∀ z ∈ t, a / z ∈ t := by
      intro z hz
      obtain ⟨ny,hz'⟩ := mem_erase.mp hz
      obtain ⟨nx,hz''⟩ := mem_erase.mp hz'
      have prod : a / z * z = a := div_mul_cancel₀ _ (nz _ hz'')
      refine mem_erase.mpr ⟨fun e => nx ?_, mem_erase.mpr ⟨fun e => ny ?_, cl z hz''⟩⟩
      · rw [e] at prod
        exact mul_left_cancel₀ (nz _ hy) (prod.trans xy.symm)
      · rw [e, mul_comm] at prod
        exact mul_right_cancel₀ (nz _ hx) (prod.trans xy.symm)
    have recT := ih t sub (fun z hz => nz z (sub.1 hz)) ct (fun z hz => free z (sub.1 hz))
    have c : t.card + 2 = s.card := by
      have := card_pos.mpr (show (s.erase x).Nonempty from ⟨y,hy'⟩)
      unfold t
      rw [card_erase_of_mem hy']
      rw [card_erase_of_mem hx] at *
      omega
    rw [← prod_erase_mul _ _ hx, ← prod_erase_mul _ _ hy', recT, mul_assoc, xy,
      ← pow_succ, show t.card / 2 + 1 = s.card / 2 by omega]

/-- nt.reciprocity.euler-criterion.proof-pairs-with-product-a -/
theorem byProducts (ho : Odd p) (a : ℤ) :
    (legendreSym p a : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) := by
  let h := (p - 1) / 2
  let W := ∏ x ∈ U p, x
  have he := Nat.odd_iff.mp ho
  have hp2 := hp.out.two_le
  have pos : 0 < h := by omega
  have partner (u : ZMod p) (hu : u ≠ 0) (x : ZMod p) (hx : x ∈ U p) :
      u / x ∈ U p ∧ u / (u / x) = x ∧ (u / x = x ↔ x ^ 2 = u) := by
    have ne := (unitMem x).mp hx
    refine ⟨(unitMem _).mpr (div_ne_zero hu ne), by field_simp, ?_⟩
    rw [div_eq_iff ne, pow_two, eq_comm]
  -- Step 1. No fixed points.
  have nonres (u : ZMod p) (hu : u ≠ 0) (ns : ¬ IsSquare u) : W = u ^ h := by
    unfold W h
    rw [← sizeU (p := p)]
    exact paired u _ (fun x => (unitMem x).mp) (fun x hx => (partner u hu x hx).1)
      (fun x _ e => ns ⟨x, e.symm.trans (pow_two x)⟩)
  -- Step 2. Remove the two fixed roots.
  have res (u : ZMod p) (hu : u ≠ 0) (s : IsSquare u) : W = -(u ^ h) := by
    rw [isSquare_iff_exists_sq] at s
    obtain ⟨b,hb⟩ := s
    have ne : b ≠ 0 := by intro e; simp [e] at hb; contradiction
    obtain ⟨diff,both⟩ := roots ho b ne
    have mb := (unitMem b).mpr ne
    have mn := mem_erase.mpr ⟨diff.symm,(unitMem (-b)).mpr (neg_ne_zero.mpr ne)⟩
    let t := ((U p).erase b).erase (-b)
    have mem (x : ZMod p) : x ∈ t ↔ x ∈ U p ∧ x ^ 2 ≠ u := by
      simp only [t, mem_erase, hb, ne_eq, both]
      tauto
    have cl (x : ZMod p) (hx : x ∈ t) : u / x ∈ t := by
      obtain ⟨m,free⟩ := (mem x).mp hx
      obtain ⟨into,inv,fix⟩ := partner u hu x m
      refine (mem _).mpr ⟨into, fun e => free (fix.mp ?_)⟩
      exact (((partner u hu _ into).2.2.mpr e).symm.trans inv)
    have pr := paired u t (fun x hx => (unitMem x).mp ((mem x).mp hx).1) cl
      (fun x hx => ((mem x).mp hx).2)
    have ct : t.card / 2 + 1 = h := by
      unfold t
      rw [card_erase_of_mem mn, card_erase_of_mem mb, sizeU]
      omega
    unfold W
    rw [← prod_erase_mul _ _ mb, ← prod_erase_mul _ _ mn, pr, mul_assoc,
      neg_mul, ← pow_two, ← hb, mul_neg, ← pow_succ, ct]
  -- Step 3. Specialize the residue case.
  have wilson : W = -1 := by simpa using res 1 one_ne_zero (by simp)
  -- Step 4.
  by_cases ne : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr ne, ne, zero_pow pos.ne', Int.cast_zero]
  by_cases s : IsSquare (a : ZMod p)
  · rw [(legendreSym.eq_one_iff p ne).mpr s, Int.cast_one]
    exact neg_injective (wilson.symm.trans (res _ ne s))
  · rw [(legendreSym.eq_neg_one_iff p).mpr s, Int.cast_neg, Int.cast_one]
    exact wilson.symm.trans (nonres _ ne s)

end Arche.Lessons.Reciprocity.Squares
