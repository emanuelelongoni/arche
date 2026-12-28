import Arche.Lessons.Astra.ClaimsRotations1.Cheapest
import Arche.Lessons.SurfaceWords.Symmetries

namespace Arche.Lessons.Astra.ClaimsRotations1.EightyFour

open Cheapest Finset Equiv
open Arche.Lessons.SurfaceWords.Orbits Arche.Lessons.SurfaceWords.Symmetries

lemma gap {I : Type*} [Fintype I] (m : I → ℕ) (hm : ∀ i, 1 ≤ m i) (h : ℕ)
    (pos : 0 < 2*(h:ℚ) - 2 + ∑ i, price (m i)) :
    1/42 ≤ 2*(h:ℚ) - 2 + ∑ i, price (m i) := by
  classical
  let s := univ.filter (fun i => 2 ≤ m i)
  have reduce : ∑ i ∈ s, price (m i) = ∑ i, price (m i) := by
    refine sum_subset (filter_subset _ _) fun i _ e => ?_
    have : m i = 1 := by have := hm i; simp [s] at e; omega
    simp [price,this]
  rw [← reduce] at pos ⊢
  have two (i) (hi : i ∈ s) : 2 ≤ m i := (mem_filter.mp hi).2
  have low (t : Finset I) (ht : t ⊆ s) :
      (t.card:ℚ)/2 ≤ ∑ i ∈ t, price (m i) := by
    calc
      _ = ∑ _i ∈ t, price 2 := by rw [sum_const,nsmul_eq_mul]; norm_num [price]; ring
      _ ≤ _ := sum_le_sum (fun i hi => mono (by decide) (two i (ht hi)))
  have base := low s (Subset.refl _)
  rcases (by omega : 2 ≤ h ∨ h = 1 ∨ h = 0) with hh|rfl|rfl
  · have hh' : (2:ℚ) ≤ h := by exact_mod_cast hh
    linarith [Nat.cast_nonneg (α:=ℚ) s.card]
  · have ne : 1 ≤ s.card := by
      by_contra! e
      rw [card_eq_zero.mp (by omega : s.card = 0)] at pos
      norm_num at pos
    have ne' : (1:ℚ) ≤ s.card := by exact_mod_cast ne
    push_cast; linarith
  push_cast at pos ⊢
  rcases (by omega : s.card ≤ 2 ∨ s.card = 3 ∨ s.card = 4 ∨ 5 ≤ s.card) with h2|h3|h4|h5
  · have up : ∑ i ∈ s, price (m i) ≤ s.card := by
      calc
        _ ≤ ∑ _i ∈ s, (1:ℚ) := sum_le_sum fun i _ => sub_le_self _ (by positivity)
        _ = _ := by simp
    have h2' : (s.card:ℚ) ≤ 2 := by exact_mod_cast h2
    linarith
  · obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp h3
    rw [e,sum_insert (by simp [ab,ac]),sum_pair bc,← add_assoc] at pos ⊢
    have := (Cheapest.certificate (two a (by simp [e])) (two b (by simp [e]))
      (two c (by simp [e])) (by linarith)).1
    linarith
  · obtain ⟨i,hi,large⟩ : ∃ i ∈ s, 3 ≤ m i := by
      by_contra! bad
      have e : ∑ i ∈ s, price (m i) = ∑ _i ∈ s, price 2 := by
        apply sum_congr rfl
        intro i hi
        rw [show m i = 2 by have := bad i hi; have := two i hi; omega]
      rw [e,sum_const,h4] at pos
      norm_num [price] at pos
    have rest := low (s.erase i) (erase_subset _ _)
    rw [card_erase_of_mem hi,h4] at rest
    norm_num at rest
    rw [← add_sum_erase _ _ hi]
    linarith [mono (by decide : 0 < 3) large, show price 3 = 2/3 by decide +kernel]
  · have h5' : (5:ℚ) ≤ s.card := by exact_mod_cast h5
    linarith

variable {X G D : Type*} [Group G] [Finite G] [MulAction G X] [MulAction G D]
    [Fintype D] [DecidableEq D]

/-- A lifted net on an oriented closed surface. The two permutations rotate
darts at a vertex and reverse edges. Each open edge of the net maps
injectively to the folded surface, so it contains at most one point of an orbit. -/
structure Lift (G X D : Type*) [Group G] [MulAction G X] [MulAction G D]
    [Fintype D] [DecidableEq D] (g : ℕ) where
  rotate : Perm D
  reverse : Perm D
  net : IsMap rotate reverse
  genus : HasGenus rotate reverse g
  oriented : Comm G rotate
  reversed : Comm G reverse
  edge : D → Set X
  many : ∀ d, (edge d).Infinite
  acted : ∀ (k : G) d, ∀ x ∈ edge d, k • x ∈ edge (k • d)
  sheet : ∀ d, ∀ x ∈ edge d, ∀ k : G, k • x ∈ edge d → k • x = x

theorem certificate {g : ℕ} (hg : 2 ≤ g) (L : Lift G X D g)
    (hf : ∀ k : G, k ≠ 1 → {x : X | k • x = x}.Finite) :
    Nat.card G ≤ 84*(g-1) := by
  classical
  have free : ∀ (k : G) (d : D), k • d = d → k = 1 := by
    intro k d fixed
    by_contra ne
    apply L.many d
    refine (hf k ne).subset fun x hx => L.sheet d x hx k ?_
    simpa [fixed] using L.acted k d x hx
  obtain ⟨h,m,hm,e⟩ := formula free L.net L.oriented L.reversed L.genus
  let := Fintype.ofFinite (Cyc (down L.rotate L.oriented) ⊕ Cyc (down L.reverse L.reversed) ⊕
    Cyc (down L.rotate L.oriented * down L.reverse L.reversed))
  have g2 : (2:ℚ) ≤ g := by exact_mod_cast hg
  have n : (0:ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have eq : 2*(g:ℚ) - 2 = Nat.card G * (2*(h:ℚ) - 2 + ∑ i, price (m i)) := e
  have pos : 0 < 2*(h:ℚ) - 2 + ∑ i, price (m i) := by
    apply pos_of_mul_pos_right (a:=(Nat.card G:ℚ)) _ n.le
    rw [← eq]; linarith
  have low := mul_le_mul_of_nonneg_left (gap m hm h pos) n.le
  rw [← eq] at low
  have le : (Nat.card G:ℚ) ≤ ↑(84*(g-1):ℕ) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast; linarith
  exact_mod_cast le

end Arche.Lessons.Astra.ClaimsRotations1.EightyFour
