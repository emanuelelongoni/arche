import Mathlib

/-!
Certificates for smaller claims of the inquiry on choices for the letter of a polynomial (batch PC4).
-/

namespace Arche.Lessons.Claims.PC4

open Polynomial

/-- `one-and-minus-one`: a whole polynomial with value 1 at four different whole numbers never takes
the value -1, and the displayed cubic takes 1 at three places and -1 at 0. -/
theorem one_and_minus_one :
    (∀ (f : ℤ[X]) (s : Finset ℤ), s.card = 4 → (∀ a ∈ s, f.eval a = 1) →
      ∀ x : ℤ, f.eval x ≠ -1) ∧
    (let g : ℤ[X] := 1 + (X - 1) * (X + 1) * (X + 2);
      g.eval 1 = 1 ∧ g.eval (-1) = 1 ∧ g.eval (-2) = 1 ∧ g.eval 0 = -1) := by
  constructor
  · intro f s hs hf x hx
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 hs
    have hdvd : ∀ t : ℤ, f.eval t = 1 → x - t ∣ 2 ∧ x - t ≠ 0 := by
      intro t ht
      have h := Polynomial.sub_dvd_eval_sub x t f
      rw [hx, ht] at h
      refine ⟨by simpa using (dvd_neg.2 h), ?_⟩
      intro h0
      have : x = t := by omega
      rw [this, ht] at hx
      omega
    have key : ∀ n : ℤ, n ∣ 2 → n ≠ 0 → n = 1 ∨ n = -1 ∨ n = 2 ∨ n = -2 := by
      intro n hn hn0
      have h1 : n ≤ 2 := Int.le_of_dvd (by norm_num) hn
      have h2 : -n ≤ 2 := Int.le_of_dvd (by norm_num) (neg_dvd.2 hn)
      omega
    have ha := hdvd a (hf a (by simp))
    have hb := hdvd b (hf b (by simp))
    have hc := hdvd c (hf c (by simp))
    have hd := hdvd d (hf d (by simp))
    have ka := key _ ha.1 ha.2
    have kb := key _ hb.1 hb.2
    have kc := key _ hc.1 hc.2
    have kd := key _ hd.1 hd.2
    have hf1 : f - 1 ≠ 0 := by
      intro h
      rw [sub_eq_zero.1 h] at hx
      simp at hx
    have hle : ({a, b, c, d} : Finset ℤ).val ≤ (f - 1).roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro t ht
      rw [mem_roots hf1]
      simp [IsRoot, hf t ht]
    have hprod := (Multiset.prod_X_sub_C_dvd_iff_le_roots hf1 _).2 hle
    rw [← Finset.prod_eq_multiset_prod] at hprod
    have h2 := Polynomial.eval_dvd (x := x) hprod
    rw [eval_prod] at h2
    simp [hx, hab, hac, had, hbc, hbd, hcd] at h2
    have h4 : (x - a) * ((x - b) * ((x - c) * (x - d))) = 4 := by
      rcases ka with ka | ka | ka | ka <;> rcases kb with kb | kb | kb | kb <;>
        first
        | (exfalso; omega)
        | (rcases kc with kc | kc | kc | kc <;> rcases kd with kd | kd | kd | kd <;>
            first
            | (exfalso; omega)
            | (rw [ka, kb, kc, kd]; norm_num))
    rw [h4] at h2
    norm_num at h2
  · simp

/-- Freeness in `(ℤ/3)^k`: no three different elements have the sum 0. -/
def Free {M : Type*} [AddCommMonoid M] (A : Set M) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0

set_option maxRecDepth 20000 in
/-- `product-of-caps`: the largest free sets of `(ℤ/3)^2` have four elements, and a product of free
sets is free. -/
theorem product_of_caps :
    ((∃ A : Finset (Fin 2 → ZMod 3), Free (A : Set (Fin 2 → ZMod 3)) ∧ A.card = 4) ∧
      (∀ A : Finset (Fin 2 → ZMod 3), Free (A : Set (Fin 2 → ZMod 3)) → A.card ≤ 4)) ∧
    (∀ (k l : ℕ) (A : Set (Fin k → ZMod 3)) (B : Set (Fin l → ZMod 3)), Free A → Free B →
      Free ((fun p : (Fin k → ZMod 3) × (Fin l → ZMod 3) => Fin.append p.1 p.2) '' (A ×ˢ B))) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨{![0, 0], ![0, 1], ![1, 0], ![1, 1]}, ?_, by decide⟩
    unfold Free
    simp only [Finset.mem_coe]
    decide
  · intro A hA
    by_contra hc
    obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := 5) (by omega)
    let e : Fin 9 → (Fin 2 → ZMod 3) := fun i => ![((i.val / 3 : ℕ) : ZMod 3), (i.val : ZMod 3)]
    have einj : Function.Injective e := by
      unfold Function.Injective
      decide
    have ebij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).2 ⟨einj, by simp⟩
    set B' : Finset (Fin 9) := Finset.univ.filter (fun i => e i ∈ B) with hB'
    have himg : B'.image e = B := by
      ext v
      obtain ⟨i, rfl⟩ := ebij.2 v
      rw [einj.mem_finset_image]
      simp [hB']
    have hB'card : B'.card = 5 := by
      rw [← Finset.card_image_of_injective B' einj, himg, hB]
    have key : ∀ B ∈ (Finset.univ : Finset (Fin 9)).powersetCard 5,
        ∃ t ∈ ([(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8), (0, 4, 8),
          (1, 5, 6), (2, 3, 7), (0, 5, 7), (1, 3, 8), (2, 4, 6)] : List (Fin 9 × Fin 9 × Fin 9)),
          t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B := by
      decide +kernel
    have lines : ∀ t ∈ ([(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8),
          (0, 4, 8), (1, 5, 6), (2, 3, 7), (0, 5, 7), (1, 3, 8), (2, 4, 6)] :
          List (Fin 9 × Fin 9 × Fin 9)),
        e t.1 ≠ e t.2.1 ∧ e t.1 ≠ e t.2.2 ∧ e t.2.1 ≠ e t.2.2 ∧
          e t.1 + e t.2.1 + e t.2.2 = 0 := by
      decide
    obtain ⟨t, ht, m1, m2, m3⟩ :=
      key B' (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hB'card⟩)
    obtain ⟨hxy, hxz, hyz, h0⟩ := lines t ht
    have mem : ∀ i ∈ B', e i ∈ A := fun i hi => hBA (Finset.mem_filter.1 hi).2
    exact hA _ (mem _ m1) _ (mem _ m2) _ (mem _ m3) hxy hxz hyz h0
  · intro k l A B hA hB
    have three : ∀ u v w : ZMod 3, u + v + w = 0 → u = v → w = u := by decide
    have alleq : ∀ (n : ℕ) (S : Set (Fin n → ZMod 3)), Free S → ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
        x + y + z = 0 → x = y ∧ x = z := by
      intro n S hS x hx y hy z hz h0
      have h0' : ∀ i, x i + y i + z i = 0 := fun i => congrFun h0 i
      by_cases hxy : x = y
      · subst hxy
        exact ⟨rfl, _root_.funext fun i => (three _ _ _ (h0' i) rfl).symm⟩
      by_cases hxz : x = z
      · subst hxz
        refine absurd (_root_.funext fun i => ?_) hxy
        exact (three (x i) (x i) (y i) (by rw [← h0' i]; ring) rfl).symm
      by_cases hyz : y = z
      · subst hyz
        refine absurd (_root_.funext fun i => ?_) hxy
        exact three (y i) (y i) (x i) (by rw [← h0' i]; ring) rfl
      exact absurd h0 (hS x hx y hy z hz hxy hxz hyz)
    rintro _ ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, rfl⟩ _ ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂⟩, rfl⟩ _
      ⟨⟨a₃, b₃⟩, ⟨ha₃, hb₃⟩, rfl⟩ h12 _ _ h0
    have hA0 : a₁ + a₂ + a₃ = 0 := by
      refine _root_.funext fun i => ?_
      simpa using congrFun h0 (Fin.castAdd l i)
    have hB0 : b₁ + b₂ + b₃ = 0 := by
      refine _root_.funext fun i => ?_
      simpa using congrFun h0 (Fin.natAdd k i)
    have e1 := (alleq k A hA a₁ ha₁ a₂ ha₂ a₃ ha₃ hA0).1
    have e2 := (alleq l B hB b₁ hb₁ b₂ hb₂ b₃ hb₃ hB0).1
    exact h12 (by simp [e1, e2])

/-- `three-products`: the three-product formula in every commutative ring. -/
theorem three_products {R : Type*} [CommRing R] (a b c d : R) :
    (C a * X + C b) * (C c * X + C d) =
      C (a * c) * X ^ 2 + C ((a + b) * (c + d) - a * c - b * d) * X + C (b * d) := by
  simp only [map_add, map_sub, map_mul]
  ring

/-- `circles-of-two`: the rational circles of two under `X^2 + c`. -/
theorem circles_of_two (x y c : ℚ) (h : x ≠ y) :
    (x ^ 2 + c = y ∧ y ^ 2 + c = x) ↔ (x + y = -1 ∧ c = -(x ^ 2 + x + 1)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (x - y) * (x + y + 1) = 0 := by linear_combination h1 - h2
    have h4 : x + y + 1 = 0 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h)
    exact ⟨by linear_combination h4, by linear_combination h1 + h4⟩
  · rintro ⟨h1, h2⟩
    have hy : y = -1 - x := by linear_combination h1
    subst hy h2
    constructor <;> ring

/-- `eight-return`: `x^2 - 2` has exactly eight real points that return after three steps, and its
fixed points, which are among them, are 2 and -1. -/
theorem eight_return :
    let g : ℝ → ℝ := fun x => x ^ 2 - 2;
    {x : ℝ | g (g (g x)) = x}.ncard = 8 ∧ {x : ℝ | g x = x} = {2, -1} ∧
      {x : ℝ | g x = x} ⊆ {x : ℝ | g (g (g x)) = x} := by
  intro g
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · ext x
    simp only [g, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have : (x - 2) * (x + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> norm_num
  · intro x (hx : g x = x)
    show g (g (g x)) = x
    rw [hx, hx, hx]
  have dbl : ∀ t : ℝ, g (2 * Real.cos t) = 2 * Real.cos (2 * t) := by
    intro t
    simp only [g, Real.cos_two_mul]
    ring
  have sol : ∀ (t : ℝ) (m : ℤ), (8 * t = t + m * (2 * Real.pi) ∨ 8 * t = m * (2 * Real.pi) - t) →
      g (g (g (2 * Real.cos t))) = 2 * Real.cos t := by
    intro t m h
    rw [dbl, dbl, dbl]
    have e : 2 * (2 * (2 * t)) = 8 * t := by ring
    rw [e]
    rcases h with h | h <;> rw [h]
    · rw [Real.cos_add_int_mul_two_pi]
    · rw [Real.cos_int_mul_two_pi_sub]
  set S : Finset ℚ := {0, 2/7, 4/7, 6/7, 2/9, 4/9, 6/9, 8/9} with hS
  set T : Finset ℝ := S.image (fun q : ℚ => 2 * Real.cos (Real.pi * q)) with hT
  have hTcard : T.card = 8 := by
    rw [hT, Finset.card_image_of_injOn]
    · rw [hS]; decide +kernel
    · intro p hp q hq hpq
      have mem : ∀ r ∈ S, Real.pi * (r : ℝ) ∈ Set.Icc 0 Real.pi := by
        intro r hr
        have h01 : ∀ r ∈ S, 0 ≤ r ∧ r ≤ 1 := by
          rw [hS]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
        have h0 : (0 : ℝ) ≤ r := by exact_mod_cast (h01 r hr).1
        have h1 : (r : ℝ) ≤ 1 := by exact_mod_cast (h01 r hr).2
        exact ⟨mul_nonneg Real.pi_pos.le h0, mul_le_of_le_one_right Real.pi_pos.le h1⟩
      have hc : Real.cos (Real.pi * p) = Real.cos (Real.pi * q) := by
        simpa using hpq
      have := Real.injOn_cos (mem p hp) (mem q hq) hc
      exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero this
  set P : ℝ[X] := ((X ^ 2 - 2) ^ 2 - 2) ^ 2 - 2 - X with hP
  have hdeg : P.natDegree = 8 := by
    rw [hP]
    compute_degree!
  have hP0 : P ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hmem : ∀ x : ℝ, g (g (g x)) = x ↔ x ∈ P.roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp [hP, g, IsRoot, sub_eq_zero]
  have hset : {x : ℝ | g (g (g x)) = x} = (P.roots.toFinset : Set ℝ) := by
    ext x
    exact hmem x
  have hle : P.roots.toFinset.card ≤ 8 :=
    (Multiset.toFinset_card_le _).trans (hdeg ▸ card_roots' P)
  have hsub : T ⊆ P.roots.toFinset := by
    intro x hx
    rw [← hmem]
    rw [hT, Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    have mk : ∀ (r : ℚ) (m : ℤ), (7 * r = 2 * m ∨ 9 * r = 2 * m) →
        g (g (g (2 * Real.cos (Real.pi * r)))) = 2 * Real.cos (Real.pi * r) := by
      intro r m h
      refine sol _ m ?_
      rcases h with h | h
      · have h' : (7 : ℝ) * r = 2 * m := by exact_mod_cast h
        left; linear_combination Real.pi * h'
      · have h' : (9 : ℝ) * r = 2 * m := by exact_mod_cast h
        right; linear_combination Real.pi * h'
    rw [hS] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mk _ 0 (Or.inl (by norm_num))
    · exact mk _ 1 (Or.inl (by norm_num))
    · exact mk _ 2 (Or.inl (by norm_num))
    · exact mk _ 3 (Or.inl (by norm_num))
    · exact mk _ 1 (Or.inr (by norm_num))
    · exact mk _ 2 (Or.inr (by norm_num))
    · exact mk _ 3 (Or.inr (by norm_num))
    · exact mk _ 4 (Or.inr (by norm_num))
  have heq : T = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (hTcard ▸ hle)
  rw [hset, Set.ncard_coe_finset, ← heq, hTcard]

end Arche.Lessons.Claims.PC4
