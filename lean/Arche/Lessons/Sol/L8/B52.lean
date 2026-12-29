import Mathlib

/-!
Certificates of worked solutions of the exercises on checking on generators.
-/

namespace Arche.Lessons.Sol.L8.B52

open Equiv Matrix
open scoped MatrixGroups Pointwise

/-! ### Problem 2 -/

theorem comm_of_card_lt_six (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    Commute a b := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hcyc : ∀ p : ℕ, p.Prime → Nat.card G = p → Commute a b := by
    intro p hp hc
    have : Fact p.Prime := ⟨hp⟩
    have := isCyclic_of_prime_card hc
    let := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with h1 | h2 | h3 | h4 | h5
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  · exact hcyc 2 Nat.prime_two h2
  · exact hcyc 3 Nat.prime_three h3
  · have h4' : Nat.card G = 2 ^ 2 := h4
    let := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) h4'
    exact mul_comm a b
  · exact hcyc 5 Nat.prime_five h5

/-- `x.tech.check-on-generators.02.solution` -/
theorem commute_with_powers :
    (∀ (G : Type*) [Group G] (a b : G), Commute a (b ^ 2) → Commute a (b ^ 3) → Commute a b) ∧
    (¬ ∀ (G : Type) [Group G] (a b : G), Commute a (b ^ 2) → Commute a (b ^ 4) → Commute a b) ∧
    (∀ (G : Type*) [Group G] (b : G),
      Subgroup.closure ({b ^ 2, b ^ 4} : Set G) = Subgroup.zpowers (b ^ 2)) ∧
    (let a : Perm (Fin 3) := swap 0 2
     let b : Perm (Fin 3) := swap 0 1
     b ^ 2 = 1 ∧ b ^ 4 = 1 ∧ Commute a (b ^ 2) ∧ Commute a (b ^ 4) ∧
       a * b = c[0, 1, 2] ∧ b * a = c[0, 2, 1] ∧ a * b ≠ b * a ∧
       b ∉ Subgroup.closure ({b ^ 2, b ^ 4} : Set (Perm (Fin 3)))) ∧
    (∀ (G : Type*) [CommGroup G] (a b : G), Commute a b) ∧
    (Nat.card (Perm (Fin 3)) = 6 ∧
      ∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, Commute a b) ∧
    (∀ (G : Type*) [Group G] (a b : G) (k l : ℤ), Int.gcd k l = 1 →
      Commute a (b ^ k) → Commute a (b ^ l) →
        Commute a b ∧ ∃ x y : ℤ, b = (b ^ k) ^ x * (b ^ l) ^ y) := by
  have h4 : ∀ (G : Type) [Group G] (b : G), b ^ 4 = (b ^ 2) ^ 2 := fun G _ b => by
    rw [← pow_mul]
  refine ⟨?_, ?_, ?_, ?_, fun G _ a b => Commute.all a b,
    ⟨by rw [Nat.card_eq_fintype_card]; rfl, fun G _ _ h a b => comm_of_card_lt_six G h a b⟩, ?_⟩
  · intro G _ a b h2 h3
    have := h3.mul_right h2.inv_right
    have e : b ^ 3 * (b ^ 2)⁻¹ = b := by
      rw [pow_succ' b 2, mul_inv_cancel_right]
    rwa [e] at this
  · intro h
    have := h (Perm (Fin 3)) (swap 0 2) (swap 0 1) (by unfold Commute SemiconjBy; decide)
      (by unfold Commute SemiconjBy; decide)
    revert this
    unfold Commute SemiconjBy
    decide
  · intro G _ b
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.mem_zpowers _
      · have e : b ^ 4 = (b ^ 2) ^ 2 := by rw [← pow_mul]
        rw [e]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
    · rw [Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_insert _ _)
  · intro a b
    have hb2 : b ^ 2 = 1 := by decide
    have hb4 : b ^ 4 = 1 := by decide
    refine ⟨hb2, hb4, by rw [hb2]; exact Commute.one_right a,
      by rw [hb4]; exact Commute.one_right a, by decide, by decide, by decide, ?_⟩
    intro hm
    have : Subgroup.closure ({b ^ 2, b ^ 4} : Set (Perm (Fin 3))) = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff, hb2, hb4]
      simp
    rw [this, Subgroup.mem_bot] at hm
    exact absurd hm (by decide)
  · intro G _ a b k l hg hk hl
    have e : b = (b ^ k) ^ Int.gcdA k l * (b ^ l) ^ Int.gcdB k l := by
      rw [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, ← Int.gcd_eq_gcd_ab, hg]
      simp
    refine ⟨?_, _, _, e⟩
    have := (hk.zpow_right (Int.gcdA k l)).mul_right (hl.zpow_right (Int.gcdB k l))
    rwa [← e] at this

/-! ### Problem 3 -/

theorem small_generated_by_order_three (G : Type*) [Group G] [Finite G] (h : Nat.card G < 12)
    (S : Set G) (hS : ∀ s ∈ S, orderOf s = 3) (htop : Subgroup.closure S = ⊤)
    (g : G) (hg : g ≠ 1) : orderOf g = 3 := by
  have of_cube : g ^ 3 = 1 → orderOf g = 3 := fun h3 => orderOf_eq_prime h3 hg
  have hne : S.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro he
    rw [he, Subgroup.closure_empty] at htop
    have : g ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top g
    exact hg (Subgroup.mem_bot.1 this)
  obtain ⟨s, hs⟩ := hne
  have h3 : 3 ∣ Nat.card G := hS s hs ▸ orderOf_dvd_natCard s
  have hpos : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 3 ∨ Nat.card G = 6 ∨ Nat.card G = 9 := by omega
  rcases this with hc | hc | hc
  · exact of_cube (hc ▸ pow_card_eq_one')
  · exfalso
    have hK : Nat.card (Subgroup.zpowers s) = 3 := by rw [Nat.card_zpowers, hS s hs]
    have hi : (Subgroup.zpowers s).index = 2 := by
      have := (Subgroup.zpowers s).card_mul_index
      rw [hK, hc] at this
      omega
    have := Subgroup.normal_of_index_eq_two hi
    have hle : Subgroup.closure S ≤ Subgroup.zpowers s := by
      rw [Subgroup.closure_le]
      intro t ht
      have ht3 : t ^ 3 = 1 := hS t ht ▸ pow_orderOf_eq_one t
      have ht2 : t ^ 2 ∈ Subgroup.zpowers s := Subgroup.sq_mem_of_index_two hi t
      have : t = (t ^ 2)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← pow_succ', ht3]
      rw [SetLike.mem_coe, this]
      exact inv_mem ht2
    rw [htop, top_le_iff] at hle
    rw [hle, Subgroup.card_top, hc] at hK
    omega
  · have hc' : Nat.card G = 3 ^ 2 := hc
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let := IsPGroup.commGroupOfCardEqPrimeSq (p := 3) hc'
    apply of_cube
    have hle : Subgroup.closure S ≤ (powMonoidHom 3 : G →* G).ker := by
      rw [Subgroup.closure_le]
      intro t ht
      exact hS t ht ▸ pow_orderOf_eq_one t
    rw [htop] at hle
    exact hle (Subgroup.mem_top g)

/-- `x.tech.check-on-generators.03.solution` (not listed: see the problems file) -/
theorem generated_by_order_three :
    (¬ ∀ (G : Type) [Group G] (S : Set G), (∀ s ∈ S, orderOf s = 3) → Subgroup.closure S = ⊤ →
      ∀ g : G, g ≠ 1 → orderOf g = 3) ∧
    (let x : Perm (Fin 4) := c[0, 1, 2]
     let y : Perm (Fin 4) := c[0, 1, 3]
     x * y = swap 0 2 * swap 1 3 ∧ orderOf x = 3 ∧ orderOf y = 3 ∧ orderOf (x * y) = 2 ∧
       Subgroup.closure ({x, y} : Set (Perm (Fin 4))) = alternatingGroup (Fin 4)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → ∀ S : Set G,
      (∀ s ∈ S, orderOf s = 3) → Subgroup.closure S = ⊤ → ∀ g : G, g ≠ 1 → orderOf g = 3) := by
  have key : (let x : Perm (Fin 4) := c[0, 1, 2]
     let y : Perm (Fin 4) := c[0, 1, 3]
     x * y = swap 0 2 * swap 1 3 ∧ orderOf x = 3 ∧ orderOf y = 3 ∧ orderOf (x * y) = 2 ∧
       Subgroup.closure ({x, y} : Set (Perm (Fin 4))) = alternatingGroup (Fin 4)) := by
    intro x y
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hx : orderOf x = 3 := orderOf_eq_prime (by decide) (by decide)
    have hy : orderOf y = 3 := orderOf_eq_prime (by decide) (by decide)
    have hxy : orderOf (x * y) = 2 := orderOf_eq_prime (by decide) (by decide)
    refine ⟨by decide, hx, hy, hxy, ?_⟩
    set H := Subgroup.closure ({x, y} : Set (Perm (Fin 4))) with hH
    have mx : x ∈ H := Subgroup.subset_closure (by simp)
    have my : y ∈ H := Subgroup.subset_closure (by simp)
    have hle : H ≤ alternatingGroup (Fin 4) := by
      rw [hH, Subgroup.closure_le]
      rintro z (rfl | rfl) <;> (rw [SetLike.mem_coe, Perm.mem_alternatingGroup]; decide)
    have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup]; simp [Nat.factorial]
    have hdvd : Nat.card H ∣ 12 := hA ▸ Subgroup.card_dvd_of_le hle
    let L : Finset (Perm (Fin 4)) := {1, x, x * x, y, y * y, x * y, x * (x * y)}
    have hL : (L : Set (Perm (Fin 4))) ⊆ (H : Set (Perm (Fin 4))) := by
      intro z hz
      simp only [L, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [one_mem H, mx, mul_mem mx mx, my, mul_mem my my, mul_mem mx my,
        mul_mem mx (mul_mem mx my)]
    have h7 : 7 ≤ Nat.card H := by
      have hc : L.card = 7 := by decide
      have := Set.ncard_le_ncard hL (Set.toFinite _)
      rw [Set.ncard_coe_finset, hc] at this
      rwa [← Nat.card_coe_set_eq] at this
    have h12 : Nat.card H = 12 := by
      have h1 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases hn : Nat.card H <;> omega
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hA, h12])
  refine ⟨?_, key, fun G _ _ h S hS htop g hg => small_generated_by_order_three G h S hS htop g hg⟩
  intro h
  obtain ⟨-, hx, hy, hxy, hcl⟩ := key
  set x : Perm (Fin 4) := c[0, 1, 2]
  set y : Perm (Fin 4) := c[0, 1, 3]
  set H := Subgroup.closure ({x, y} : Set (Perm (Fin 4))) with hH
  have mx : x ∈ H := Subgroup.subset_closure (by simp)
  have my : y ∈ H := Subgroup.subset_closure (by simp)
  have htop : Subgroup.closure (((↑) : H → Perm (Fin 4)) ⁻¹' {x, y}) = ⊤ :=
    Subgroup.closure_closure_coe_preimage
  have := h H _ (fun s hs => by
    rw [← Subgroup.orderOf_coe]
    rcases hs with hs | hs
    · rw [hs, hx]
    · rw [Set.mem_singleton_iff.1 hs, hy]) htop ⟨x * y, mul_mem mx my⟩
    (fun hc => by
      have : x * y = 1 := congrArg Subtype.val hc
      rw [this, orderOf_one] at hxy
      omega)
  rw [Subgroup.orderOf_mk, hxy] at this
  omega

/-! ### Problem 4 -/

/-- `x.tech.check-on-generators.04.solution` -/
theorem homs_s3_c6 :
    Nat.card (Perm (Fin 3) →* Multiplicative (ZMod 6)) = 2 ∧
    Subgroup.closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) = ⊤ ∧
    (swap 1 2 : Perm (Fin 3)) = swap 0 2 * swap 0 1 * (swap 0 2)⁻¹ ∧
    (∃ f : Perm (Fin 3) →* Multiplicative (ZMod 6), f ≠ 1 ∧
      ∀ σ, f σ = if Perm.sign σ = 1 then 1 else Multiplicative.ofAdd (3 : ZMod 6)) := by
  have hgen : Subgroup.closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro σ h
    clear h
    have h1 : (swap 0 1 : Perm (Fin 3)) ∈
        Subgroup.closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (by simp)
    have h2 : (swap 1 2 : Perm (Fin 3)) ∈
        Subgroup.closure ({swap 0 1, swap 1 2} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (by simp)
    have hσ : σ = 1 ∨ σ = swap 0 1 ∨ σ = swap 1 2 ∨ σ = swap 0 1 * swap 1 2 ∨
        σ = swap 1 2 * swap 0 1 ∨ σ = swap 0 1 * swap 1 2 * swap 0 1 := by
      revert σ; decide
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [one_mem _, h1, h2, mul_mem h1 h2, mul_mem h2 h1, mul_mem (mul_mem h1 h2) h1]
  have hconj : (swap 1 2 : Perm (Fin 3)) = swap 0 2 * swap 0 1 * (swap 0 2)⁻¹ := by decide
  have h3 : Multiplicative.ofAdd (3 : ZMod 6) * Multiplicative.ofAdd (3 : ZMod 6) = 1 := by decide
  let e : ℤˣ →* Multiplicative (ZMod 6) :=
    { toFun := fun u => if u = 1 then 1 else Multiplicative.ofAdd (3 : ZMod 6)
      map_one' := ite_eq_left rfl
      map_mul' := fun u v => by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;>
          simp [show (-1 : ℤˣ) ≠ 1 by decide, h3] }
  let f : Perm (Fin 3) →* Multiplicative (ZMod 6) := e.comp Perm.sign
  have hf01 : f (swap 0 1) = Multiplicative.ofAdd (3 : ZMod 6) := by
    change e (Perm.sign (swap (0 : Fin 3) 1)) = _
    rw [Perm.sign_swap (by decide)]
    rfl
  have hf : f ≠ 1 := by
    intro h
    rw [h, MonoidHom.one_apply] at hf01
    exact absurd hf01 (by decide)
  refine ⟨?_, hgen, hconj, f, hf, fun σ => rfl⟩
  have all : ∀ g : Perm (Fin 3) →* Multiplicative (ZMod 6), g = 1 ∨ g = f := by
    intro g
    have heq : g (swap 1 2) = g (swap 0 1) := by
      rw [hconj, map_mul, map_mul, map_inv, mul_comm (g (swap 0 2)), mul_inv_cancel_right]
    have hsq : g (swap 0 1) * g (swap 0 1) = 1 := by
      rw [← map_mul, Equiv.swap_mul_self, map_one]
    have hy : ∀ z : Multiplicative (ZMod 6), z * z = 1 → z = 1 ∨ z = Multiplicative.ofAdd 3 := by
      decide
    have det : ∀ k : Perm (Fin 3) →* Multiplicative (ZMod 6),
        g (swap 0 1) = k (swap 0 1) → g (swap 1 2) = k (swap 1 2) → g = k := by
      intro k a b
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro x (rfl | hx)
      · exact a
      · rw [Set.mem_singleton_iff.1 hx]; exact b
    have hf12 : f (swap 1 2) = Multiplicative.ofAdd (3 : ZMod 6) := by
      change e (Perm.sign (swap (1 : Fin 3) 2)) = _
      rw [Perm.sign_swap (by decide)]
      rfl
    rcases hy _ hsq with h | h
    · exact Or.inl (det 1 (by simpa using h) (by simpa using heq.trans h))
    · exact Or.inr (det f (h.trans hf01.symm) (heq.trans (h.trans hf12.symm)))
  rw [Nat.card_eq_two_iff]
  refine ⟨1, f, Ne.symm hf, ?_⟩
  ext g
  simp [all g]

/-! ### Problem 5 -/

def E12 (t : ℤ) : SL(2, ℤ) := ⟨!![1, t; 0, 1], by simp [det_fin_two]⟩
def E21 (t : ℤ) : SL(2, ℤ) := ⟨!![1, 0; t, 1], by simp [det_fin_two]⟩
def P : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩
def Q : SL(2, ℤ) := ⟨!![1, 3; 2, 7], by simp [det_fin_two]⟩

def Gam : Subgroup SL(2, ℤ) where
  carrier := {g | Even (g.1 1 0)}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] at *
    exact (hx.mul_right _).add (hy.mul_left _)
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two] at *
    simpa using hx

/-- `x.tech.check-on-generators.05.solution` -/
theorem which_matrices :
    let H := Subgroup.closure ({E12 1, E21 2} : Set SL(2, ℤ))
    E12 1 ^ 3 = E12 3 ∧ E21 2 * E12 3 = Q ∧ Q ∈ H ∧ P ∉ H ∧ E21 1 ∉ H := by
  intro H
  have h1 : E12 1 ∈ H := Subgroup.subset_closure (by simp)
  have h2 : E21 2 ∈ H := Subgroup.subset_closure (by simp)
  have e1 : E12 1 ^ 3 = E12 3 := by
    apply Subtype.ext
    decide
  have e2 : E21 2 * E12 3 = Q := by
    apply Subtype.ext
    decide
  have hle : H ≤ Gam := by
    change Subgroup.closure _ ≤ Gam
    rw [Subgroup.closure_le]
    rintro x (rfl | hx)
    · change Even ((E12 1).1 1 0)
      simp [E12]
    · rw [Set.mem_singleton_iff.1 hx]
      change Even ((E21 2).1 1 0)
      simp [E21]
  refine ⟨e1, e2, e2 ▸ mul_mem h2 (e1 ▸ pow_mem h1 3), fun h => ?_, fun h => ?_⟩
  · have : Even (P.1 1 0) := hle h
    simp [P] at this
  · have : Even ((E21 1).1 1 0) := hle h
    simp [E21] at this

/-! ### Problem 6 -/

def dbl (l : List (Fin 2 × Bool)) : List (Fin 2 × Bool) := l.flatMap fun p => [p, p]

theorem dbl_reduced : ∀ l : List (Fin 2 × Bool), FreeGroup.IsReduced l →
    FreeGroup.IsReduced (dbl l)
  | [], _ => by simp [dbl]
  | [p], _ => by simp [dbl, FreeGroup.IsReduced]
  | p :: q :: l, h => by
    rw [FreeGroup.isReduced_cons_cons] at h
    have ih := dbl_reduced (q :: l) h.2
    have e : dbl (p :: q :: l) = p :: p :: q :: (q :: dbl l) := by simp [dbl]
    have e' : dbl (q :: l) = q :: q :: dbl l := by simp [dbl]
    rw [e, FreeGroup.isReduced_cons_cons, FreeGroup.isReduced_cons_cons, ← e']
    exact ⟨fun _ => rfl, h.1, ih⟩

def sqHom : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift fun i => FreeGroup.of i ^ 2

theorem sqHom_mk (l : List (Fin 2 × Bool)) : sqHom (FreeGroup.mk l) = FreeGroup.mk (dbl l) := by
  induction l with
  | nil => exact map_one _
  | cons p l ih =>
    have e : FreeGroup.mk (p :: l) = FreeGroup.mk [p] * FreeGroup.mk l := by
      rw [FreeGroup.mul_mk]; rfl
    have e' : FreeGroup.mk (dbl (p :: l)) =
        FreeGroup.mk [p] * FreeGroup.mk [p] * FreeGroup.mk (dbl l) := by
      rw [FreeGroup.mul_mk, FreeGroup.mul_mk]; simp [dbl]
    rw [e, e', map_mul, ih]
    congr 1
    obtain ⟨i, s⟩ := p
    cases s
    · have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h, map_inv, sqHom, FreeGroup.lift_apply_of, pow_two, _root_.mul_inv_rev]
    · have h : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [h, sqHom, FreeGroup.lift_apply_of, pow_two]

/-- `x.tech.check-on-generators.06.solution` -/
theorem not_in_squares :
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    let H := Subgroup.closure ({a ^ 2, b ^ 2} : Set (FreeGroup (Fin 2)))
    a * b ^ 2 * a⁻¹ ∉ H ∧
    (∃ φ : FreeGroup (Fin 2) →* Perm (Fin 4), φ a = swap 0 1 ∧ φ b = c[0, 1, 2, 3] ∧
      φ (a ^ 2) = 1 ∧ φ (b ^ 2) = swap 0 2 * swap 1 3 ∧
      φ (a * b ^ 2 * a⁻¹) = swap 1 2 * swap 0 3) ∧
    (∀ x ∈ H, ∃ l : List (Fin 2 × Bool), FreeGroup.IsReduced l ∧
      x.toWord = l.flatMap fun p => [p, p]) ∧
    (a * b ^ 2 * a⁻¹).toWord = [(0, true), (1, true), (1, true), (0, false)] := by
  intro a b H
  let φ : FreeGroup (Fin 2) →* Perm (Fin 4) := FreeGroup.lift ![swap 0 1, c[0, 1, 2, 3]]
  have ha : φ a = swap 0 1 := by simp [φ, a]
  have hb : φ b = c[0, 1, 2, 3] := by simp [φ, b]
  have ha2 : φ (a ^ 2) = 1 := by rw [map_pow, ha]; decide
  have hb2 : φ (b ^ 2) = swap 0 2 * swap 1 3 := by rw [map_pow, hb]; decide
  have hw : φ (a * b ^ 2 * a⁻¹) = swap 1 2 * swap 0 3 := by
    rw [map_mul, map_mul, map_inv, ha, hb2]; decide
  have hnot : a * b ^ 2 * a⁻¹ ∉ H := by
    intro h
    let k : Perm (Fin 4) := swap 0 2 * swap 1 3
    have hle : H ≤ (Subgroup.zpowers k).comap φ := by
      change Subgroup.closure _ ≤ _
      rw [Subgroup.closure_le]
      rintro x (rfl | hx)
      · rw [SetLike.mem_coe, Subgroup.mem_comap, ha2]; exact one_mem _
      · rw [Set.mem_singleton_iff.1 hx, SetLike.mem_coe, Subgroup.mem_comap, hb2]
        exact Subgroup.mem_zpowers _
    have hm := hle h
    rw [Subgroup.mem_comap, hw] at hm
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hm
    have hk : k ^ (2 : ℤ) = 1 := by decide
    rw [← Int.emod_add_mul_ediv n 2, _root_.zpow_add, _root_.zpow_mul, hk, _root_.one_zpow, mul_one] at hn
    rcases Int.emod_two_eq_zero_or_one n with h0 | h0
    · rw [h0, zpow_zero] at hn
      exact absurd hn (by decide)
    · rw [h0, zpow_one] at hn
      exact absurd hn (by decide)
  refine ⟨hnot, ⟨φ, ha, hb, ha2, hb2, hw⟩, fun x hx => ?_, by decide⟩
  have hle : H ≤ sqHom.range := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro y (rfl | hy)
    · exact ⟨a, by simp [sqHom, a]⟩
    · rw [Set.mem_singleton_iff.1 hy]; exact ⟨b, by simp [sqHom, b]⟩
  obtain ⟨y, rfl⟩ := hle hx
  refine ⟨y.toWord, FreeGroup.isReduced_toWord, ?_⟩
  have := sqHom_mk y.toWord
  rw [FreeGroup.mk_toWord] at this
  rw [this, FreeGroup.toWord_mk]
  exact (dbl_reduced _ FreeGroup.isReduced_toWord).reduce_eq

/-! ### Problem 7 -/

def U (t : ℚ) : GL (Fin 2) ℚ :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def Y : GL (Fin 2) ℚ :=
  ⟨!![3, 0; 0, 1], !![1/3, 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem U_add (s t : ℚ) : U s * U t = U (s + t) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem U_zpow (n : ℤ) : U 1 ^ n = U n := by
  let f : Multiplicative ℚ →* GL (Fin 2) ℚ := MonoidHom.mk' (fun t => U t.toAdd)
    (fun s t => (U_add _ _).symm)
  have := map_zpow f (Multiplicative.ofAdd (1 : ℚ)) n
  have e : (Multiplicative.ofAdd (1 : ℚ)) ^ n = Multiplicative.ofAdd (n : ℚ) := by
    rw [← ofAdd_zsmul, zsmul_one]
  rw [e] at this
  exact this.symm

theorem U_inj {s t : ℚ} (h : U s = U t) : s = t := by
  have := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
  simpa [U] using this

theorem Y_conj (t : ℚ) : Y * U t * Y⁻¹ = U (3 * t) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Y, Matrix.mul_apply, Fin.sum_univ_two]

theorem Y_conj_inv : Y⁻¹ * U 1 * Y = U (1 / 3) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Y, Matrix.mul_apply, Fin.sum_univ_two]

theorem finite_case (G : Type*) [Group G] (S : Set G) (hS : Subgroup.closure S = ⊤)
    (H : Subgroup G) [Finite H] (h : ∀ s ∈ S, ∀ x ∈ H, s * x * s⁻¹ ∈ H) : H.Normal := by
  have hle : Subgroup.closure S ≤ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.closure_le]
    intro s hs
    let f : H → H := fun x => ⟨s * x * s⁻¹, h s hs x x.2⟩
    have finj : Function.Injective f := fun x y hxy => by
      have := congrArg Subtype.val hxy
      exact Subtype.ext (mul_left_cancel (mul_right_cancel this))
    have fsurj := Finite.surjective_of_injective finj
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx => h s hs x hx, fun hx => ?_⟩
    obtain ⟨y, hy⟩ := fsurj ⟨_, hx⟩
    have := congrArg Subtype.val hy
    have e : (y : G) = x := mul_left_cancel (mul_right_cancel this)
    exact e ▸ y.2
  rw [hS, top_le_iff] at hle
  exact Subgroup.normalizer_eq_top_iff.1 hle

/-- `x.tech.check-on-generators.07.solution` -/
theorem wrong_step :
    let G := Subgroup.closure ({U 1, Y} : Set (GL (Fin 2) ℚ))
    let H := Subgroup.closure ({U 1} : Set (GL (Fin 2) ℚ))
    H ≤ G ∧
    (H : Set (GL (Fin 2) ℚ)) = Set.range (fun t : ℤ => U t) ∧
    (∀ s ∈ ({U 1, Y} : Set (GL (Fin 2) ℚ)), ∀ h ∈ H, s * h * s⁻¹ ∈ H) ∧
    (fun h => U 1 * h * (U 1)⁻¹) '' (H : Set (GL (Fin 2) ℚ)) = H ∧
    (fun h => Y * h * Y⁻¹) '' (H : Set (GL (Fin 2) ℚ)) = Set.range (fun t : ℤ => U (3 * t)) ∧
    (fun h => Y * h * Y⁻¹) '' (H : Set (GL (Fin 2) ℚ)) ≠ H ∧
    Y⁻¹ * U 1 * Y = U (1 / 3) ∧ U (1 / 3) ∉ H ∧
    ¬ (H.subgroupOf G).Normal ∧
    Function.Injective (fun t : ℤ => 3 * t) ∧ (Set.range fun t : ℤ => 3 * t) ≠ Set.univ ∧
    (¬ ∀ (K : Type) [Group K] (S : Set K), Subgroup.closure S = ⊤ → ∀ L : Subgroup K,
      (∀ s ∈ S, ∀ x ∈ L, s * x * s⁻¹ ∈ L) → L.Normal) ∧
    (∀ (K : Type*) [Group K] (s : K) (L : Subgroup K),
      Set.InjOn (fun x => s * x * s⁻¹) L ∧
      Set.BijOn (fun x => s * x * s⁻¹) L ((fun x => s * x * s⁻¹) '' L)) ∧
    (∀ (K : Type*) [Group K] (S : Set K), Subgroup.closure S = ⊤ → ∀ L : Subgroup K,
      S ⊆ Subgroup.normalizer (L : Set K) → L.Normal) ∧
    (∀ (K : Type*) [Group K] (S : Set K), Subgroup.closure S = ⊤ → ∀ L : Subgroup K, Finite L →
      (∀ s ∈ S, ∀ x ∈ L, s * x * s⁻¹ ∈ L) → L.Normal) := by
  intro G H
  have hHG : H ≤ G := Subgroup.closure_mono (by simp)
  have hH : (H : Set (GL (Fin 2) ℚ)) = Set.range (fun t : ℤ => U t) := by
    ext g
    change g ∈ Subgroup.closure ({U 1} : Set (GL (Fin 2) ℚ)) ↔ _
    rw [Subgroup.mem_closure_singleton]
    simp only [U_zpow, Set.mem_range]
  have memH : ∀ g, g ∈ H ↔ ∃ t : ℤ, U t = g := fun g => by
    rw [← SetLike.mem_coe, hH, Set.mem_range]
  have hU : U 1 ∈ H := Subgroup.subset_closure (Set.mem_singleton _)
  have incl : ∀ s ∈ ({U 1, Y} : Set (GL (Fin 2) ℚ)), ∀ h ∈ H, s * h * s⁻¹ ∈ H := by
    rintro s (rfl | hs) h hh
    · exact mul_mem (mul_mem hU hh) (inv_mem hU)
    · rw [Set.mem_singleton_iff.1 hs]
      obtain ⟨t, rfl⟩ := (memH h).1 hh
      rw [Y_conj, memH]
      exact ⟨3 * t, by push_cast; rfl⟩
  have imX : (fun h => U 1 * h * (U 1)⁻¹) '' (H : Set (GL (Fin 2) ℚ)) = H := by
    apply Set.Subset.antisymm
    · rintro _ ⟨h, hh, rfl⟩
      exact incl _ (Set.mem_insert _ _) h hh
    · intro h hh
      refine ⟨(U 1)⁻¹ * h * U 1, mul_mem (mul_mem (inv_mem hU) hh) hU, ?_⟩
      group
  have imY : (fun h => Y * h * Y⁻¹) '' (H : Set (GL (Fin 2) ℚ))
      = Set.range (fun t : ℤ => U (3 * t)) := by
    rw [hH, ← Set.range_comp]
    congr 1
    funext t
    exact Y_conj t
  have third : U (1 / 3) ∉ H := by
    intro h
    obtain ⟨t, ht⟩ := (memH _).1 h
    have := U_inj ht
    have h3 : (3 * t : ℚ) = 1 := by rw [this]; norm_num
    have : 3 * t = 1 := by exact_mod_cast h3
    omega
  have ne : (fun h => Y * h * Y⁻¹) '' (H : Set (GL (Fin 2) ℚ)) ≠ H := by
    intro h
    have : U 1 ∈ (fun h => Y * h * Y⁻¹) '' (H : Set (GL (Fin 2) ℚ)) := by rw [h]; exact hU
    rw [imY] at this
    obtain ⟨t, ht⟩ := this
    have := U_inj ht
    have : 3 * t = 1 := by exact_mod_cast this
    omega
  have nn : ¬ (H.subgroupOf G).Normal := by
    intro hn
    have mU : U 1 ∈ G := hHG hU
    have mY : Y ∈ G := Subgroup.subset_closure (by simp)
    have := hn.conj_mem ⟨U 1, mU⟩ (Subgroup.mem_subgroupOf.2 hU) ⟨Y, mY⟩⁻¹
    rw [Subgroup.mem_subgroupOf] at this
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, inv_inv] at this
    rw [Y_conj_inv] at this
    exact third this
  have nall : ¬ ∀ (K : Type) [Group K] (S : Set K), Subgroup.closure S = ⊤ → ∀ L : Subgroup K,
      (∀ s ∈ S, ∀ x ∈ L, s * x * s⁻¹ ∈ L) → L.Normal := by
    intro h
    refine nn (h G (((↑) : G → GL (Fin 2) ℚ) ⁻¹' {U 1, Y})
      Subgroup.closure_closure_coe_preimage (H.subgroupOf G) ?_)
    intro s hs x hx
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact incl s.1 hs x.1 hx
  refine ⟨hHG, hH, incl, imX, imY, ne, Y_conj_inv, third, nn,
    fun x y h => by simpa using h, ?_, nall, ?_, ?_, fun K _ S hS L _ h => finite_case K S hS L h⟩
  · intro h
    have : (1 : ℤ) ∈ Set.range (fun t : ℤ => 3 * t) := h ▸ Set.mem_univ _
    obtain ⟨t, ht⟩ := this
    simp only at ht
    omega
  · intro K _ s L
    have inj : Set.InjOn (fun x => s * x * s⁻¹) (L : Set K) := fun x _ y _ h =>
      mul_left_cancel (mul_right_cancel h)
    exact ⟨inj, inj.bijOn_image⟩
  · intro K _ S hS L h
    have hle := (Subgroup.closure_le (Subgroup.normalizer (L : Set K))).2 h
    rw [hS, top_le_iff] at hle
    exact Subgroup.normalizer_eq_top_iff.1 hle

/-! ### Problem 8 -/

/-- `x.tech.check-on-generators.08.solution` -/
theorem ordering_of_lines :
    (∀ (G : Type*) [Group G] [Finite G] (T S : Set G), Subgroup.closure T = ⊤ →
      (∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ Subgroup.closure S) →
      let N := Subgroup.closure S
      (∀ t ∈ T,
        (∃ K : Subgroup G, (K : Set G) = {n | n ∈ N ∧ t * n * t⁻¹ ∈ N} ∧ S ⊆ K ∧ K = N) ∧
        (∀ n ∈ N, t * n * t⁻¹ ∈ N) ∧
        Nat.card ((fun n => t * n * t⁻¹) '' (N : Set G)) = Nat.card N ∧
        (fun n => t * n * t⁻¹) '' (N : Set G) = N ∧
        t ∈ Subgroup.normalizer (N : Set G)) ∧
      Subgroup.normalizer (N : Set G) = ⊤ ∧
      (∀ g : G, (fun n => g * n * g⁻¹) '' (N : Set G) = N) ∧ N.Normal ∧
      (Submonoid.closure S = N.toSubmonoid)) ∧
    (∃ (T S : Set (Perm (Fin 3))), Subgroup.closure T = ⊤ ∧
      (∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ Subgroup.closure S) ∧
      ¬ T ⊆ {g | ∀ s ∈ S, g * s * g⁻¹ ∈ S}) ∧
    ((swap 0 1 : Perm (Fin 4)) * (swap 0 2 * swap 1 3) * (swap 0 1)⁻¹ = swap 0 3 * swap 1 2 ∧
      (swap 0 3 * swap 1 2 : Perm (Fin 4)) ≠ swap 0 2 * swap 1 3 ∧
      (alternatingGroup (Fin 4)).Normal ∧
      (swap 0 2 * swap 1 3 : Perm (Fin 4)) ∈ alternatingGroup (Fin 4) ∧
      (swap 0 3 * swap 1 2 : Perm (Fin 4)) ∈ alternatingGroup (Fin 4)) ∧
    (¬ ∀ (G : Type) [Group G] (S : Set G),
      Submonoid.closure S = (Subgroup.closure S).toSubmonoid) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ T S hT h N
    have main : ∀ t ∈ T,
        (∃ K : Subgroup G, (K : Set G) = {n | n ∈ N ∧ t * n * t⁻¹ ∈ N} ∧ S ⊆ K ∧ K = N) ∧
        (∀ n ∈ N, t * n * t⁻¹ ∈ N) ∧
        Nat.card ((fun n => t * n * t⁻¹) '' (N : Set G)) = Nat.card N ∧
        (fun n => t * n * t⁻¹) '' (N : Set G) = N ∧
        t ∈ Subgroup.normalizer (N : Set G) := by
      intro t ht
      let K : Subgroup G := N ⊓ N.comap (MulAut.conj t).toMonoidHom
      have hK : (K : Set G) = {n | n ∈ N ∧ t * n * t⁻¹ ∈ N} := by
        ext n
        exact Iff.rfl
      have hSK : S ⊆ K := fun s hs => ⟨Subgroup.subset_closure hs, h t ht s hs⟩
      have hKN : K = N := le_antisymm inf_le_left ((Subgroup.closure_le K).2 hSK)
      have into : ∀ n ∈ N, t * n * t⁻¹ ∈ N := fun n hn => by
        rw [← hKN] at hn
        exact hn.2
      have inj : Function.Injective (fun n : G => t * n * t⁻¹) := fun x y hxy =>
        mul_left_cancel (mul_right_cancel hxy)
      have card : Nat.card ((fun n => t * n * t⁻¹) '' (N : Set G)) = Nat.card N :=
        Nat.card_image_of_injective inj _
      have onto : (fun n => t * n * t⁻¹) '' (N : Set G) = N := by
        apply Set.eq_of_subset_of_ncard_le
        · rintro _ ⟨n, hn, rfl⟩
          exact into n hn
        · rw [Set.ncard_image_of_injective _ inj]
        · exact Set.toFinite _
      refine ⟨⟨K, hK, hSK, hKN⟩, into, card, onto, ?_⟩
      rw [Subgroup.mem_normalizer_iff]
      intro n
      refine ⟨into n, fun hn => ?_⟩
      have : t * n * t⁻¹ ∈ (fun n => t * n * t⁻¹) '' (N : Set G) := by rw [onto]; exact hn
      obtain ⟨m, hm, e⟩ := this
      exact inj e ▸ hm
    have top : Subgroup.normalizer (N : Set G) = ⊤ := by
      rw [eq_top_iff, ← hT, Subgroup.closure_le]
      exact fun t ht => (main t ht).2.2.2.2
    have nor : N.Normal := Subgroup.normalizer_eq_top_iff.1 top
    refine ⟨main, top, fun g => ?_, nor, ?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨n, hn, rfl⟩
        exact nor.conj_mem n hn g
      · intro n hn
        refine ⟨g⁻¹ * n * g, ?_, by group⟩
        simpa using nor.conj_mem n hn g⁻¹
    · exact (Subgroup.closure_toSubmonoid_of_isOfFinOrder
        (fun s _ => isOfFinOrder_of_finite s)).symm
  · refine ⟨Set.univ, {c[0, 1, 2]}, Subgroup.closure_univ, ?_, ?_⟩
    · intro t _ s hs
      rw [Set.mem_singleton_iff.1 hs]
      have hcase : ∀ t : Perm (Fin 3), t * c[0, 1, 2] * t⁻¹ = c[0, 1, 2] ∨
          t * c[0, 1, 2] * t⁻¹ = c[0, 1, 2] ^ 2 := by decide
      have m : (c[0, 1, 2] : Perm (Fin 3)) ∈ Subgroup.closure {c[0, 1, 2]} :=
        Subgroup.subset_closure rfl
      rcases hcase t with e | e
      · rw [e]; exact m
      · rw [e]; exact pow_mem m 2
    · intro h
      have := h (Set.mem_univ (swap (0 : Fin 3) 1)) c[0, 1, 2] rfl
      rw [Set.mem_singleton_iff] at this
      exact absurd this (by decide)
  · refine ⟨by decide, by decide, inferInstance, ?_, ?_⟩ <;>
      (rw [Perm.mem_alternatingGroup]; decide)
  · intro h
    have e := h (Multiplicative ℤ) {Multiplicative.ofAdd 1}
    have m : (Multiplicative.ofAdd (1 : ℤ))⁻¹ ∈
        (Subgroup.closure {Multiplicative.ofAdd (1 : ℤ)}).toSubmonoid := by
      change _ ∈ Subgroup.closure _
      exact inv_mem (Subgroup.subset_closure rfl)
    rw [← e, Submonoid.mem_closure_singleton] at m
    obtain ⟨n, hn⟩ := m
    have := congrArg Multiplicative.toAdd hn
    simp at this

/-! ### Problem 9 -/

/-- `x.tech.check-on-generators.09.solution` -/
theorem finite_set_stable :
    (∀ (G X : Type*) [Group G] [MulAction G X] (S : Set G), Subgroup.closure S = ⊤ →
      ∀ A : Set X, A.Finite → (∀ s ∈ S, ∀ a ∈ A, s • a ∈ A) → ∀ g : G, g • A = A) ∧
    (Subgroup.closure {Multiplicative.ofAdd (1 : ℤ)} = ⊤ ∧
      Multiplicative.ofAdd (1 : ℤ) • {n : ℤ | 0 ≤ n} ⊆ {n : ℤ | 0 ≤ n} ∧
      Multiplicative.ofAdd (1 : ℤ) • {n : ℤ | 0 ≤ n} ≠ {n : ℤ | 0 ≤ n}) := by
  have act : ∀ (k n : ℤ), Multiplicative.ofAdd k • n = k + n := fun _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X _ _ S hS A hA h g
    have hle : Subgroup.closure S ≤ MulAction.stabilizer G A := by
      rw [Subgroup.closure_le]
      intro s hs
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
      apply Set.eq_of_subset_of_ncard_le
      · rintro _ ⟨a, ha, rfl⟩
        exact h s hs a ha
      · rw [Set.ncard_smul_set]
      · exact hA
    rw [hS] at hle
    exact MulAction.mem_stabilizer_iff.1 (hle (Subgroup.mem_top g))
  · rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_closure_singleton]
    refine ⟨x.toAdd, ?_⟩
    rw [← ofAdd_zsmul, zsmul_one]
    rfl
  · rintro _ ⟨n, hn, rfl⟩
    change 0 ≤ (1 : ℤ) + n
    change 0 ≤ n at hn
    omega
  · intro h
    have : (0 : ℤ) ∈ Multiplicative.ofAdd (1 : ℤ) • {n : ℤ | 0 ≤ n} := by
      rw [h]; exact le_refl (0 : ℤ)
    obtain ⟨n, hn, e⟩ := this
    change (1 : ℤ) + n = 0 at e
    change 0 ≤ n at hn
    omega

end Arche.Lessons.Sol.L8.B52
