import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
Worked solutions on the dihedral group of order 8 (exercises 04 to 11).

`DihedralGroup 4` has elements `r i` (the rotation `r^i`) and `sr i` (`s r^i`), `i : ZMod 4`.
So `r = r 1`, `s = sr 0`, `r s = sr 3`, `r^2 s = sr 2`, `r^3 s = sr 1`.
The corners `1, 2, 3, 4` of the square are `0, 1, 2, 3 : Fin 4`.
-/

namespace Arche.Lessons.Sol.L8.B16

universe u v

open DihedralGroup Equiv

/-! ### Shared definitions -/

abbrev D := DihedralGroup 4

/-- The quarter turn `(1234)` on the corners. -/
def ρ : Perm (Fin 4) := finRotate 4
/-- The reflection `(12)(34)`. -/
def σ : Perm (Fin 4) := swap 0 1 * swap 2 3

def cornerFun : D → Perm (Fin 4)
  | .r i => ρ ^ i.val
  | .sr i => σ * ρ ^ i.val

/-- The action of `D4` on the corners. -/
def φ : D →* Perm (Fin 4) := MonoidHom.mk' cornerFun (by decide)

lemma φ_inj : Function.Injective φ := by
  have : ∀ a b : D, cornerFun a = cornerFun b → a = b := by decide
  exact fun a b h => this a b h

lemma φ_r : φ (r 1) = ρ := by decide

/-- The ten subgroups of `D4` as finite sets. -/
def tenD : List (Finset D) :=
  [{1}, {1, r 2}, {1, sr 0}, {1, sr 2}, {1, sr 3}, {1, sr 1},
   {1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 3, sr 1}, Finset.univ]

lemma closed_mem_ten : ∀ T ∈ (Finset.univ : Finset D).powerset,
    1 ∈ T → (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) → T ∈ tenD := by
  decide +kernel

lemma ten_closed : ∀ T ∈ tenD, 1 ∈ T ∧ (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) ∧ (∀ a ∈ T, a⁻¹ ∈ T) := by
  decide +kernel

def ofTen (T : Finset D) (h : T ∈ tenD) : Subgroup D where
  carrier := T
  one_mem' := (ten_closed T h).1
  mul_mem' := fun ha hb => (ten_closed T h).2.1 _ ha _ hb
  inv_mem' := fun ha => (ten_closed T h).2.2 _ ha

lemma subgroup_mem_ten (H : Subgroup D) : ∃ T ∈ tenD, (H : Set D) = (T : Set D) := by
  classical
  refine ⟨Finset.univ.filter (· ∈ H), closed_mem_ten _ (by simp) (by simp [H.one_mem]) ?_, by ext; simp⟩
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
  exact H.mul_mem ha hb

/-! ### Exercise 04 -/

def P : Subgroup (Perm (Fin 4)) := Subgroup.closure {ρ, swap 0 2}

lemma P_eq : P = φ.range := by
  apply le_antisymm
  · rw [P, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨r 1, φ_r⟩
    · exact ⟨sr 3, by decide⟩
  · have hr : ρ ∈ P := Subgroup.subset_closure (by simp)
    have hd : swap (0 : Fin 4) 2 ∈ P := Subgroup.subset_closure (by simp)
    have hs : σ ∈ P := by
      have : σ = ρ⁻¹ * swap 0 2 := by decide
      rw [this]; exact P.mul_mem (P.inv_mem hr) hd
    rintro x ⟨g, rfl⟩
    cases g with
    | r i => exact P.pow_mem hr _
    | sr i => exact P.mul_mem hs (P.pow_mem hr _)

/-- The ten subgroups of `P`, as sets of permutations, in the order of the answer. -/
def L : Fin 10 → Finset (Perm (Fin 4)) :=
  ![{1},
    {1, swap 0 2 * swap 1 3},
    {1, swap 0 1 * swap 2 3},
    {1, swap 0 3 * swap 1 2},
    {1, swap 0 2},
    {1, swap 1 3},
    {1, finRotate 4, swap 0 2 * swap 1 3, (finRotate 4)⁻¹},
    {1, swap 0 2 * swap 1 3, swap 0 1 * swap 2 3, swap 0 3 * swap 1 2},
    {1, swap 0 2 * swap 1 3, swap 0 2, swap 1 3},
    {1, finRotate 4, swap 0 2 * swap 1 3, (finRotate 4)⁻¹,
      swap 0 1 * swap 2 3, swap 0 2, swap 0 3 * swap 1 2, swap 1 3}]

/-- Position of `L i` in `tenD`. -/
def idx : Fin 10 → Fin 10 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def TD (i : Fin 10) : Finset D := tenD[(idx i).val]'(by have : tenD.length = 10 := rfl; omega)

lemma L_image : ∀ i, (TD i).image φ = L i := by decide +kernel

lemma TD_mem (i : Fin 10) : TD i ∈ tenD := List.getElem_mem _

lemma TD_surj : ∀ T ∈ tenD, ∃ i, TD i = T := by decide +kernel

lemma L_inj : Function.Injective L := by
  have : ∀ i j, L i = L j → i = j := by decide +kernel
  exact fun i j h => this i j h

lemma subgroups_of_P (H : Subgroup (Perm (Fin 4))) :
    H ≤ P ↔ ∃ i, (H : Set (Perm (Fin 4))) = L i := by
  constructor
  · intro h
    obtain ⟨T, hT, e⟩ := subgroup_mem_ten (H.comap φ)
    obtain ⟨i, rfl⟩ := TD_surj T hT
    refine ⟨i, ?_⟩
    have : (H.comap φ).map φ = H := Subgroup.map_comap_eq_self (by rwa [← P_eq])
    rw [← this, Subgroup.coe_map, e, ← L_image i, Finset.coe_image]
  · rintro ⟨i, e⟩ x hx
    have : x ∈ (L i : Set (Perm (Fin 4))) := e ▸ hx
    rw [← L_image i, Finset.coe_image] at this
    obtain ⟨g, _, rfl⟩ := this
    rw [P_eq]; exact ⟨g, rfl⟩

lemma L_exists (i : Fin 10) : ∃ H : Subgroup (Perm (Fin 4)), (H : Set (Perm (Fin 4))) = L i := by
  refine ⟨(ofTen (TD i) (TD_mem i)).map φ, ?_⟩
  rw [Subgroup.coe_map, ← L_image i, Finset.coe_image]
  rfl

/-- `x.grp.zoo.dihedral-group-of-order-8.04.solution` -/
theorem subgroupsOfSquareGroup :
    Nat.card P = 8 ∧
    (∀ i, ∃ H : Subgroup (Perm (Fin 4)), H ≤ P ∧ (H : Set (Perm (Fin 4))) = L i) ∧
    (∀ H : Subgroup (Perm (Fin 4)), H ≤ P → ∃ i, (H : Set (Perm (Fin 4))) = L i) ∧
    Function.Injective L ∧
    (∀ (H : Subgroup (Perm (Fin 4))) (i : Fin 10), (H : Set (Perm (Fin 4))) = L i →
      ((H.subgroupOf P).Normal ↔ i ∈ ({0, 1, 6, 7, 8, 9} : Finset (Fin 10)))) ∧
    (∀ i j : Fin 10, (L i ⊂ L j ∧ ∀ k, ¬ (L i ⊂ L k ∧ L k ⊂ L j)) ↔
      (i, j) ∈ ([(0,1), (0,2), (0,3), (0,4), (0,5), (2,7), (3,7), (1,7), (1,6), (1,8),
        (4,8), (5,8), (7,9), (6,9), (8,9)] : List (Fin 10 × Fin 10))) ∧
    (∀ (H : Subgroup (Perm (Fin 4))) (i : Fin 10), (H : Set (Perm (Fin 4))) = L i →
      i ∈ ({6, 7, 8} : Finset (Fin 10)) → (H.Normal ↔ i = 7)) := by
  refine ⟨?_, ?_, fun H h => (subgroups_of_P H).1 h, L_inj, ?_, by decide +kernel, ?_⟩
  · rw [P_eq, ← Nat.card_congr (MonoidHom.ofInjective φ_inj).toEquiv, DihedralGroup.nat_card]
  · intro i
    obtain ⟨H, h⟩ := L_exists i
    exact ⟨H, (subgroups_of_P H).2 ⟨i, h⟩, h⟩
  · intro H i h
    have hP : H ≤ P := (subgroups_of_P H).2 ⟨i, h⟩
    have key : (H.subgroupOf P).Normal ↔
        ∀ g : D, ∀ x ∈ L i, φ g * x * (φ g)⁻¹ ∈ L i := by
      have mem : ∀ x, x ∈ H ↔ x ∈ L i := fun x => by
        rw [← SetLike.mem_coe, h, Finset.mem_coe]
      constructor
      · intro hn g x hx
        have hxH := (mem x).2 hx
        have hg : φ g ∈ P := by rw [P_eq]; exact ⟨g, rfl⟩
        have := hn.conj_mem ⟨x, hP hxH⟩ (by simpa [Subgroup.mem_subgroupOf] using hxH) ⟨φ g, hg⟩
        exact (mem _).1 (by simpa [Subgroup.mem_subgroupOf] using this)
      · intro hc
        refine ⟨fun x hx y => ?_⟩
        obtain ⟨g, hg⟩ : (y : Perm (Fin 4)) ∈ φ.range := P_eq ▸ y.2
        rw [Subgroup.mem_subgroupOf] at hx ⊢
        have := hc g x.1 ((mem _).1 hx)
        rw [hg] at this
        exact (mem _).2 this
    have dec : ∀ i : Fin 10, (∀ g : D, ∀ x ∈ L i, φ g * x * (φ g)⁻¹ ∈ L i) ↔
        i ∈ ({0, 1, 6, 7, 8, 9} : Finset (Fin 10)) := by decide +kernel
    exact key.trans (dec i)
  · intro H i h hi
    have mem : ∀ x, x ∈ H ↔ x ∈ L i := fun x => by
      rw [← SetLike.mem_coe, h, Finset.mem_coe]
    have key : H.Normal ↔ ∀ g : Perm (Fin 4), ∀ x ∈ L i, g * x * g⁻¹ ∈ L i :=
      ⟨fun hn g x hx => (mem _).1 (hn.conj_mem _ ((mem _).2 hx) g),
       fun hc => ⟨fun x hx g => (mem _).2 (hc g x ((mem _).1 hx))⟩⟩
    have dec : ∀ i : Fin 10, i ∈ ({6, 7, 8} : Finset (Fin 10)) →
        ((∀ g : Perm (Fin 4), ∀ x ∈ L i, g * x * g⁻¹ ∈ L i) ↔ i = 7) := by decide +kernel
    exact key.trans (dec i hi)

/-! ### Exercise 05 -/

/-- `x.grp.zoo.dihedral-group-of-order-8.05.solution` -/
theorem missingPower :
    let a : D := r 1
    let s : D := sr 0
    s * a ^ 2 * s⁻¹ = (s * a * s⁻¹) * (s * a * s⁻¹) ∧
    s * a * s⁻¹ = a⁻¹ ∧
    (s * a * s⁻¹) * (s * a * s⁻¹) = a ^ (-2 : ℤ) ∧
    a ^ 4 = 1 ∧
    a ^ (-2 : ℤ) = a ^ (-2 : ℤ) * a ^ 4 ∧
    a ^ (-2 : ℤ) * a ^ 4 = a ^ 2 ∧
    (a⁻¹) ^ 2 = a ^ (-2 : ℤ) ∧ a⁻¹ * a⁻¹ = a ^ (-2 : ℤ) ∧
    a ^ 6 = a ^ 2 ∧
    a * a ^ 2 * a⁻¹ = a ^ 2 ∧
    (Subgroup.zpowers (a ^ 2) : Set D) = {1, a ^ 2} ∧
    (Subgroup.zpowers (a ^ 2)).Normal := by
  intro a s
  have hz : ∀ x : D, x ∈ Subgroup.zpowers (a ^ 2) ↔ x = 1 ∨ x = a ^ 2 := by
    intro x
    have ho : orderOf (a ^ 2) = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [← (isOfFinOrder_of_finite (a ^ 2)).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite (a ^ 2)).mem_powers_iff_mem_range_orderOf, ho]
    simp [Finset.range_add_one, or_comm]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ⟨fun n hn g => ?_⟩⟩
  · ext x; simp [hz]
  · rw [hz] at hn ⊢
    have : ∀ g : D, g * a ^ 2 * g⁻¹ = a ^ 2 := by decide
    rcases hn with rfl | rfl
    · left; simp
    · right; exact this g

/-! ### Exercise 06 -/

lemma center_D : ∀ x : D, x ∈ Subgroup.center D ↔ x = 1 ∨ x = r 2 := by
  intro x
  rw [Subgroup.mem_center_iff]
  revert x; decide

lemma card_center : Nat.card (Subgroup.center D) = 2 := by
  have : (Subgroup.center D : Set D) = (({1, r 2} : Finset D) : Set D) := by
    ext x; simp [center_D]
  rw [← SetLike.coe_sort_coe, this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rfl

lemma card_quot : Nat.card (D ⧸ Subgroup.center D) = 4 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center D)
  rw [card_center, DihedralGroup.nat_card] at h
  omega

lemma sq_mem_center (g : D) : g ^ 2 ∈ Subgroup.center D := by
  rw [center_D]; revert g; decide

lemma quot_sq (x : D ⧸ Subgroup.center D) : x ^ 2 = 1 := by
  induction x using QuotientGroup.induction_on with
  | H g => rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact sq_mem_center g

/-- `x.grp.zoo.dihedral-group-of-order-8.06.solution` -/
theorem wrongStepIsThree :
    -- step (1)
    ((Subgroup.center D : Set D) = {1, r 2} ∧ (Subgroup.center D).Normal ∧
      Nat.card (Subgroup.center D) = 2 ∧ Nat.card (D ⧸ Subgroup.center D) = 4) ∧
    -- step (3) is wrong
    (orderOf (r 1 : D) = 4 ∧ orderOf (QuotientGroup.mk (r 1) : D ⧸ Subgroup.center D) = 2 ∧
      (QuotientGroup.mk (r 1) : D ⧸ Subgroup.center D) ^ 2 = 1) ∧
    -- the order of a coset
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal] (g : G),
      (∀ k : ℕ, (QuotientGroup.mk g : G ⧸ N) ^ k = 1 ↔ g ^ k ∈ N) ∧
      orderOf (QuotientGroup.mk g : G ⧸ N) ∣ orderOf g) ∧
    -- step (4)
    (∀ (G : Type v) [Group G] [Finite G], Nat.card G = 4 → ∀ g : G, orderOf g = 4 →
      Subgroup.zpowers g = ⊤ ∧ IsCyclic G) ∧
    -- a group whose central quotient is cyclic is abelian
    (∀ (G : Type u) [Group G], IsCyclic (G ⧸ Subgroup.center G) → ∀ a b : G, a * b = b * a) ∧
    -- the conclusion is false
    (¬ IsCyclic (D ⧸ Subgroup.center D) ∧
      Nonempty (D ⧸ Subgroup.center D ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      ¬ ∀ a b : D, a * b = b * a) := by
  have h4 : orderOf (r 1 : D) = 4 := DihedralGroup.orderOf_r_one
  have h2 : orderOf (QuotientGroup.mk (r 1) : D ⧸ Subgroup.center D) = 2 := by
    refine orderOf_eq_prime (quot_sq _) ?_
    rw [Ne, QuotientGroup.eq_one_iff, center_D]
    decide
  have nc : ¬ IsCyclic (D ⧸ Subgroup.center D) := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
    rw [card_quot] at hg
    have := orderOf_dvd_of_pow_eq_one (quot_sq g)
    rw [hg] at this
    omega
  refine ⟨⟨?_, inferInstance, card_center, card_quot⟩, ⟨h4, h2, quot_sq _⟩, ?_, ?_, ?_, nc, ?_, ?_⟩
  · ext x; simp [center_D]
  · intro G _ N _ g
    refine ⟨fun k => by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff], ?_⟩
    exact orderOf_map_dvd (QuotientGroup.mk' N) g
  · intro G _ _ hG g hg
    have : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hg, hG]
    exact ⟨this, ⟨⟨g, fun x => by
      have hx : x ∈ Subgroup.zpowers g := this ▸ Subgroup.mem_top x
      exact hx⟩⟩⟩
  · intro G _ h a b
    obtain ⟨q, hq⟩ := h.exists_generator
    induction q using QuotientGroup.induction_on with
    | H g =>
      have split : ∀ x : G, ∃ (n : ℤ), ∃ z ∈ Subgroup.center G, x = g ^ n * z := by
        intro x
        obtain ⟨n, hn⟩ := hq (QuotientGroup.mk x)
        refine ⟨n, (g ^ n)⁻¹ * x, ?_, by group⟩
        exact QuotientGroup.eq.1 hn
      obtain ⟨m, z, hz, rfl⟩ := split a
      obtain ⟨n, w, hw, rfl⟩ := split b
      have cz := Subgroup.mem_center_iff.1 hz
      have cw := Subgroup.mem_center_iff.1 hw
      calc g ^ m * z * (g ^ n * w) = g ^ m * (z * g ^ n) * w := by group
        _ = g ^ m * g ^ n * (z * w) := by rw [← cz]; group
        _ = g ^ n * g ^ m * (w * z) := by rw [(Commute.zpow_zpow_self g m n).eq, cw z]
        _ = g ^ n * (g ^ m * w) * z := by group
        _ = g ^ n * w * (g ^ m * z) := by rw [cw]; group
  · have hk : IsKleinFour (D ⧸ Subgroup.center D) := by
      refine ⟨card_quot, ?_⟩
      have : Nontrivial (D ⧸ Subgroup.center D) := by
        apply Finite.one_lt_card_iff_nontrivial.1
        rw [card_quot]; norm_num
      exact (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg =>
        orderOf_eq_prime (quot_sq g) hg
    have : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
      refine ⟨by simp, ?_⟩
      exact (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg =>
        orderOf_eq_prime (by revert g; decide) hg
    exact IsKleinFour.nonempty_mulEquiv
  · intro h
    exact absurd (h (r 1) (sr 0)) (by decide)

/-! ### Exercise 07 -/

inductive Line | B | C | Dl | A | F
  deriving DecidableEq

/-- `x.grp.zoo.dihedral-group-of-order-8.07.solution` -/
theorem orderOfLines :
    let a : D := r 1
    let s : D := sr 0
    let Z : Subgroup D := Subgroup.center D
    (Z : Set D) = {1, a ^ 2} ∧
    -- B
    (∀ g : D, g ^ 2 ∈ Z) ∧ (∀ x : D ⧸ Z, x ^ 2 = 1) ∧
    (∀ (G : Type u) [Group G], (∀ x : G, x ^ 2 = 1) → ∀ x y : G, x * y = y * x) ∧
    (∀ x y : D ⧸ Z, x * y = y * x) ∧
    -- F
    (∀ (G : Type v) [Group G] (N : Subgroup G) [N.Normal],
      (∀ x y : G ⧸ N, x * y = y * x) ↔ ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N) ∧
    commutator D ≤ Z ∧
    -- D
    (commutator D = ⊥ ∨ commutator D = Z) ∧
    -- A
    a * s * a⁻¹ * s⁻¹ = a * a ∧ a * a = a ^ 2 ∧ a ^ 2 ≠ 1 ∧ s * a⁻¹ * s⁻¹ = a ∧
    commutator D ≠ ⊥ ∧
    -- C
    commutator D = Z ∧
    -- E is false
    (a * s ≠ s * a ∧ a * s * a⁻¹ * s⁻¹ ≠ 1 ∧ φ a * φ s = swap 0 2 ∧ φ s * φ a = swap 1 3 ∧
      swap (0 : Fin 4) 2 ≠ swap 1 3) ∧
    -- the order is forced
    (∀ l : List Line, l.Perm [.B, .C, .Dl, .A, .F] →
      ((l.idxOf .B < l.idxOf .F ∧ l.idxOf .F < l.idxOf .Dl ∧ l.idxOf .Dl < l.idxOf .A ∧
        l.idxOf .A < l.idxOf .C ∧ l.idxOf .Dl < l.idxOf .C) ↔ l = [.B, .F, .Dl, .A, .C])) := by
  intro a s Z
  have sqab : ∀ (G : Type u) [Group G], (∀ x : G, x ^ 2 = 1) → ∀ x y : G, x * y = y * x := by
    intro G _ h x y
    have inv : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h z)
    calc x * y = (x * y)⁻¹ := (inv _).symm
      _ = y * x := by rw [mul_inv_rev, inv, inv]
  have crit : ∀ (G : Type v) [Group G] (N : Subgroup G) [N.Normal],
      (∀ x y : G ⧸ N, x * y = y * x) ↔ ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N := by
    intro G _ N _
    have e : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N ↔
        (x : G ⧸ N) * (y : G ⧸ N) = (y : G ⧸ N) * (x : G ⧸ N) := by
      intro x y
      rw [← QuotientGroup.eq_one_iff]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    constructor
    · exact fun h x y => (e x y).2 (h _ _)
    · intro h x y
      induction x using QuotientGroup.induction_on with
      | H x =>
        induction y using QuotientGroup.induction_on with
        | H y => exact (e x y).1 (h x y)
  have ab : ∀ x y : D ⧸ Z, x * y = y * x := by
    intro x y
    have inv : ∀ z : D ⧸ Z, z⁻¹ = z := fun z =>
      inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact quot_sq z)
    calc x * y = (x * y)⁻¹ := (inv _).symm
      _ = y * x := by rw [mul_inv_rev, inv, inv]
  have le : commutator D ≤ Z := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    rw [SetLike.mem_coe, commutatorElement_def, ← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact ab _ _
  have two : commutator D = ⊥ ∨ commutator D = Z := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hd : Nat.card (commutator D) ∣ 2 := by
      rw [← card_center]; exact Subgroup.card_dvd_of_le le
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact Or.inl (Subgroup.card_eq_one.1 h)
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge le (by rw [h]; exact card_center.le))
  have ne : commutator D ≠ ⊥ := by
    intro h
    have : a * s * a⁻¹ * s⁻¹ ∈ commutator D := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure ⟨a, s, rfl⟩
    rw [h, Subgroup.mem_bot] at this
    revert this
    change (r 1 : D) * sr 0 * (r 1)⁻¹ * (sr 0)⁻¹ = 1 → False
    decide
  refine ⟨?_, sq_mem_center, quot_sq, sqab, ab, crit, le, two,
    (by decide : (r 1 : D) * sr 0 * (r 1)⁻¹ * (sr 0)⁻¹ = r 1 * r 1),
    (by decide : (r 1 : D) * r 1 = (r 1) ^ 2),
    (by decide : (r 1 : D) ^ 2 ≠ 1),
    (by decide : (sr 0 : D) * (r 1)⁻¹ * (sr 0)⁻¹ = r 1),
    ne, two.resolve_left ne, ?_, ?_⟩
  · ext x
    have h : a ^ 2 = r 2 := by decide
    simp [Z, center_D, h]
  · exact ⟨(by decide : (r 1 : D) * sr 0 ≠ sr 0 * r 1),
      (by decide : (r 1 : D) * sr 0 * (r 1)⁻¹ * (sr 0)⁻¹ ≠ 1),
      (by decide : φ (r 1) * φ (sr 0) = swap 0 2),
      (by decide : φ (sr 0) * φ (r 1) = swap 1 3), by decide⟩
  · intro l hl
    have : ∀ l ∈ ([Line.B, .C, .Dl, .A, .F] : List Line).permutations',
        ((l.idxOf .B < l.idxOf .F ∧ l.idxOf .F < l.idxOf .Dl ∧ l.idxOf .Dl < l.idxOf .A ∧
          l.idxOf .A < l.idxOf .C ∧ l.idxOf .Dl < l.idxOf .C) ↔ l = [.B, .F, .Dl, .A, .C]) := by
      decide +kernel
    exact this l (List.mem_permutations'.2 hl)

/-! ### Exercise 08 -/

/-- The automorphism `r ↦ r`, `s ↦ r^k s`. -/
def α (k : ZMod 4) : MulAut D where
  toFun x := match x with
    | .r i => .r i
    | .sr i => .sr (i - k)
  invFun x := match x with
    | .r i => .r i
    | .sr i => .sr (i + k)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_mul' := by revert k; decide

lemma aut_fix (f : MulAut D) (hf : f (r 1) = r 1) : ∃ k, f = α k := by
  have hr : ∀ i : ZMod 4, f (r i) = r i := by
    intro i
    have : (r i : D) = (r 1) ^ i.val := by revert i; decide
    conv_lhs => rw [this]
    rw [map_pow, hf, ← this]
  obtain ⟨j, hj⟩ : ∃ j, f (sr 0) = sr j := by
    cases h : f (sr 0) with
    | r i =>
      rw [← hr i] at h
      exact absurd (f.injective h) (by simp [reduceCtorEq])
    | sr j => exact ⟨j, rfl⟩
  refine ⟨-j, MulEquiv.ext fun x => ?_⟩
  cases x with
  | r i => exact hr i
  | sr i =>
    have : (sr i : D) = sr 0 * r i := by simp
    conv_lhs => rw [this]
    rw [map_mul, hj, hr]
    change sr j * r i = sr (i - -j)
    rw [sr_mul_r, sub_neg_eq_add, add_comm]

/-- `x.grp.zoo.dihedral-group-of-order-8.08.solution` -/
theorem automorphismsFixingR :
    Nat.card {f : MulAut D // f (r 1) = r 1} = 4 ∧
    (∀ b : D, b ∈ Set.range (sr : ZMod 4 → D) →
      ∃! f : MulAut D, f (r 1) = r 1 ∧ f (sr 0) = b) ∧
    (∀ f : MulAut D, f (r 1) = r 1 ↔ ∃ k : Fin 4, f = α 1 ^ k.val) ∧
    (∀ k : Fin 4, (α 1 ^ k.val) (sr 0) = (r 1) ^ k.val * sr 0) ∧
    (∀ f : MulAut D, (f (r 1) = r 1 ∧ f ∈ Set.range (MulAut.conj : D →* MulAut D)) ↔
      f = 1 ∨ f = α 1 ^ 2) ∧
    MulAut.conj (r 1 : D) = α 1 ^ 2 ∧ (α 1 ^ 2) (sr 0) = (r 1) ^ 2 * sr 0 ∧
    α 1 ^ 2 ≠ 1 ∧
    (∀ g : D, g * r 1 * g⁻¹ = r 1 ↔ g ∈ Subgroup.zpowers (r 1 : D)) ∧
    (α 1) (sr 0) = r 1 * sr 0 ∧ (α 1 ^ 3) (sr 0) = (r 1) ^ 3 * sr 0 := by
  have hpow : ∀ k : Fin 4, α 1 ^ k.val = α (k.val : ZMod 4) := by
    have : ∀ k : Fin 4, ∀ x : D, (α 1 ^ k.val) x = α (k.val : ZMod 4) x := by decide +kernel
    exact fun k => MulEquiv.ext (this k)
  have hsurj : ∀ k : ZMod 4, ∃ n : Fin 4, (n.val : ZMod 4) = k := by decide
  have αinj : Function.Injective α := by
    intro a b h
    have := congrArg (fun f : MulAut D => f (sr 0)) h
    change (sr (0 - a) : D) = sr (0 - b) at this
    simpa using this
  have αr : ∀ k, α k (r 1) = r 1 := fun k => rfl
  have C : ∀ g : D, g * r 1 * g⁻¹ = r 1 ↔ ∃ i, g = r i := by decide
  have Z : ∀ g : D, g ∈ Subgroup.zpowers (r 1 : D) ↔ ∃ i, g = r i := by
    intro g
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(i.val : ℤ), ?_⟩
      have : ∀ i : ZMod 4, (r 1 : D) ^ i.val = r i := by decide
      simp
  have conjr : ∀ i : ZMod 4, MulAut.conj (r i : D) = α (2 * i) := by
    have : ∀ i : ZMod 4, ∀ x : D, MulAut.conj (r i : D) x = α (2 * i) x := by decide +kernel
    exact fun i => MulEquiv.ext (this i)
  have h2 : α 1 ^ 2 = α 2 := hpow 2
  have h0 : α 0 = 1 := by
    have : ∀ x : D, α 0 x = x := by decide
    exact MulEquiv.ext this
  refine ⟨?_, ?_, ?_, by decide +kernel, ?_, ?_, by decide +kernel, ?_, ?_, by decide,
    by decide +kernel⟩
  · have e : ZMod 4 ≃ {f : MulAut D // f (r 1) = r 1} :=
      Equiv.ofBijective (fun k => ⟨α k, αr k⟩)
        ⟨fun a b h => αinj (congrArg Subtype.val h),
         fun ⟨f, hf⟩ => (aut_fix f hf).imp fun k hk => Subtype.ext hk.symm⟩
    rw [← Nat.card_congr e, Nat.card_zmod]
  · rintro b ⟨j, rfl⟩
    refine ⟨α (-j), ⟨αr _, ?_⟩, ?_⟩
    · change (sr (0 - -j) : D) = sr j
      simp
    · rintro f ⟨hf, hs⟩
      obtain ⟨k, rfl⟩ := aut_fix f hf
      change (sr (0 - k) : D) = sr j at hs
      have : 0 - k = j := by simpa using hs
      rw [← this]; simp
  · intro f
    constructor
    · intro hf
      obtain ⟨k, rfl⟩ := aut_fix f hf
      obtain ⟨n, rfl⟩ := hsurj k
      exact ⟨n, (hpow n).symm⟩
    · rintro ⟨k, rfl⟩
      rw [hpow]; exact αr _
  · intro f
    constructor
    · rintro ⟨hf, g, rfl⟩
      obtain ⟨i, rfl⟩ := (C g).1 hf
      rw [conjr, h2, ← h0]
      have : ∀ i : ZMod 4, 2 * i = 0 ∨ 2 * i = 2 := by decide
      rcases this i with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨rfl, 1, map_one _⟩
      · refine ⟨h2 ▸ αr 2, r 1, ?_⟩
        rw [conjr, h2, mul_one]
  · rw [conjr, h2, mul_one]
  · rw [h2, ← h0]
    exact fun h => absurd (αinj h) (by decide)
  · intro g
    rw [C, Z]

/-! ### Exercise 09 -/

/-- The three splittings `13|24`, `12|34`, `14|23`. -/
def X : Fin 3 → Finset (Finset (Fin 4)) :=
  ![{{0, 2}, {1, 3}}, {{0, 1}, {2, 3}}, {{0, 3}, {1, 2}}]

def act (g : Perm (Fin 4)) (x : Finset (Finset (Fin 4))) : Finset (Finset (Fin 4)) :=
  x.image (fun p => p.image g)

def St (x : Finset (Finset (Fin 4))) : Subgroup (Perm (Fin 4)) where
  carrier := {g | act g x = x}
  one_mem' := by simp [act]
  mul_mem' := by
    intro a b ha hb
    have : act (a * b) x = act a (act b x) := by
      simp only [act, Finset.image_image]
      congr 1
      funext p
      simp [Finset.image_image, Function.comp_def]
    change act (a * b) x = x
    rw [this, hb, ha]
  inv_mem' := by
    intro a ha
    change act a⁻¹ x = x
    conv_lhs => rw [← show act a x = x from ha]
    simp only [act, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := x)]
    congr 1
    funext p
    simp [Finset.image_image, Function.comp_def]

instance (x) : DecidablePred (· ∈ St x) := fun g => inferInstanceAs (Decidable (act g x = x))

lemma memP : ∀ g, g ∈ P ↔ g ∈ St (X 0) := by
  intro g
  rw [P_eq, MonoidHom.mem_range]
  have : ∀ g : Perm (Fin 4), (∃ x : D, φ x = g) ↔ g ∈ St (X 0) := by decide +kernel
  exact this g

lemma conjP (g : Perm (Fin 4)) (i : Fin 3) (h : act g (X 0) = X i) :
    P.map (MulAut.conj g).toMonoidHom = St (X i) := by
  have key : ∀ g : Perm (Fin 4), ∀ i : Fin 3, act g (X 0) = X i →
      ∀ y, g⁻¹ * y * g ∈ St (X 0) ↔ y ∈ St (X i) := by decide +kernel
  ext y
  rw [Subgroup.mem_map_equiv, memP]
  simpa [MulAut.conj_symm_apply] using key g i h y

/-- `x.grp.zoo.dihedral-group-of-order-8.09.solution` -/
theorem conjugatesAndNormaliser :
    P = φ.range ∧ ¬ P.Normal ∧
    Set.ncard (Set.range fun g : Perm (Fin 4) => P.map (MulAut.conj g).toMonoidHom) = 3 ∧
    Subgroup.normalizer (P : Set (Perm (Fin 4))) = P ∧
    Nat.card (Subgroup.normalizer (P : Set (Perm (Fin 4)))) = 8 ∧
    -- the action on the three splittings
    (∀ g i, ∃ j, act g (X i) = X j) ∧ Function.Injective X ∧
    (∀ i j, ∃ g, act g (X i) = X j) ∧
    act (swap 1 2) (X 0) = X 1 ∧ act (swap 2 3) (X 0) = X 2 ∧
    St (X 0) = P ∧ Nat.card P = 8 ∧
    (∀ g i, act g (X 0) = X i → P.map (MulAut.conj g).toMonoidHom = St (X i)) ∧
    -- (1324) stabilises 12|34 and is not in P
    ((swap 0 3 * swap 0 1 * swap 0 2 : Perm (Fin 4)) 0 = 2 ∧
      (swap 0 3 * swap 0 1 * swap 0 2 : Perm (Fin 4)) 2 = 1 ∧
      (swap 0 3 * swap 0 1 * swap 0 2 : Perm (Fin 4)) 1 = 3 ∧
      (swap 0 3 * swap 0 1 * swap 0 2 : Perm (Fin 4)) 3 = 0 ∧
      swap 0 3 * swap 0 1 * swap 0 2 ∈ St (X 1) ∧ swap 0 3 * swap 0 1 * swap 0 2 ∉ P) ∧
    -- the direct check
    (swap 0 1 * ρ * swap 0 1 ∉ P ∧ (swap 0 1 * ρ * swap 0 1 : Perm (Fin 4)) 0 = 2 ∧
      (swap 0 1 * ρ * swap 0 1 : Perm (Fin 4)) 2 = 3 ∧
      (swap 0 1 * ρ * swap 0 1 : Perm (Fin 4)) 3 = 1 ∧
      (swap 0 1 * ρ * swap 0 1 : Perm (Fin 4)) 1 = 0) ∧
    (∀ g ∈ P, orderOf g = 4 ↔ g = ρ ∨ g = ρ⁻¹) := by
  have hcard : Nat.card P = 8 := subgroupsOfSquareGroup.1
  have nm : ∀ g : Perm (Fin 4), g ∉ St (X 0) → g ∉ P := fun g h hp => h ((memP g).1 hp)
  have d : swap 0 1 * ρ * swap 0 1 ∉ P := nm _ (by decide +kernel)
  have hn : ¬ P.Normal := by
    intro h
    have hr : ρ ∈ P := Subgroup.subset_closure (by simp)
    have := h.conj_mem _ hr (swap 0 1)
    rw [swap_inv] at this
    exact d this
  have hnorm : Subgroup.normalizer (P : Set (Perm (Fin 4))) = P := by
    have key : ∀ g : Perm (Fin 4),
        (∀ h, h ∈ St (X 0) ↔ g * h * g⁻¹ ∈ St (X 0)) ↔ g ∈ St (X 0) := by decide +kernel
    ext g
    rw [Subgroup.mem_normalizer_iff]
    simp only [memP]
    exact key g
  have trans : ∀ g i, ∃ j, act g (X i) = X j := by decide +kernel
  have Xinj : ∀ i j, X i = X j → i = j := by decide +kernel
  have hit : ∀ i, ∃ g, act g (X 0) = X i := by decide +kernel
  have St_inj : ∀ i j, St (X i) = St (X j) → i = j := by
    have : ∀ i j : Fin 3, (∀ g, g ∈ St (X i) ↔ g ∈ St (X j)) → i = j := by decide +kernel
    exact fun i j h => this i j (fun g => by rw [h])
  have count : Set.range (fun g : Perm (Fin 4) => P.map (MulAut.conj g).toMonoidHom) =
      Set.range (fun i => St (X i)) := by
    ext H
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨i, hi⟩ := trans g 0
      exact ⟨i, (conjP g i hi).symm⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := hit i
      exact ⟨g, conjP g i hg⟩
  refine ⟨P_eq, hn, ?_, hnorm, by rw [hnorm]; exact hcard, trans, fun i j h => Xinj i j h,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by ext g; rw [memP], hcard, conjP,
    ⟨by decide, by decide, by decide, by decide, by decide +kernel, nm _ (by decide +kernel)⟩,
    ⟨d, by decide, by decide, by decide, by decide⟩, ?_⟩
  · rw [count, Set.ncard_range_of_injective (fun i j h => St_inj i j h), Nat.card_fin]
  · intro g hg
    have ho : ∀ g : Perm (Fin 4), orderOf g = 4 ↔ g ^ 4 = 1 ∧ g ^ 2 ≠ 1 := by
      intro g
      constructor
      · intro h
        have h1 := pow_orderOf_eq_one g
        rw [h] at h1
        refine ⟨h1, fun h2 => ?_⟩
        have := orderOf_dvd_of_pow_eq_one h2
        rw [h] at this; omega
      · rintro ⟨h4, h2⟩
        exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
    have : ∀ g ∈ St (X 0), (g ^ 4 = 1 ∧ g ^ 2 ≠ 1) ↔ g = ρ ∨ g = ρ⁻¹ := by decide +kernel
    rw [ho]
    exact this g ((memP g).1 hg)

/-! ### Exercise 10 -/

section Lift
variable {H : Type*} [Group H]

def Rel (p : H × H) : Prop := p.1 ^ 4 = 1 ∧ p.2 ^ 2 = 1 ∧ p.2 * p.1 * p.2 = p.1⁻¹

instance [DecidableEq H] : DecidablePred (Rel (H := H)) := fun p => by unfold Rel; infer_instance

def liftFun (p : H × H) : D → H
  | .r i => p.1 ^ i.val
  | .sr i => p.2 * p.1 ^ i.val

lemma lift_mul (p : H × H) (h : Rel p) (x y : D) :
    liftFun p (x * y) = liftFun p x * liftFun p y := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb, hab⟩ := h
  simp only at ha hb hab
  have padd : ∀ i j : ZMod 4, a ^ (i + j).val = a ^ i.val * a ^ j.val := by
    intro i j
    rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ ha]
  have psub : ∀ i j : ZMod 4, a ^ (j - i).val = (a ^ i.val)⁻¹ * a ^ j.val := by
    intro i j
    rw [eq_inv_mul_iff_mul_eq, ← padd, add_sub_cancel]
  have hbb : b * b = 1 := by rw [← pow_two]; exact hb
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
  have conj : ∀ n : ℕ, b * a ^ n = (a ^ n)⁻¹ * b := by
    intro n
    have h1 : b * a * b⁻¹ = a⁻¹ := by rw [hbinv]; exact hab
    have h2 := conj_pow (i := n) (a := b) (b := a)
    rw [h1, inv_pow] at h2
    rw [h2, inv_mul_cancel_right]
  cases x with
  | r i => cases y with
    | r j => exact padd i j
    | sr j =>
      change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
      rw [psub, ← mul_assoc (a ^ i.val)]
      have : a ^ i.val * b = b * (a ^ i.val)⁻¹ := by
        calc a ^ i.val * b = a ^ i.val * (b * a ^ i.val) * (a ^ i.val)⁻¹ := by group
          _ = a ^ i.val * ((a ^ i.val)⁻¹ * b) * (a ^ i.val)⁻¹ := by rw [conj i.val]
          _ = b * (a ^ i.val)⁻¹ := by group
      rw [this, mul_assoc]
  | sr i => cases y with
    | r j =>
      change b * a ^ (i + j).val = b * a ^ i.val * a ^ j.val
      rw [padd, mul_assoc]
    | sr j =>
      change a ^ (j - i).val = b * a ^ i.val * (b * a ^ j.val)
      rw [psub, conj i.val, mul_assoc, ← mul_assoc b b, hbb, one_mul]

def lift (p : {p : H × H // Rel p}) : D →* H := MonoidHom.mk' (liftFun p.1) (lift_mul p.1 p.2)

lemma rel_of (f : D →* H) : Rel (f (r 1), f (sr 0)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [← map_pow, ← map_mul, ← map_inv]
  · rw [show (r 1 : D) ^ 4 = 1 by decide, map_one]
  · rw [show (sr 0 : D) ^ 2 = 1 by decide, map_one]
  · rw [show (sr 0 : D) * r 1 * sr 0 = (r 1)⁻¹ by decide]

def homEquiv : (D →* H) ≃ {p : H × H // Rel p} where
  toFun f := ⟨(f (r 1), f (sr 0)), rel_of f⟩
  invFun := lift
  left_inv f := by
    have hr : ∀ i : ZMod 4, (r i : D) = (r 1) ^ i.val := by decide
    have hs : ∀ i : ZMod 4, (sr i : D) = sr 0 * (r 1) ^ i.val := by decide
    ext x
    cases x with
    | r i =>
      change f (r 1) ^ i.val = f (r i)
      rw [← map_pow, ← hr]
    | sr i =>
      change f (sr 0) * f (r 1) ^ i.val = f (sr i)
      rw [← map_pow, ← map_mul, ← hs]
  right_inv p := by
    obtain ⟨⟨a, b⟩, h⟩ := p
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change a ^ (1 : ZMod 4).val = a
      rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
    · change b * a ^ (0 : ZMod 4).val = b
      simp

lemma card_ker [DecidableEq H] [Fintype H] (N : Finset D) :
    Nat.card {f : D →* H // ∀ x, f x = 1 ↔ x ∈ N} =
      Fintype.card {p : {p : H × H // Rel p} // ∀ x, liftFun p.1 x = 1 ↔ x ∈ N} := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquiv homEquiv fun f => ?_)
  have e : ∀ x, liftFun (homEquiv f).1 x = f x := fun x =>
    DFunLike.congr_fun (homEquiv.symm_apply_apply f) x
  simp only [e]

end Lift

abbrev C₂ := Multiplicative (ZMod 2)

/-- The six normal subgroups of `D4`: all of it, `C`, `K1`, `K2`, `Z`, trivial. -/
def Ns : Fin 6 → Finset D :=
  ![Finset.univ, {1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 3, sr 1}, {1, r 2}, {1}]

lemma normal_iff_ofTen (N : Subgroup D) : N.Normal ↔ ∃ i, (N : Set D) = Ns i := by
  obtain ⟨T, hT, e⟩ := subgroup_mem_ten N
  have mem : ∀ x, x ∈ N ↔ x ∈ T := fun x => by rw [← SetLike.mem_coe, e, Finset.mem_coe]
  have key : ∀ T ∈ tenD, (∀ x ∈ T, ∀ g : D, g * x * g⁻¹ ∈ T) ↔ ∃ i, T = Ns i := by
    decide +kernel
  have : N.Normal ↔ ∀ x ∈ T, ∀ g : D, g * x * g⁻¹ ∈ T :=
    ⟨fun hn x hx g => (mem _).1 (hn.conj_mem _ ((mem _).2 hx) g),
     fun h => ⟨fun x hx g => (mem _).2 (h x ((mem _).1 hx) g)⟩⟩
  rw [this, key T hT, e]
  simp only [Finset.coe_inj]

/-- `x.grp.zoo.dihedral-group-of-order-8.10.solution` -/
theorem numberOfHoms :
    Nat.card (D →* C₂) = 4 ∧ Nat.card (D →* Perm (Fin 3)) = 10 ∧
    -- the listing by kernels
    (∀ N : Subgroup D, N.Normal ↔ ∃ i, (N : Set D) = Ns i) ∧
    (∀ i, Nat.card {f : D →* C₂ // ∀ x, f x = 1 ↔ x ∈ Ns i} = ![1, 1, 1, 1, 0, 0] i) ∧
    (∀ i, Nat.card {f : D →* Perm (Fin 3) // ∀ x, f x = 1 ↔ x ∈ Ns i} = ![1, 3, 3, 3, 0, 0] i) ∧
    -- kernel, image, and composites
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (f : G →* H),
      f.ker.Normal ∧ Nonempty (G ⧸ f.ker ≃* f.range)) ∧
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (N : Subgroup G) [N.Normal] (ι : G ⧸ N →* H),
      Function.Injective ι → (ι.comp (QuotientGroup.mk' N)).ker = N) ∧
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (N : Subgroup G) [N.Normal] (ι κ : G ⧸ N →* H),
      ι.comp (QuotientGroup.mk' N) = κ.comp (QuotientGroup.mk' N) → ι = κ) := by
  refine ⟨?_, ?_, normal_iff_ofTen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr homEquiv, Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_congr homEquiv, Nat.card_eq_fintype_card]; decide +kernel
  · intro i; rw [card_ker]; revert i; decide +kernel
  · intro i; rw [card_ker]; revert i; decide +kernel
  · exact fun G H _ _ f => ⟨inferInstance, ⟨QuotientGroup.quotientKerEquivRange f⟩⟩
  · intro G H _ _ N _ ι hι
    rw [MonoidHom.ker_comp_of_injective _ _ hι, QuotientGroup.ker_mk']
  · intro G H _ _ N _ ι κ h
    exact (MonoidHom.cancel_right (QuotientGroup.mk'_surjective N)).1 h

/-! ### Exercise 11 -/

def diag : Fin 2 → Finset (Fin 4) := ![{0, 2}, {1, 3}]
/-- A mid-line as the pair of opposite sides whose midpoints it joins. -/
def mid : Fin 2 → Finset (Finset (Fin 4)) := ![{{0, 1}, {2, 3}}, {{1, 2}, {3, 0}}]
def side : Fin 4 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}, {3, 0}]

/-- The action on the diagonals. -/
def δ : D →* Perm (Fin 2) := lift ⟨(swap 0 1, swap 0 1), by decide⟩
/-- The action on the mid-lines. -/
def μ : D →* Perm (Fin 2) := lift ⟨(swap 0 1, 1), by decide⟩

/-- `x.grp.zoo.dihedral-group-of-order-8.11.solution` -/
theorem diagonalsMidLinesCornersSides :
    -- the two actions are the ones induced on corners
    (∀ g j, (diag j).image (φ g) = diag (δ g j)) ∧
    (∀ g j, act (φ g) (mid j) = mid (μ g j)) ∧
    -- (a)
    (δ.ker : Set D) = {1, r 2, sr 3, sr 1} ∧ (μ.ker : Set D) = {1, r 2, sr 0, sr 2} ∧
    -- (b)
    (δ.prod μ).ker = Subgroup.center D ∧ δ.ker ⊓ μ.ker = Subgroup.center D ∧
    (Subgroup.center D : Set D) = {1, r 2} ∧
    Function.Surjective (δ.prod μ) ∧ Nat.card (Perm (Fin 2) × Perm (Fin 2)) = 4 ∧
    δ.prod μ (r 1) = (swap 0 1, swap 0 1) ∧ δ.prod μ (sr 0) = (swap 0 1, 1) ∧
    δ.prod μ (sr 3) = (1, swap 0 1) ∧
    Nonempty (D ⧸ Subgroup.center D ≃* C₂ × C₂) ∧
    -- (c)
    Function.Injective φ ∧
    (∀ g j, ∃ k, (side j).image (φ g) = side k) ∧ Function.Injective side ∧
    (∀ g, (∀ j, (side j).image (φ g) = side j) → g = 1) ∧
    (∀ (β : Type u) [Fintype β] [DecidableEq β], Fintype.card β < 4 →
      ∀ f : D →* Perm β, ¬ Function.Injective f) ∧
    IsLeast {n : ℕ | ∃ f : D →* Perm (Fin n), Function.Injective f} 4 ∧
    -- the final remark
    δ.ker ≠ μ.ker ∧
    (∀ g, δ (α 1 g) = μ g ∧ μ (α 1 g) = δ g) ∧
    α 1 ∉ Set.range (MulAut.conj : D →* MulAut D) ∧
    (Finset.univ.filter fun c => φ (sr 3) c = c).card = 2 ∧
    (∀ j, (side j).image (φ (sr 3)) ≠ side j) := by
  have hδ : (δ.ker : Set D) = (({1, r 2, sr 3, sr 1} : Finset D) : Set D) := by
    have : ∀ x : D, δ x = 1 ↔ x ∈ ({1, r 2, sr 3, sr 1} : Finset D) := by decide +kernel
    ext x; simp only [SetLike.mem_coe, MonoidHom.mem_ker, this]
  have hμ : (μ.ker : Set D) = (({1, r 2, sr 0, sr 2} : Finset D) : Set D) := by
    have : ∀ x : D, μ x = 1 ↔ x ∈ ({1, r 2, sr 0, sr 2} : Finset D) := by decide +kernel
    ext x; simp only [SetLike.mem_coe, MonoidHom.mem_ker, this]
  have hk : (δ.prod μ).ker = Subgroup.center D := by
    have : ∀ x : D, δ.prod μ x = 1 ↔ x = 1 ∨ x = r 2 := by decide +kernel
    ext x; rw [MonoidHom.mem_ker, this, center_D]
  have hs : Function.Surjective (δ.prod μ) := by
    have : ∀ y : Perm (Fin 2) × Perm (Fin 2), ∃ x : D, δ.prod μ x = y := by decide +kernel
    exact this
  have small : ∀ (β : Type u) [Fintype β] [DecidableEq β], Fintype.card β < 4 →
      ∀ f : D →* Perm β, ¬ Function.Injective f := by
    intro β _ _ h f hf
    have := Subgroup.card_dvd_of_injective f hf
    rw [DihedralGroup.nat_card, Nat.card_eq_fintype_card, Fintype.card_perm] at this
    have h3 : Fintype.card β ≤ 3 := by omega
    generalize Fintype.card β = n at this h3
    interval_cases n <;> revert this <;> decide
  have least : IsLeast {n : ℕ | ∃ f : D →* Perm (Fin n), Function.Injective f} 4 := by
    refine ⟨⟨φ, φ_inj⟩, ?_⟩
    rintro n ⟨f, hf⟩
    by_contra h
    have hn : n ≤ 3 := by omega
    have := Subgroup.card_dvd_of_injective f hf
    rw [DihedralGroup.nat_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at this
    interval_cases n <;> revert this <;> decide
  refine ⟨by decide +kernel, by decide +kernel, by simpa using hδ, by simpa using hμ, hk,
    by rw [← hk, MonoidHom.ker_prod], by ext x; simp [center_D], hs,
    by rw [Nat.card_eq_fintype_card]; decide, by decide +kernel, by decide +kernel,
    by decide +kernel, wrongStepIsThree.{0,0}.2.2.2.2.2.2.1, φ_inj, by decide +kernel,
    fun a b h => (by decide : ∀ a b, side a = side b → a = b) a b h,
    by decide +kernel, small, least, ?_, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel⟩
  · intro h
    have : (sr 0 : D) ∈ μ.ker := by
      rw [← SetLike.mem_coe, hμ]; simp
    rw [← h, ← SetLike.mem_coe, hδ] at this
    exact absurd (Finset.mem_coe.1 this) (by decide)
  · rintro ⟨g, hg⟩
    have : ∀ g : D, ¬ (∀ x, MulAut.conj g x = α 1 x) := by decide +kernel
    exact this g (fun x => by rw [hg])

end Arche.Lessons.Sol.L8.B16
