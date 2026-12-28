import Mathlib

/-!
Worked solutions of the exercises `x.grp.nilpotent.central-series.{14,15,16,17}` and
`x.grp.nilpotent.class-two.{01,02,03,04}`.

Index convention: Mathlib's `(⊤ : Subgroup G).lowerCentralSeries n` is `γ_{n+1}` of the atoms.
Commutator convention: the atoms write `[x, y] = x⁻¹y⁻¹xy`, which is `⁅x⁻¹, y⁻¹⁆` here.
-/

namespace Arche.Lessons.Sol.L6.B17

open Subgroup
open scoped commutatorElement

/-! ### Common lemmas on the two series -/

section Series

variable {G : Type*} [Group G]

theorem stall {k : ℕ} (h : upperCentralSeries G k = upperCentralSeries G (k + 1)) :
    ∀ i, k ≤ i → upperCentralSeries G i = upperCentralSeries G k := by
  have key : ∀ d, upperCentralSeries G (k + d) = upperCentralSeries G k ∧
      upperCentralSeries G (k + d + 1) = upperCentralSeries G k := by
    intro d
    induction d with
    | zero => exact ⟨rfl, h.symm⟩
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      ext x
      rw [show k + (d + 1) + 1 = (k + d + 1) + 1 from rfl, mem_upperCentralSeries_succ_iff, ih.2]
      conv_rhs => rw [h, mem_upperCentralSeries_succ_iff]
  intro i hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact (key d).1

theorem lstall {l : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries l
      = (⊤ : Subgroup G).lowerCentralSeries (l + 1)) :
    ∀ i, l ≤ i → (⊤ : Subgroup G).lowerCentralSeries i
      = (⊤ : Subgroup G).lowerCentralSeries l := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i _ ih => rw [lowerCentralSeries_succ, ih, ← lowerCentralSeries_succ, ← h]

/-- A finite upper series computed as finsets. -/
def Zf (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℕ → Finset G
  | 0 => {1}
  | n + 1 => Finset.univ.filter fun x => ∀ y, x * y * x⁻¹ * y⁻¹ ∈ Zf G n

theorem mem_Zf [Fintype G] [DecidableEq G] (n : ℕ) (x : G) :
    x ∈ upperCentralSeries G n ↔ x ∈ Zf G n := by
  induction n generalizing x with
  | zero => simp [Zf]
  | succ n ih =>
    rw [mem_upperCentralSeries_succ_iff]
    simp only [Zf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun y => by rw [ih, commutatorElement_def]

def Lf (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℕ → Finset G
  | 0 => Finset.univ
  | n + 1 => (Lf G n ×ˢ Finset.univ).image fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹

theorem mem_Lf [Fintype G] [DecidableEq G] (N : ℕ)
    (hc : ∀ m ≤ N, ∀ a ∈ Lf G m, ∀ b ∈ Lf G m, a * b ∈ Lf G m) :
    ∀ n ≤ N, ∀ x : G, x ∈ (⊤ : Subgroup G).lowerCentralSeries n ↔ x ∈ Lf G n := by
  intro n
  induction n with
  | zero => intro _ x; simp [Lf]
  | succ n ih =>
    intro hn x
    have ih := ih (by omega)
    have gen : ∀ a ∈ Lf G n, ∀ b : G,
        a * b * a⁻¹ * b⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
      intro a ha b
      rw [lowerCentralSeries_succ, ← commutatorElement_def]
      exact commutator_mem_commutator ((ih a).mpr ha) (mem_top b)
    constructor
    · intro hx
      have one_mem : (1 : G) ∈ Lf G (n + 1) := by
        simp only [Lf, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨(1, 1), (ih 1).mp (one_mem _), by group⟩
      let K : Subgroup G :=
        { carrier := (Lf G (n + 1) : Set G)
          mul_mem' := fun ha hb => hc (n + 1) hn _ ha _ hb
          one_mem' := one_mem
          inv_mem' := by
            intro a ha
            simp only [Finset.mem_coe, Lf, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, and_true] at ha ⊢
            obtain ⟨⟨u, v⟩, hu, rfl⟩ := ha
            refine ⟨(v * u * v⁻¹, v⁻¹), ?_, by group⟩
            apply (ih _).mp
            have : (⊤ : Subgroup G).lowerCentralSeries n |>.Normal := inferInstance
            exact this.conj_mem u ((ih u).mpr hu) v }
      have : (⊤ : Subgroup G).lowerCentralSeries (n + 1) ≤ K := by
        rw [lowerCentralSeries_succ, commutator_le]
        intro a ha b _
        show ⁅a, b⁆ ∈ Lf G (n + 1)
        simp only [Lf, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨(a, b), (ih a).mp ha, (commutatorElement_def a b).symm⟩
      exact this hx
    · intro hx
      simp only [Lf, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hx
      obtain ⟨⟨a, b⟩, ha, rfl⟩ := hx
      exact gen a ha b

end Series

/-! ### central-series.14 -/

section Ex14

variable {G : Type*} [Group G]

theorem center_quot_eq_bot {k : ℕ} (h : upperCentralSeries G k = upperCentralSeries G (k + 1)) :
    center (G ⧸ upperCentralSeries G k) = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx : x ∈ upperCentralSeries G (k + 1) := by
    rw [mem_upperCentralSeries_succ_iff]
    intro y
    have := mem_center_iff.mp hq (QuotientGroup.mk y)
    rw [← QuotientGroup.eq_one_iff (N := upperCentralSeries G k)]
    rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv, ← this]
    group
  rw [← h] at hx
  rw [mem_bot, QuotientGroup.eq_one_iff]
  exact hx

theorem six_le_of_center_trivial (Q : Type*) [Group Q] [Finite Q] [Nontrivial Q]
    (h : center Q = ⊥) : 6 ≤ Nat.card Q := by
  have h1 : 1 < Nat.card Q := Finite.one_lt_card
  have nab : ¬ ∀ a b : Q, a * b = b * a := by
    intro hc
    obtain ⟨x, hx⟩ := exists_ne (1 : Q)
    have : x ∈ center Q := mem_center_iff.mpr fun g => hc g x
    rw [h, mem_bot] at this
    exact hx this
  by_contra hlt
  apply nab
  have hcyc : ∀ p : ℕ, p.Prime → Nat.card Q = p → ∀ a b : Q, a * b = b * a := by
    intro p hp hQ a b
    have : Fact p.Prime := ⟨hp⟩
    have := isCyclic_of_prime_card hQ
    let := IsCyclic.commGroup (α := Q)
    exact mul_comm a b
  have : Nat.card Q = 2 ∨ Nat.card Q = 3 ∨ Nat.card Q = 4 ∨ Nat.card Q = 5 := by omega
  rcases this with e | e | e | e
  · exact hcyc 2 Nat.prime_two e
  · exact hcyc 3 Nat.prime_three e
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := Q) (by rw [e]; norm_num)).is_comm.comm
  · exact hcyc 5 (by norm_num) e

theorem two_mul_le_card [Finite G] {H K : Subgroup G} (h : H ≤ K) (ne : H ≠ K) :
    2 * Nat.card H ≤ Nat.card K := by
  obtain ⟨d, hd⟩ := card_dvd_of_le h
  have hK : 0 < Nat.card K := Nat.card_pos
  have h0 : d ≠ 0 := by rintro rfl; rw [mul_zero] at hd; omega
  have h1 : d ≠ 1 := by
    rintro rfl
    exact ne (eq_of_le_of_card_ge h (by omega))
  rw [hd, mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The bound and the shape of the groups of order 24. -/
theorem bound [Finite G] (h1 : upperCentralSeries G 1 ≠ ⊥)
    (h2 : upperCentralSeries G 1 ≠ upperCentralSeries G 2)
    (hn : ∀ k, upperCentralSeries G k ≠ ⊤) :
    24 ≤ Nat.card G ∧ (Nat.card G = 24 →
      Nat.card (upperCentralSeries G 1) = 2 ∧ Nat.card (upperCentralSeries G 2) = 4 ∧
      (∀ k, 2 ≤ k → upperCentralSeries G k = upperCentralSeries G 2) ∧
      Nat.card (G ⧸ upperCentralSeries G 2) = 6 ∧
      Nonempty ((G ⧸ upperCentralSeries G 2) ≃* Equiv.Perm (Fin 3))) := by
  have ex : ∃ k, upperCentralSeries G k = upperCentralSeries G (k + 1) := by
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (upperCentralSeries G)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, le_antisymm (upperCentralSeries_mono G (by omega))
        (he ▸ upperCentralSeries_mono G (by omega))⟩
    · exact ⟨b, le_antisymm (upperCentralSeries_mono G (by omega))
        (he.symm ▸ upperCentralSeries_mono G (by omega))⟩
  obtain ⟨k, hk⟩ := ex
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact h1 (by rw [← hk, upperCentralSeries_zero])
    · exact h2 hk
  have c1 : 2 ≤ Nat.card (upperCentralSeries G 1) := by
    have := two_mul_le_card (bot_le : ⊥ ≤ upperCentralSeries G 1) (Ne.symm h1)
    simpa using this
  have c2 := two_mul_le_card (upperCentralSeries_mono G (by omega : 1 ≤ 2)) h2
  have c3 : Nat.card (upperCentralSeries G 2) ≤ Nat.card (upperCentralSeries G k) :=
    card_le_of_le (upperCentralSeries_mono G hk2)
  have : Nontrivial (G ⧸ upperCentralSeries G k) :=
    QuotientGroup.nontrivial_iff.mpr (hn k)
  have c4 := six_le_of_center_trivial _ (center_quot_eq_bot hk)
  have tot := card_eq_card_quotient_mul_card_subgroup (upperCentralSeries G k)
  have c5 : 4 ≤ Nat.card (upperCentralSeries G k) := by omega
  have hmul := Nat.mul_le_mul c4 c5
  refine ⟨by omega, fun h24 => ?_⟩
  have e1 : Nat.card (upperCentralSeries G k) = 4 := by
    by_contra hne
    have := Nat.mul_le_mul c4 (by omega : 5 ≤ Nat.card (upperCentralSeries G k))
    omega
  have e2 : upperCentralSeries G 2 = upperCentralSeries G k :=
    eq_of_le_of_card_ge (upperCentralSeries_mono G hk2) (by omega)
  have e3 : Nat.card (G ⧸ upperCentralSeries G k) = 6 := by
    rw [h24, e1] at tot; omega
  have st : upperCentralSeries G 2 = upperCentralSeries G (2 + 1) :=
    le_antisymm (upperCentralSeries_mono G (by omega))
      (by rw [e2, hk]; exact upperCentralSeries_mono G (by omega))
  have e4 : Nat.card (G ⧸ upperCentralSeries G 2) = 6 := by
    have := card_eq_card_quotient_mul_card_subgroup (upperCentralSeries G 2)
    have e5 : Nat.card (upperCentralSeries G 2) = 4 := by rw [e2]; exact e1
    rw [h24, e5] at this
    omega
  refine ⟨by omega, by omega, stall st, e4, ?_⟩
  exact s3 _ (center_quot_eq_bot st) e4
where
  s3 (Q : Type _) [Group Q] (hz : center Q = ⊥) (h6 : Nat.card Q = 6) :
      Nonempty (Q ≃* Equiv.Perm (Fin 3)) := by
    have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [h6]; norm_num)
    set H := zpowers s with hH
    have cH : Nat.card H = 2 := by rw [hH, Nat.card_zpowers, hs]
    have iH : Nat.card (Q ⧸ H) = 3 := by
      have := card_eq_card_quotient_mul_card_subgroup H
      rw [h6, cH] at this
      omega
    let f := MulAction.toPermHom Q (Q ⧸ H)
    have ker : f.ker = H.normalCore := by rw [normalCore_eq_ker]
    have core : H.normalCore = ⊥ := by
      by_contra hne
      have hle := normalCore_le H
      have heq : H.normalCore = H := by
        refine eq_of_le_of_card_ge hle ?_
        have := two_mul_le_card (bot_le : ⊥ ≤ H.normalCore) (Ne.symm hne)
        simp at this
        omega
      have : H.Normal := heq ▸ inferInstance
      have s1 : s ≠ 1 := by
        intro h; rw [h, orderOf_one] at hs; omega
      have : s ∈ center Q := by
        rw [mem_center_iff]
        intro g
        have hc : g * s * g⁻¹ ∈ H := this.conj_mem s (mem_zpowers s) g
        have hne1 : g * s * g⁻¹ ≠ 1 := by
          intro h
          apply s1
          have : s = g⁻¹ * (g * s * g⁻¹) * g := by group
          rw [this, h]; group
        have : g * s * g⁻¹ = s := by
          by_contra hns
          have three : ({1, s, g * s * g⁻¹} : Set Q) ⊆ H := by
            intro y hy
            rcases hy with h | h | h
            · rw [h]; exact one_mem _
            · rw [h]; exact mem_zpowers s
            · rw [h]; exact hc
          have l := Set.ncard_le_ncard three (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem (by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨Ne.symm s1, Ne.symm hne1⟩),
            Set.ncard_pair (Ne.symm hns), ← Nat.card_coe_set_eq] at l
          change 2 + 1 ≤ Nat.card H at l
          omega
        calc g * s = (g * s * g⁻¹) * g := by group
          _ = s * g := by rw [this]
      rw [hz, mem_bot] at this
      exact s1 this
    have inj : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff, ker, core]
    have : Finite (Q ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
    have bij : Function.Bijective f := by
      refine (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, ?_⟩
      rw [Nat.card_perm, iH, h6]; rfl
    exact ⟨(MulEquiv.ofBijective f bij).trans
      (Finite.equivFinOfCardEq iH).permCongrHom⟩

/-- The action of `D₄` on `C₃` through `D₄ / ⟨r², s⟩`. -/
def sgn : DihedralGroup 4 → Bool
  | .r i => decide (i.val % 2 = 1)
  | .sr i => decide (i.val % 2 = 1)

def act : DihedralGroup 4 →* MulAut (Multiplicative (ZMod 3)) where
  toFun g := if sgn g then MulEquiv.inv _ else 1
  map_one' := by rw [ite_eq_right (by decide)]
  map_mul' a b := by
    have h : ∀ a b : DihedralGroup 4, sgn (a * b) = xor (sgn a) (sgn b) := by decide
    rw [h]
    cases sgn a <;> cases sgn b <;> ext x <;> simp [MulAut.mul_apply]

abbrev C3D4 := Multiplicative (ZMod 3) ⋊[act] DihedralGroup 4

instance : DecidableEq C3D4 := fun a b =>
  decidable_of_iff (a.left = b.left ∧ a.right = b.right) SemidirectProduct.ext_iff.symm

instance : Fintype C3D4 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

theorem example_of (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (hc : Fintype.card G = 24) (h1 : (Zf G 1).card = 2) (h2 : (Zf G 2).card = 4)
    (h3 : Zf G 3 = Zf G 2) :
    Nat.card G = 24 ∧ upperCentralSeries G 1 ≠ ⊥ ∧
      upperCentralSeries G 1 ≠ upperCentralSeries G 2 ∧ (∀ k, upperCentralSeries G k ≠ ⊤) ∧
      (∀ k, 2 ≤ k → upperCentralSeries G k = upperCentralSeries G 2) := by
  have card : ∀ n, Nat.card (upperCentralSeries G n) = (Zf G n).card := by
    intro n
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (mem_Zf n))
  have st : upperCentralSeries G 2 = upperCentralSeries G (2 + 1) := by
    ext x; rw [mem_Zf, mem_Zf, h3]
  have s := stall st
  refine ⟨by rw [Nat.card_eq_fintype_card, hc], ?_, ?_, ?_, s⟩
  · intro h
    have := card 1
    rw [h, card_bot, h1] at this
    omega
  · intro h
    have a := card 1
    rw [h, card 2] at a
    omega
  · intro k hk
    have : upperCentralSeries G 2 = ⊤ := by
      rcases le_total 2 k with hk2 | hk2
      · rw [← s k hk2, hk]
      · exact top_le_iff.mp (hk ▸ upperCentralSeries_mono G hk2)
    have a := card 2
    rw [this, card_top, Nat.card_eq_fintype_card, hc, h2] at a
    omega

end Ex14

/-- A group of order 24 with `1 < Z₁ < Z₂` whose upper series never reaches it. -/
def Order24Example (X : Type*) [Group X] : Prop :=
  Nat.card X = 24 ∧ upperCentralSeries X 1 ≠ ⊥ ∧
    upperCentralSeries X 1 ≠ upperCentralSeries X 2 ∧ (∀ k, upperCentralSeries X k ≠ ⊤)

/-- `x.grp.nilpotent.central-series.14.solution`. -/
theorem least_order_24 :
    (∀ (G : Type*) [Group G] [Finite G], upperCentralSeries G 1 ≠ ⊥ →
      upperCentralSeries G 1 ≠ upperCentralSeries G 2 → (∀ k, upperCentralSeries G k ≠ ⊤) →
      24 ≤ Nat.card G ∧ (Nat.card G = 24 →
        Nat.card (upperCentralSeries G 1) = 2 ∧ Nat.card (upperCentralSeries G 2) = 4 ∧
        (∀ k, 2 ≤ k → upperCentralSeries G k = upperCentralSeries G 2) ∧
        Nat.card (G ⧸ upperCentralSeries G 2) = 6 ∧
        Nonempty ((G ⧸ upperCentralSeries G 2) ≃* Equiv.Perm (Fin 3)))) ∧
    Order24Example (DihedralGroup 12) ∧ Order24Example (QuaternionGroup 6) ∧
      Order24Example C3D4 := by
  refine ⟨fun G _ _ h1 h2 hn => bound h1 h2 hn, ?_, ?_, ?_⟩
  · have h := example_of (DihedralGroup 12) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · have h := example_of (QuaternionGroup 6) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · have h := example_of C3D4 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### Dihedral groups -/

section Dihedral

open DihedralGroup

variable {m : ℕ}

/-- The rotations by multiples of `2^j`. -/
def Rt (m j : ℕ) : Subgroup (DihedralGroup m) where
  carrier := {g | ∃ t : ZMod m, g = r (2 ^ j * t)}
  one_mem' := ⟨0, by rw [mul_zero]; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, by rw [r_mul_r, mul_add]⟩
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨-s, by rw [inv_r, mul_neg]⟩

theorem comm_r_r (i j : ZMod m) : ⁅(r i : DihedralGroup m), r j⁆ = 1 := by
  rw [commutatorElement_def, inv_r, inv_r, r_mul_r, r_mul_r, r_mul_r, one_def]
  congr 1; ring

theorem comm_r_sr (i j : ZMod m) : ⁅(r i : DihedralGroup m), sr j⁆ = r (2 * i) := by
  rw [commutatorElement_def, inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
  congr 1; ring

theorem comm_sr_r (i j : ZMod m) : ⁅(sr j : DihedralGroup m), r i⁆ = r (-(2 * i)) := by
  rw [← commutatorElement_inv, comm_r_sr, inv_r]

theorem comm_sr_sr (i j : ZMod m) : ⁅(sr i : DihedralGroup m), sr j⁆ = r (2 * (j - i)) := by
  rw [commutatorElement_def, inv_sr, inv_sr, sr_mul_sr, r_mul_sr, sr_mul_sr]
  congr 1; ring

theorem pow_mem_lcs (n : ℕ) :
    (r (2 ^ n) : DihedralGroup m) ∈ (⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries n := by
  induction n with
  | zero => exact mem_top _
  | succ n ih =>
    rw [lowerCentralSeries_succ, pow_succ', ← comm_r_sr (2 ^ n) 0]
    exact commutator_mem_commutator ih (mem_top _)

theorem lcs_le_Rt (n : ℕ) :
    (⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries (n + 1) ≤ Rt m (n + 1) := by
  induction n with
  | zero =>
    rw [lowerCentralSeries_succ, commutator_le]
    rintro (i | i) _ (j | j) _
    · rw [comm_r_r]; exact one_mem _
    · rw [comm_r_sr]; exact ⟨i, by rw [zero_add, pow_one]⟩
    · rw [comm_sr_r]; exact ⟨-j, by rw [zero_add, pow_one, mul_neg]⟩
    · rw [comm_sr_sr]; exact ⟨j - i, by rw [zero_add, pow_one]⟩
  | succ n ih =>
    rw [lowerCentralSeries_succ, commutator_le]
    intro a ha b _
    obtain ⟨t, rfl⟩ := ih ha
    rcases b with j | j
    · rw [comm_r_r]; exact one_mem _
    · rw [comm_r_sr]; exact ⟨t, by rw [pow_succ' 2 (n + 1), mul_assoc]⟩

theorem lcs_eq_Rt {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : Subgroup (DihedralGroup m)).lowerCentralSeries n = Rt m n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine le_antisymm (lcs_le_Rt k) ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective t
  have : (r (2 ^ (k + 1) * (z : ZMod m)) : DihedralGroup m) = r (2 ^ (k + 1)) ^ z := by
    rw [r_zpow]
  rw [this]
  exact zpow_mem (pow_mem_lcs _) z

theorem two_pow_cast_ne {a n : ℕ} (h : n < a) : ((2 : ZMod (2 ^ a)) ^ n) ≠ 0 := by
  intro h0
  have : (((2 ^ n : ℕ)) : ZMod (2 ^ a)) = 0 := by push_cast; exact h0
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by positivity) this
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) h
  omega

end Dihedral

/-! ### central-series.15 -/

section Infinite

open DihedralGroup

theorem dinf_lower_never_stops (n : ℕ) :
    (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n
      ≠ (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries (n + 1) := by
  intro h
  cases n with
  | zero =>
    have : (sr 0 : DihedralGroup 0) ∈ Rt 0 1 := by
      apply lcs_le_Rt 0
      rw [← h]; exact mem_top _
    obtain ⟨t, ht⟩ := this
    cases ht
  | succ n =>
    have : (r (2 ^ (n + 1)) : DihedralGroup 0) ∈ Rt 0 (n + 2) := by
      apply lcs_le_Rt (n + 1)
      rw [← h]; exact pow_mem_lcs _
    obtain ⟨t, ht⟩ := this
    have e : (2 : ℤ) ^ (n + 1) = 2 ^ (n + 2) * (show ℤ from t) := r.inj ht
    rw [pow_succ (2 : ℤ) (n + 1), mul_assoc] at e
    have h2 : (2 : ℤ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have := mul_left_cancel₀ h2 (a := (2 : ℤ) ^ (n + 1)) (b := 1) (c := 2 * (show ℤ from t))
      (by rw [mul_one]; exact e)
    omega

/-- The restricted product of the groups `D_{2^{k+1}}`, `k ≥ 0`. -/
def P : Subgroup (∀ k : ℕ, DihedralGroup (2 ^ (k + 1))) where
  carrier := {f | {k | f k ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    refine (ha.union hb).subset fun k hk => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hk (by rw [Pi.mul_apply, hc.1, hc.2, mul_one])
  inv_mem' := by
    intro a ha
    simpa using ha

def single (k : ℕ) (x : DihedralGroup (2 ^ (k + 1))) : P :=
  ⟨Pi.mulSingle k x, by
    refine (Set.finite_singleton k).subset fun j hj => ?_
    by_contra h
    exact hj (Pi.mulSingle_eq_of_ne h _)⟩

theorem comm_single (k : ℕ) (x : DihedralGroup (2 ^ (k + 1))) (y : P) :
    ⁅single k x, y⁆ = single k ⁅x, y.1 k⁆ := by
  apply Subtype.ext
  funext j
  show ⁅(single k x).1 j, y.1 j⁆ = (single k ⁅x, y.1 k⁆).1 j
  by_cases h : j = k
  · subst h; simp [single]
  · have e : ∀ v, (single k v).1 j = 1 := fun v => by simp [single, Pi.mulSingle, Function.update, h]
    rw [e, e, commutatorElement_one_left]

theorem single_mem_iff (k n : ℕ) (x : DihedralGroup (2 ^ (k + 1))) :
    single k x ∈ upperCentralSeries P n
      ↔ x ∈ upperCentralSeries (DihedralGroup (2 ^ (k + 1))) n := by
  induction n generalizing x with
  | zero =>
    simp only [upperCentralSeries_zero, mem_bot]
    constructor
    · intro h
      have := congrArg (fun f : P => f.1 k) h
      simpa [single] using this
    · rintro rfl
      exact Subtype.ext (Pi.mulSingle_one k)
  | succ n ih =>
    simp only [mem_upperCentralSeries_succ_iff]
    constructor
    · intro h y
      have := h (single k y)
      rw [comm_single, ih] at this
      simpa [single] using this
    · intro h y
      rw [comm_single, ih]
      exact h _

theorem dihedral_two_pow_nil (a : ℕ) :
    (⊤ : Subgroup (DihedralGroup (2 ^ a))).lowerCentralSeries (a + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [lcs_eq_Rt (by omega)] at hg
  obtain ⟨t, rfl⟩ := hg
  have : ((2 : ZMod (2 ^ a)) ^ a) = 0 := by
    have := ZMod.natCast_self (2 ^ a)
    push_cast at this
    exact this
  rw [mem_bot, pow_succ, this, zero_mul, zero_mul]; rfl

theorem sum_upper_never_stops (n : ℕ) :
    upperCentralSeries P n ≠ upperCentralSeries P (n + 1) := by
  intro h
  have st : upperCentralSeries (DihedralGroup (2 ^ (n + 1 + 1))) n
      = upperCentralSeries (DihedralGroup (2 ^ (n + 1 + 1))) (n + 1) := by
    ext x
    rw [← single_mem_iff (n + 1), ← single_mem_iff (n + 1), h]
  have nil : Group.IsNilpotent (DihedralGroup (2 ^ (n + 1 + 1))) :=
    nilpotent_iff_lowerCentralSeries.mpr ⟨_, dihedral_two_pow_nil _⟩
  have top : upperCentralSeries (DihedralGroup (2 ^ (n + 1 + 1))) n = ⊤ := by
    have hc := upperCentralSeries_nilpotencyClass (G := DihedralGroup (2 ^ (n + 1 + 1)))
    rcases le_total n (Group.nilpotencyClass (DihedralGroup (2 ^ (n + 1 + 1)))) with hle | hle
    · rw [← stall st _ hle, hc]
    · exact top_le_iff.mp (hc ▸ upperCentralSeries_mono _ hle)
  have bot := lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr top
  have := pow_mem_lcs (m := 2 ^ (n + 1 + 1)) n
  rw [bot, mem_bot, one_def] at this
  exact two_pow_cast_ne (by omega) (r.inj this)

end Infinite

/-- `x.grp.nilpotent.central-series.15.solution`. -/
theorem stabilisation :
    (∀ (G : Type*) [Group G] [Finite G],
      (∃ k, ∀ i, k ≤ i → upperCentralSeries G i = upperCentralSeries G k) ∧
      (∃ l, ∀ i, l ≤ i → (⊤ : Subgroup G).lowerCentralSeries i
        = (⊤ : Subgroup G).lowerCentralSeries l)) ∧
    (∀ (G : Type*) [Group G] (k : ℕ), upperCentralSeries G k = upperCentralSeries G (k + 1) →
      center (G ⧸ upperCentralSeries G k) = ⊥) ∧
    (∀ (G : Type*) [Group G] (l : ℕ), (⊤ : Subgroup G).lowerCentralSeries l
        = (⊤ : Subgroup G).lowerCentralSeries (l + 1) →
      ⁅(⊤ : Subgroup G).lowerCentralSeries l, (⊤ : Subgroup G)⁆
        = (⊤ : Subgroup G).lowerCentralSeries l ∧
      upperCentralSeries (G ⧸ (⊤ : Subgroup G).lowerCentralSeries l) l = ⊤) ∧
    (∀ (G : Type*) [Group G] (k l : ℕ), upperCentralSeries G k = upperCentralSeries G (k + 1) →
      (⊤ : Subgroup G).lowerCentralSeries l = (⊤ : Subgroup G).lowerCentralSeries (l + 1) →
      (upperCentralSeries G k = ⊤ ↔ (⊤ : Subgroup G).lowerCentralSeries l = ⊥)) ∧
    (∀ n, (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries n
      ≠ (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries (n + 1)) ∧
    (∀ n, upperCentralSeries P n ≠ upperCentralSeries P (n + 1)) := by
  refine ⟨?_, fun G _ k h => center_quot_eq_bot h, ?_, ?_, dinf_lower_never_stops,
    sum_upper_never_stops⟩
  · intro G _ _
    constructor
    · obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (upperCentralSeries G)
      wlog h : a < b generalizing a b
      · exact this b a hab.symm he.symm (by omega)
      exact ⟨a, stall (le_antisymm (upperCentralSeries_mono G (by omega))
        (he ▸ upperCentralSeries_mono G (by omega)))⟩
    · obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun n => (⊤ : Subgroup G).lowerCentralSeries n)
      wlog h : a < b generalizing a b
      · exact this b a hab.symm he.symm (by omega)
      have mono := lowerCentralSeries_antitone (⊤ : Subgroup G)
      exact ⟨a, lstall (le_antisymm (he.trans_le (mono (by omega))) (mono (by omega)))⟩
  · intro G _ l h
    refine ⟨h.symm, ?_⟩
    rw [← lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top]
    have := map_lowerCentralSeries (⊤ : Subgroup G)
      (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries l)) l
    rw [QuotientGroup.map_mk'_self, map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
      at this
    exact this.symm
  · intro G _ k l hk hl
    have mono := lowerCentralSeries_antitone (⊤ : Subgroup G)
    constructor
    · intro h
      have b := lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr h
      rcases le_total l k with hlk | hlk
      · rw [← lstall hl k hlk, b]
      · exact le_bot_iff.mp (b ▸ mono hlk)
    · intro h
      have t := lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp h
      rcases le_total k l with hkl | hkl
      · rw [← stall hk l hkl, t]
      · exact top_le_iff.mp (t ▸ upperCentralSeries_mono G hkl)

/-! ### central-series.16 -/

/-- A central series of length `m` all of whose factors have prime order. -/
def PrimeSeries (G : Type*) [Group G] (m : ℕ) (C : ℕ → Subgroup G) : Prop :=
  C 0 = ⊥ ∧ C m = ⊤ ∧ ∀ i < m, C i ≤ C (i + 1) ∧ ⁅C (i + 1), (⊤ : Subgroup G)⁆ ≤ C i ∧
    ((C i).relIndex (C (i + 1))).Prime

universe u in
theorem exists_primeSeries (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ m C, PrimeSeries G m C := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    rcases subsingleton_or_nontrivial G with hs | hs
    · exact ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun i hi => absurd hi (by omega)⟩
    have zc : Nontrivial (center G) :=
      (nontrivial_iff_ne_bot _).mpr (Group.IsNilpotent.center_ne_bot G)
    have h1 : 1 < Nat.card (center G) := Finite.one_lt_card
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt h1)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
    set N := zpowers (z : G) with hN
    have Nc : N ≤ center G := zpowers_le.mpr z.2
    have Nn : N.Normal := ⟨fun x hx g => by
      have := mem_center_iff.mp (Nc hx) g
      rw [this, mul_inv_cancel_right]; exact hx⟩
    have cN : Nat.card N = p := by rw [hN, Nat.card_zpowers, orderOf_coe, hz]
    have lt : Nat.card (G ⧸ N) < n := by
      have := card_eq_card_quotient_mul_card_subgroup N
      rw [cN, h] at this
      have : 0 < Nat.card (G ⧸ N) := Nat.card_pos
      have := hp.two_le
      nlinarith
    obtain ⟨m, D, D0, Dm, Ds⟩ := ih _ lt (G ⧸ N) rfl
    set f := QuotientGroup.mk' N with hf
    have sur : Function.Surjective f := QuotientGroup.mk'_surjective N
    let C : ℕ → Subgroup G := fun i => match i with
      | 0 => ⊥
      | j + 1 => (D j).comap f
    have C1 : C 1 = N := by
      show (D 0).comap f = N
      rw [D0, MonoidHom.comap_bot, hf, QuotientGroup.ker_mk']
    refine ⟨m + 1, C, rfl, ?_, ?_⟩
    · show (D m).comap f = ⊤
      rw [Dm, comap_top]
    · intro i hi
      cases i with
      | zero =>
        refine ⟨bot_le, ?_, ?_⟩
        · rw [C1, commutator_le]
          intro a ha b _
          have := mem_center_iff.mp (Nc ha) b
          show ⁅a, b⁆ ∈ (⊥ : Subgroup G)
          rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
          exact this.symm
        · show ((⊥ : Subgroup G).relIndex (C 1)).Prime
          rw [relIndex_bot_left, C1, cN]; exact hp
      | succ j =>
        obtain ⟨a, b, c⟩ := Ds j (by omega)
        refine ⟨comap_mono a, ?_, ?_⟩
        · show ⁅(D (j + 1)).comap f, ⊤⁆ ≤ (D j).comap f
          rw [← map_le_iff_le_comap, map_commutator, map_top_of_surjective f sur,
            map_comap_eq_self_of_surjective sur]
          exact b
        · show (((D j).comap f).relIndex ((D (j + 1)).comap f)).Prime
          rw [relIndex_comap, map_comap_eq_self_of_surjective sur]
          exact c

/-- `x.grp.nilpotent.central-series.16.solution`. -/
theorem refine_to_prime_factors :
    (∀ (G : Type*) [Group G] [Finite G] (n : ℕ) (C : ℕ → Subgroup G), C 0 = ⊥ → C n = ⊤ →
      (∀ i < n, C i ≤ C (i + 1) ∧ ⁅C (i + 1), (⊤ : Subgroup G)⁆ ≤ C i) →
      ∃ m D, PrimeSeries G m D) ∧
    (∀ (G : Type*) [Group G] (A B H : Subgroup G), A ≤ H → H ≤ B → ⁅B, (⊤ : Subgroup G)⁆ ≤ A →
      ⁅H, (⊤ : Subgroup G)⁆ ≤ A ∧ ⁅B, (⊤ : Subgroup G)⁆ ≤ H ∧ H.Normal) ∧
    (∃ (n : ℕ) (C : ℕ → Subgroup (Multiplicative ℤ)), C 0 = ⊥ ∧ C n = ⊤ ∧
      ∀ i < n, C i ≤ C (i + 1) ∧ ⁅C (i + 1), (⊤ : Subgroup (Multiplicative ℤ))⁆ ≤ C i) ∧
    ¬ ∃ m D, PrimeSeries (Multiplicative ℤ) m D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ n C h0 hn hs
    have : Group.IsNilpotent G := by
      refine (nilpotent_iff_finite_ascending_central_series G).mpr ⟨n, fun i => C (min i n), ?_,
        by simpa using hn⟩
      refine ⟨by simpa using h0, fun x i hx g => ?_⟩
      by_cases hi : i < n
      · dsimp only at hx ⊢
        rw [min_eq_left (by omega : i + 1 ≤ n)] at hx
        rw [min_eq_left hi.le]
        exact (hs i hi).2 (commutator_mem_commutator hx (mem_top g))
      · dsimp only
        rw [min_eq_right (by omega : n ≤ i), hn]; exact mem_top _
    exact exists_primeSeries G
  · intro G _ A B H hAH hHB hB
    have h1 : ⁅H, (⊤ : Subgroup G)⁆ ≤ A := (commutator_mono hHB le_rfl).trans hB
    refine ⟨h1, hB.trans hAH, ⟨fun x hx g => ?_⟩⟩
    have : ⁅g, x⁆ ∈ H := by
      have c : ⁅x, g⁆ ∈ A := h1 (commutator_mem_commutator hx (mem_top g))
      rw [← commutatorElement_inv]
      exact inv_mem (hAH c)
    have := mul_mem this hx
    simpa [commutatorElement_def] using this
  · refine ⟨1, fun i => if i = 0 then ⊥ else ⊤, rfl, rfl, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this
    refine ⟨bot_le, ?_⟩
    rw [commutator_le]
    intro a _ b _
    show ⁅a, b⁆ ∈ (⊥ : Subgroup (Multiplicative ℤ))
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  · rintro ⟨m, D, D0, Dm, Ds⟩
    have : ∀ i ≤ m, D i = ⊥ := by
      intro i
      induction i with
      | zero => intro _; exact D0
      | succ i ih =>
        intro hi
        have p := (Ds i (by omega)).2.2
        rw [ih (by omega), relIndex_bot_left] at p
        have : Finite (D (i + 1)) := Nat.finite_of_card_ne_zero p.ne_zero
        rw [eq_bot_iff]
        intro x hx
        have fin : IsOfFinOrder (⟨x, hx⟩ : D (i + 1)) := isOfFinOrder_of_finite _
        have fin' : IsOfFinOrder x := (Submonoid.isOfFinOrder_coe).mpr fin
        obtain ⟨k, hk, e⟩ := fin'.exists_pow_eq_one
        have : (k : ℤ) * x.toAdd = 0 := by
          have := congrArg Multiplicative.toAdd e
          simpa using this
        rcases mul_eq_zero.mp this with h | h
        · omega
        · rw [mem_bot]; exact Multiplicative.toAdd.injective h
    have e := this m le_rfl
    rw [Dm] at e
    have : (Multiplicative.ofAdd (1 : ℤ)) ∈ (⊥ : Subgroup (Multiplicative ℤ)) := e ▸ mem_top _
    rw [mem_bot] at this
    exact one_ne_zero (Multiplicative.ofAdd.injective (this.trans ofAdd_zero.symm))

/-! ### central-series.17 -/

section Ex17

variable {G : Type*} [Group G]

/-- The set of terms of the upper series equals the set of terms of the lower series. -/
def Same (G : Type*) [Group G] : Prop :=
  Set.range (fun n => upperCentralSeries G n)
    = Set.range (fun n => (⊤ : Subgroup G).lowerCentralSeries n)

/-- `Z_c = G` with `c` least and `Z_i = γ_{c+1-i}`. -/
def Matched (G : Type*) [Group G] (c : ℕ) : Prop :=
  upperCentralSeries G c = ⊤ ∧ (∀ c' < c, upperCentralSeries G c' ≠ ⊤) ∧
    ∀ i ≤ c, upperCentralSeries G i = (⊤ : Subgroup G).lowerCentralSeries (c - i)

theorem same_of_matched {c : ℕ} (h : Matched G c) : Same G := by
  obtain ⟨t, -, e⟩ := h
  have b : (⊤ : Subgroup G).lowerCentralSeries c = ⊥ := by
    have := e 0 (by omega)
    simpa using this.symm
  apply Set.Subset.antisymm
  · rintro _ ⟨n, rfl⟩
    rcases le_total n c with hn | hn
    · exact ⟨c - n, (e n hn).symm⟩
    · refine ⟨0, ?_⟩
      exact (top_le_iff.mp (t ▸ upperCentralSeries_mono G hn)).symm
  · rintro _ ⟨n, rfl⟩
    rcases le_total n c with hn | hn
    · refine ⟨c - n, ?_⟩
      show upperCentralSeries G (c - n) = _
      rw [e _ (by omega), Nat.sub_sub_self hn]
    · refine ⟨0, ?_⟩
      show ⊥ = _
      exact (le_bot_iff.mp (b ▸ lowerCentralSeries_antitone _ hn)).symm

theorem matched_of_same (h : Same G) :
    ∃ _ : Group.IsNilpotent G, Matched G (Group.nilpotencyClass G) := by
  have : (⊥ : Subgroup G) ∈ Set.range (fun n => (⊤ : Subgroup G).lowerCentralSeries n) :=
    h ▸ ⟨0, upperCentralSeries_zero G⟩
  obtain ⟨j, hj⟩ := this
  have nil : Group.IsNilpotent G := nilpotent_iff_lowerCentralSeries.mpr ⟨j, hj⟩
  refine ⟨nil, ?_⟩
  set c := Group.nilpotencyClass G with hc
  have Ut : ∀ n, upperCentralSeries G n = ⊤ ↔ c ≤ n := fun n =>
    upperCentralSeries_eq_top_iff_nilpotencyClass_le
  have Lb : ∀ n, (⊤ : Subgroup G).lowerCentralSeries n = ⊥ ↔ c ≤ n := fun n =>
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le
  refine ⟨(Ut c).mpr le_rfl, fun c' h' e => by have := (Ut c').mp e; omega, ?_⟩
  let f : Fin (c + 1) → Subgroup G := fun i => upperCentralSeries G i
  let g : Fin (c + 1) → Subgroup G := fun i => (⊤ : Subgroup G).lowerCentralSeries (c - i)
  have fm : StrictMono f := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine lt_of_le_of_ne (upperCentralSeries_mono G (by simp)) fun e => ?_
    have e' : upperCentralSeries G (i : ℕ) = upperCentralSeries G ((i : ℕ) + 1) := e
    have := stall e' c (by omega)
    rw [(Ut c).mpr le_rfl] at this
    have := (Ut i).mp this.symm
    omega
  have gm : StrictMono g := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hi := i.2
    have e1 : c - (i : ℕ) = (c - ((i : ℕ) + 1)) + 1 := by omega
    show (⊤ : Subgroup G).lowerCentralSeries (c - (i : ℕ))
      < (⊤ : Subgroup G).lowerCentralSeries (c - ((i : ℕ) + 1))
    refine lt_of_le_of_ne (lowerCentralSeries_antitone _ (by omega)) fun e => ?_
    rw [e1] at e
    have := lstall e.symm c (by omega)
    rw [(Lb c).mpr le_rfl] at this
    have := (Lb _).mp this.symm
    omega
  have rf : Set.range f = Set.range (fun n => upperCentralSeries G n) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro _ ⟨n, rfl⟩
      rcases le_total n c with hn | hn
      · exact ⟨⟨n, by omega⟩, rfl⟩
      · exact ⟨⟨c, by omega⟩, ((Ut c).mpr le_rfl).trans ((Ut n).mpr hn).symm⟩
  have rg : Set.range g = Set.range (fun n => (⊤ : Subgroup G).lowerCentralSeries n) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨n, rfl⟩
      rcases le_total n c with hn | hn
      · refine ⟨⟨c - n, by omega⟩, ?_⟩
        show (⊤ : Subgroup G).lowerCentralSeries (c - (c - n)) = _
        rw [Nat.sub_sub_self hn]
      · refine ⟨⟨0, by omega⟩, ?_⟩
        show (⊤ : Subgroup G).lowerCentralSeries (c - 0) = _
        exact ((Lb _).mpr (by omega)).trans ((Lb n).mpr hn).symm
  have : f = g := (fm.range_inj_of_wellFoundedLT gm).mp (rf.trans (h.trans rg.symm))
  intro i hi
  exact congrFun this ⟨i, by omega⟩

theorem same_iff : Same G ↔ ∃ c, Matched G c :=
  ⟨fun h => ⟨_, (matched_of_same h).2⟩, fun ⟨_, h⟩ => same_of_matched h⟩

theorem same_of_class_le_one [Group.IsNilpotent G] (h : Group.nilpotencyClass G ≤ 1) : Same G := by
  apply same_of_matched (c := Group.nilpotencyClass G)
  have Ut : ∀ n, upperCentralSeries G n = ⊤ ↔ Group.nilpotencyClass G ≤ n := fun n =>
    upperCentralSeries_eq_top_iff_nilpotencyClass_le
  refine ⟨(Ut _).mpr le_rfl, fun c' h' e => by have := (Ut c').mp e; omega, fun i hi => ?_⟩
  have : (i = 0 ∧ Group.nilpotencyClass G - i = Group.nilpotencyClass G) ∨
      (i = Group.nilpotencyClass G ∧ Group.nilpotencyClass G - i = 0) := by omega
  rcases this with ⟨h0, e⟩ | ⟨h0, e⟩
  · rw [e, h0, upperCentralSeries_zero,
      (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le).mpr le_rfl]
  · rw [e, h0, (Ut _).mpr le_rfl, lowerCentralSeries_zero]

theorem same_class_two [Group.IsNilpotent G] (h : Group.nilpotencyClass G = 2) :
    Same G ↔ center G = commutator G := by
  have Ut : ∀ n, upperCentralSeries G n = ⊤ ↔ 2 ≤ n := fun n => by
    rw [← h]; exact upperCentralSeries_eq_top_iff_nilpotencyClass_le
  have Lb : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ :=
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h.le
  have L1 : (⊤ : Subgroup G).lowerCentralSeries 1 = commutator G := by
    rw [top_lowerCentralSeries_one]
  constructor
  · intro s
    have := (matched_of_same s).2.2.2 1 (by omega)
    rw [h, upperCentralSeries_one] at this
    rw [this, ← L1]
  · intro e
    apply same_of_matched (c := 2)
    refine ⟨(Ut 2).mpr le_rfl, fun c' h' x => by have := (Ut c').mp x; omega, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [upperCentralSeries_zero]; exact Lb.symm
    · rw [upperCentralSeries_one, e, ← L1]
    · rw [(Ut 2).mpr le_rfl]; rfl

/-! Finite tests. -/

theorem same_of_finsets [Fintype G] [DecidableEq G] (c : ℕ)
    (hc : ∀ m ≤ c, ∀ a ∈ Lf G m, ∀ b ∈ Lf G m, a * b ∈ Lf G m)
    (t : Zf G c = Finset.univ) (nt : ∀ c' < c, Zf G c' ≠ Finset.univ)
    (e : ∀ i ≤ c, Zf G i = Lf G (c - i)) : Same G := by
  have Ut : ∀ n, upperCentralSeries G n = ⊤ ↔ Zf G n = Finset.univ := by
    intro n
    rw [eq_top_iff', Finset.eq_univ_iff_forall]
    exact forall_congr' fun x => mem_Zf n x
  apply same_of_matched (c := c)
  refine ⟨(Ut c).mpr t, fun c' h x => nt c' h ((Ut c').mp x), fun i hi => ?_⟩
  ext x
  rw [mem_Zf, mem_Lf c hc (c - i) (by omega), e i hi]

theorem not_same_of_finsets [Fintype G] [DecidableEq G] (c i : ℕ) (hi : i ≤ c)
    (hc : ∀ m ≤ c, ∀ a ∈ Lf G m, ∀ b ∈ Lf G m, a * b ∈ Lf G m)
    (t : Zf G c = Finset.univ) (nt : ∀ c' < c, Zf G c' ≠ Finset.univ)
    (e : Zf G i ≠ Lf G (c - i)) : ¬ Same G := by
  intro s
  obtain ⟨c0, t0, m0, e0⟩ := same_iff.mp s
  have Ut : ∀ n, upperCentralSeries G n = ⊤ ↔ Zf G n = Finset.univ := by
    intro n
    rw [eq_top_iff', Finset.eq_univ_iff_forall]
    exact forall_congr' fun x => mem_Zf n x
  have : c0 = c := by
    rcases lt_trichotomy c0 c with h | h | h
    · exact absurd ((Ut c0).mp t0) (nt c0 h)
    · exact h
    · exact absurd ((Ut c).mpr t) (m0 c h)
  subst this
  apply e
  ext x
  rw [← mem_Zf, e0 i hi, mem_Lf c0 hc (c0 - i) (by omega)]

theorem D4_same : Same (DihedralGroup 4) := by
  refine same_of_finsets 2 ?_ ?_ ?_ ?_ <;> decide +kernel

theorem Q8_same : Same (QuaternionGroup 2) := by
  refine same_of_finsets 2 ?_ ?_ ?_ ?_ <;> decide +kernel

theorem D8_same : Same (DihedralGroup 8) := by
  refine same_of_finsets 3 ?_ ?_ ?_ ?_ <;> decide +kernel

theorem C2D4_not_same : ¬ Same (Multiplicative (ZMod 2) × DihedralGroup 4) := by
  refine not_same_of_finsets 2 1 (by omega) ?_ ?_ ?_ ?_ <;> decide +kernel

theorem S3_series : center (Equiv.Perm (Fin 3)) = ⊥ ∧
    (∀ n, upperCentralSeries (Equiv.Perm (Fin 3)) n = ⊥) ∧
    (∀ n, (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries (n + 1)
      = alternatingGroup (Fin 3)) ∧ ¬ Same (Equiv.Perm (Fin 3)) := by
  have z : center (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_center_iff] at hx
    rw [mem_bot]
    revert x
    decide +kernel
  have U : ∀ n, upperCentralSeries (Equiv.Perm (Fin 3)) n = ⊥ := by
    intro n
    have st : upperCentralSeries (Equiv.Perm (Fin 3)) 0
        = upperCentralSeries (Equiv.Perm (Fin 3)) (0 + 1) := by
      rw [upperCentralSeries_zero, zero_add, upperCentralSeries_one, z]
    rw [stall st n (by omega), upperCentralSeries_zero]
  have L : ∀ n, (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries (n + 1)
      = alternatingGroup (Fin 3) := by
    intro n
    have mA : ∀ x : Equiv.Perm (Fin 3), x ∈ alternatingGroup (Fin 3) ↔ Equiv.Perm.sign x = 1 :=
      fun x => Equiv.Perm.mem_alternatingGroup
    have le : ∀ A : Subgroup (Equiv.Perm (Fin 3)), ⁅A, ⊤⁆ ≤ alternatingGroup (Fin 3) := by
      intro A
      rw [commutator_le]
      intro a _ b _
      rw [mA, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    have gen : ∀ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 →
        ∃ a b : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 ∧ a * b * a⁻¹ * b⁻¹ = x := by
      decide +kernel
    have ge : alternatingGroup (Fin 3) ≤ ⁅alternatingGroup (Fin 3), ⊤⁆ := by
      intro x hx
      obtain ⟨a, b, ha, e⟩ := gen x ((mA x).mp hx)
      rw [← e, ← commutatorElement_def]
      exact commutator_mem_commutator ((mA a).mpr ha) (mem_top b)
    induction n with
    | zero =>
      rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
      exact le_antisymm (le _) (ge.trans (commutator_mono le_top le_rfl))
    | succ n ih =>
      rw [lowerCentralSeries_succ, ih]
      exact le_antisymm (le _) ge
  refine ⟨z, U, L, fun s => ?_⟩
  have : alternatingGroup (Fin 3) ∈ Set.range
      (fun n => upperCentralSeries (Equiv.Perm (Fin 3)) n) := s ▸ ⟨1, L 0⟩
  obtain ⟨n, hn⟩ := this
  simp only [U] at hn
  have : (finRotate 3) ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  rw [← hn, mem_bot] at this
  revert this
  decide

/-! Direct products. -/

theorem ucs_prod {H : Type*} [Group H] (n : ℕ) :
    upperCentralSeries (G × H) n = (upperCentralSeries G n).prod (upperCentralSeries H n) := by
  induction n with
  | zero => simp only [upperCentralSeries_zero, bot_prod_bot]
  | succ n ih =>
    ext ⟨a, b⟩
    rw [mem_prod, mem_upperCentralSeries_succ_iff, mem_upperCentralSeries_succ_iff,
      mem_upperCentralSeries_succ_iff, ih]
    constructor
    · intro h
      exact ⟨fun y => (h (y, 1)).1, fun y => (h (1, y)).2⟩
    · rintro ⟨x, y⟩ ⟨u, v⟩
      exact ⟨x u, y v⟩

theorem prod_same_iff {H : Type*} [Group H] [Nontrivial G] [Nontrivial H]
    (sG : Same G) (sH : Same H) :
    ∃ (_ : Group.IsNilpotent G) (_ : Group.IsNilpotent H),
      (Same (G × H) ↔ Group.nilpotencyClass G = Group.nilpotencyClass H) := by
  obtain ⟨nG, mG⟩ := matched_of_same sG
  obtain ⟨nH, mH⟩ := matched_of_same sH
  refine ⟨nG, nH, ?_⟩
  constructor
  · intro s
    obtain ⟨_, m⟩ := matched_of_same s
    by_contra ne
    have cl := Group.nilpotencyClass_prod (G₁ := G) (G₂ := H)
    have pos : 1 ≤ Group.nilpotencyClass (G × H) := by
      rw [Nat.one_le_iff_ne_zero, Ne, Group.nilpotencyClass_zero_iff_subsingleton]
      exact not_subsingleton _
    have e := m.2.2 1 pos
    rw [ucs_prod, top_lowerCentralSeries_prod, upperCentralSeries_one,
      upperCentralSeries_one] at e
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · have l : (⊤ : Subgroup G).lowerCentralSeries (Group.nilpotencyClass (G × H) - 1) = ⊥ :=
        lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
      rw [l] at e
      apply Group.IsNilpotent.center_ne_bot G
      rw [eq_bot_iff]
      intro x hx
      have : (x, (1 : H)) ∈ (center G).prod (center H) := ⟨hx, one_mem _⟩
      rw [e] at this
      exact this.1
    · have l : (⊤ : Subgroup H).lowerCentralSeries (Group.nilpotencyClass (G × H) - 1) = ⊥ :=
        lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
      rw [l] at e
      apply Group.IsNilpotent.center_ne_bot H
      rw [eq_bot_iff]
      intro x hx
      have : ((1 : G), x) ∈ (center G).prod (center H) := ⟨one_mem _, hx⟩
      rw [e] at this
      exact this.2
  · intro h
    apply same_of_matched (c := Group.nilpotencyClass G)
    obtain ⟨t1, m1, e1⟩ := mG
    obtain ⟨t2, m2, e2⟩ := mH
    rw [← h] at t2 e2
    refine ⟨?_, ?_, ?_⟩
    · rw [ucs_prod, t1, t2, top_prod_top]
    · intro c' hc' e
      apply m1 c' hc'
      rw [eq_top_iff']
      intro x
      have : ((x, 1) : G × H) ∈ upperCentralSeries (G × H) c' := e ▸ mem_top _
      rw [ucs_prod] at this
      exact this.1
    · intro i hi
      rw [ucs_prod, top_lowerCentralSeries_prod, e1 i hi, e2 i hi]

/-! Groups of order `p^3` and dihedral 2-groups. -/

theorem p_cubed_same (p : ℕ) [Fact p.Prime] (h : Nat.card G = p ^ 3)
    (nab : ¬ ∀ a b : G, a * b = b * a) :
    Same G ∧ center G = commutator G ∧ ∃ _ : Group.IsNilpotent G, Group.nilpotencyClass G = 2 := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ hp.ne_zero)
  have pg : IsPGroup p G := IsPGroup.of_card h
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, h]
    exact Nat.one_lt_pow (by omega) hp.one_lt
  have zn := pg.center_nontrivial
  obtain ⟨k, hk⟩ := (pg.to_subgroup (center G)).exists_card_eq
  have tot := card_eq_card_quotient_mul_card_subgroup (center G)
  have k0 : k ≠ 0 := by
    rintro rfl
    have : 1 < Nat.card (center G) := Finite.one_lt_card
    rw [hk] at this; simp at this
  have k3 : k ≠ 3 := by
    rintro rfl
    have : center G = ⊤ := eq_top_of_card_eq _ (by rw [hk, h])
    exact nab fun a b => mem_center_iff.mp (this ▸ mem_top b : b ∈ center G) a
  have kle : k ≤ 3 := by
    have : p ^ k ∣ p ^ 3 := by rw [← hk, ← h]; exact card_subgroup_dvd_card _
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp this
  have k2 : k ≠ 2 := by
    rintro rfl
    have q : Nat.card (G ⧸ center G) = p := by
      rw [h, hk, pow_succ' p 2] at tot
      exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) tot).symm
    have := isCyclic_of_prime_card q
    have := isMulCommutative_of_isCyclic_quotient_center_self G
    exact nab this.is_comm.comm
  have k1 : k = 1 := by omega
  subst k1
  have q : Nat.card (G ⧸ center G) = p ^ 2 := by
    rw [h, hk, pow_one, pow_succ p 2] at tot
    exact (Nat.eq_of_mul_eq_mul_right hp.pos tot).symm
  have qc := IsPGroup.isMulCommutative_of_card_eq_prime_sq q
  have le : commutator G ≤ center G := by
    rw [commutator_def, commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff (N := center G), ← QuotientGroup.mk'_apply,
      map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact qc.is_comm.comm _ _
  have ne : commutator G ≠ ⊥ := by
    intro e
    apply nab
    intro a b
    have : ⁅a, b⁆ ∈ commutator G := by
      rw [commutator_def]; exact commutator_mem_commutator (mem_top a) (mem_top b)
    rw [e, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  have eq : commutator G = center G := by
    refine eq_of_le_of_card_ge le ?_
    have := two_mul_le_card (bot_le : ⊥ ≤ commutator G) (Ne.symm ne)
    obtain ⟨j, hj⟩ := (pg.to_subgroup (commutator G)).exists_card_eq
    have j0 : j ≠ 0 := by
      rintro rfl
      rw [hj] at this; simp at this
    rw [hk, hj]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have nil : Group.IsNilpotent G := pg.isNilpotent
  have cl : Group.nilpotencyClass G = 2 := by
    have l2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ := by
      apply lowerCentralSeries_succ_eq_bot
      rw [top_lowerCentralSeries_one, eq]
    have a := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp l2
    have b : ¬ Group.nilpotencyClass G ≤ 1 := by
      intro c
      have := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr c
      rw [top_lowerCentralSeries_one] at this
      exact ne this
    omega
  exact ⟨(same_class_two cl).mpr eq.symm, eq.symm, nil, cl⟩

open DihedralGroup in
theorem dihedral_two_pow_same (a : ℕ) (ha : 1 ≤ a) :
    (∀ i < a, upperCentralSeries (DihedralGroup (2 ^ a)) i = Rt (2 ^ a) (a - i)) ∧
    (∀ j, 1 ≤ j → (⊤ : Subgroup (DihedralGroup (2 ^ a))).lowerCentralSeries j = Rt (2 ^ a) j) ∧
    Matched (DihedralGroup (2 ^ a)) a ∧ Same (DihedralGroup (2 ^ a)) := by
  have two_a : ((2 : ZMod (2 ^ a)) ^ a) = 0 := by
    have := ZMod.natCast_self (2 ^ a)
    push_cast at this
    exact this
  have bot : Rt (2 ^ a) a = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨t, rfl⟩
    rw [mem_bot, two_a, zero_mul]; rfl
  have half : ∀ i, i + 1 < a → ∀ k : ZMod (2 ^ a),
      (∃ t, 2 * k = 2 ^ (a - i) * t) → ∃ s, k = 2 ^ (a - (i + 1)) * s := by
    intro i hi k ⟨t, ht⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective k
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective t
    have d : ((2 ^ a : ℕ) : ℤ) ∣ 2 ^ (a - i) * y - 2 * x := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      push_cast
      exact ht
    have e1 : a - i = (a - (i + 1)) + 1 := by omega
    have e2 : a = (a - 1) + 1 := by omega
    have d' : (2 : ℤ) ^ (a - 1) ∣ 2 ^ (a - (i + 1)) * y - x := by
      have : (2 : ℤ) * 2 ^ (a - 1) ∣ 2 * (2 ^ (a - (i + 1)) * y - x) := by
        rw [← pow_succ', ← e2, mul_sub, ← mul_assoc, ← pow_succ', ← e1]
        simpa using d
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp this
    have d'' : (2 : ℤ) ^ (a - (i + 1)) ∣ x := by
      have h1 := (pow_dvd_pow (2 : ℤ) (by omega : a - (i + 1) ≤ a - 1)).trans d'
      have h2 : (2 : ℤ) ^ (a - (i + 1)) ∣ 2 ^ (a - (i + 1)) * y := dvd_mul_right _ _
      simpa using dvd_sub h2 h1
    obtain ⟨z, rfl⟩ := d''
    exact ⟨z, by push_cast; rfl⟩
  have U : ∀ i < a, upperCentralSeries (DihedralGroup (2 ^ a)) i = Rt (2 ^ a) (a - i) := by
    intro i
    induction i with
    | zero => intro _; rw [upperCentralSeries_zero, Nat.sub_zero, bot]
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      ext g
      rw [mem_upperCentralSeries_succ_iff, ih]
      constructor
      · intro h
        rcases g with k | k
        · have := h (sr 0)
          rw [comm_r_sr] at this
          obtain ⟨t, ht⟩ := this
          obtain ⟨s, hs⟩ := half i hi k ⟨t, r.inj ht⟩
          exact ⟨s, by rw [hs]⟩
        · exfalso
          have := h (r 1)
          rw [comm_sr_r] at this
          obtain ⟨t, ht⟩ := this
          have e := r.inj ht
          have : 2 * (-1 : ZMod (2 ^ a)) = 2 ^ (a - i) * t := by
            rw [← e]; ring
          obtain ⟨s, hs⟩ := half i hi (-1) ⟨t, this⟩
          have e1 : a - (i + 1) = (a - (i + 1) - 1) + 1 := by omega
          have z : (2 : ZMod (2 ^ a)) ^ (a - 1) * (-1) = 0 := by
            rw [hs, ← mul_assoc, ← pow_add]
            have : a - 1 + (a - (i + 1)) = a + (a - (i + 1) - 1) := by omega
            rw [this, pow_add, two_a, zero_mul, zero_mul]
          rw [mul_neg_one, neg_eq_zero] at z
          exact two_pow_cast_ne (by omega : a - 1 < a) z
      · rintro ⟨t, rfl⟩ y
        rcases y with j | j
        · rw [comm_r_r]; exact one_mem _
        · rw [comm_r_sr]
          refine ⟨t, ?_⟩
          rw [← mul_assoc, ← pow_succ']
          congr 3
          omega
  have L : ∀ j, 1 ≤ j → (⊤ : Subgroup (DihedralGroup (2 ^ a))).lowerCentralSeries j
      = Rt (2 ^ a) j := fun j hj => lcs_eq_Rt hj
  have La : (⊤ : Subgroup (DihedralGroup (2 ^ a))).lowerCentralSeries a = ⊥ := by
    rw [L a ha, bot]
  have Ua : upperCentralSeries (DihedralGroup (2 ^ a)) a = ⊤ :=
    lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp La
  have M : Matched (DihedralGroup (2 ^ a)) a := by
    refine ⟨Ua, fun c' hc' e => ?_, fun i hi => ?_⟩
    · have := lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr e
      have m := pow_mem_lcs (m := 2 ^ a) c'
      rw [this, mem_bot, one_def] at m
      exact two_pow_cast_ne hc' (r.inj m)
    · rcases Nat.lt_or_ge i a with h | h
      · rw [U i h, L (a - i) (by omega)]
      · have : i = a := by omega
        subst this
        rw [Ua, Nat.sub_self, lowerCentralSeries_zero]
  exact ⟨U, L, M, same_of_matched M⟩

theorem class_of_matched [Group.IsNilpotent G] {c : ℕ} (h : Matched G c) :
    Group.nilpotencyClass G = c := by
  refine le_antisymm (upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp h.1) ?_
  by_contra hlt
  exact h.2.1 _ (by omega) upperCentralSeries_nilpotencyClass

theorem D4_matched : Matched (DihedralGroup 4) 2 ∧ Matched (DihedralGroup 8) 3 := by
  have a := (dihedral_two_pow_same 2 (by omega)).2.2.1
  have b := (dihedral_two_pow_same 3 (by omega)).2.2.1
  exact ⟨a, b⟩

theorem D4D4_same : Same (DihedralGroup 4 × DihedralGroup 4) := by
  obtain ⟨n1, n2, h⟩ := prod_same_iff (same_of_matched D4_matched.1)
    (same_of_matched D4_matched.1)
  exact h.mpr rfl

theorem D4D8_test : ¬ Same (DihedralGroup 4 × DihedralGroup 8) ∧
    Nat.card (upperCentralSeries (DihedralGroup 4 × DihedralGroup 8) 1) = 4 ∧
    Nat.card ((⊤ : Subgroup (DihedralGroup 4 × DihedralGroup 8)).lowerCentralSeries 2) = 2 := by
  obtain ⟨n1, n2, h⟩ := prod_same_iff (same_of_matched D4_matched.1)
    (same_of_matched D4_matched.2)
  have c4 := class_of_matched D4_matched.1
  have c8 := class_of_matched D4_matched.2
  have prodcard : ∀ (H : Subgroup (DihedralGroup 4)) (K : Subgroup (DihedralGroup 8)),
      Nat.card (H.prod K) = Nat.card H * Nat.card K := fun H K => by
    rw [Nat.card_congr (H.prodEquiv K).toEquiv, Nat.card_prod]
  refine ⟨fun s => ?_, ?_, ?_⟩
  · have := h.mp s
    omega
  · have z4 : Nat.card (upperCentralSeries (DihedralGroup 4) 1) = 2 := by
      have e : (Zf (DihedralGroup 4) 1).card = 2 := by decide +kernel
      exact (Nat.card_congr (Equiv.subtypeEquivRight (mem_Zf 1))).trans
        ((Nat.card_eq_finsetCard _).trans e)
    have z8 : Nat.card (upperCentralSeries (DihedralGroup 8) 1) = 2 := by
      have e : (Zf (DihedralGroup 8) 1).card = 2 := by decide +kernel
      exact (Nat.card_congr (Equiv.subtypeEquivRight (mem_Zf 1))).trans
        ((Nat.card_eq_finsetCard _).trans e)
    rw [ucs_prod, prodcard, z4, z8]
  · have l4 : (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 2 = ⊥ :=
      lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr c4.le
    have l8 : Nat.card ((⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 2) = 2 := by
      have hc : ∀ m ≤ 2, ∀ a ∈ Lf (DihedralGroup 8) m, ∀ b ∈ Lf (DihedralGroup 8) m,
          a * b ∈ Lf (DihedralGroup 8) m := by decide +kernel
      have e : (Lf (DihedralGroup 8) 2).card = 2 := by decide +kernel
      exact (Nat.card_congr (Equiv.subtypeEquivRight (mem_Lf 2 hc 2 le_rfl))).trans
        ((Nat.card_eq_finsetCard _).trans e)
    rw [top_lowerCentralSeries_prod, prodcard, l4, card_bot, l8]

theorem D4D4_terms : upperCentralSeries (DihedralGroup 4 × DihedralGroup 4) 1
      = (⊤ : Subgroup (DihedralGroup 4 × DihedralGroup 4)).lowerCentralSeries 1 ∧
    Nat.card (upperCentralSeries (DihedralGroup 4 × DihedralGroup 4) 1) = 4 ∧
    upperCentralSeries (DihedralGroup 4 × DihedralGroup 4) 2 = ⊤ := by
  obtain ⟨t, -, e⟩ := D4_matched.1
  have z : Nat.card (upperCentralSeries (DihedralGroup 4) 1) = 2 := by
    have e : (Zf (DihedralGroup 4) 1).card = 2 := by decide +kernel
    exact (Nat.card_congr (Equiv.subtypeEquivRight (mem_Zf 1))).trans
      ((Nat.card_eq_finsetCard _).trans e)
  refine ⟨?_, ?_, ?_⟩
  · rw [ucs_prod, top_lowerCentralSeries_prod, e 1 (by omega)]
  · rw [ucs_prod, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, z]
  · rw [ucs_prod, t, top_prod_top]

end Ex17

/-- `x.grp.nilpotent.central-series.17.solution`. -/
theorem same_terms :
    (¬ Same (Equiv.Perm (Fin 3)) ∧ Same (DihedralGroup 4) ∧ Same (QuaternionGroup 2) ∧
      Same (DihedralGroup 8) ∧ ¬ Same (Multiplicative (ZMod 2) × DihedralGroup 4) ∧
      Same (DihedralGroup 4 × DihedralGroup 4)) ∧
    ((∀ n, upperCentralSeries (Equiv.Perm (Fin 3)) n = ⊥) ∧
      (∀ n, (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries (n + 1)
        = alternatingGroup (Fin 3))) ∧
    (∀ (G : Type*) [Group G], Same G ↔ ∃ c, Matched G c) ∧
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G],
      (Group.nilpotencyClass G ≤ 1 → Same G) ∧
      (Group.nilpotencyClass G = 2 → (Same G ↔ center G = commutator G))) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Nontrivial G] [Nontrivial H], Same G → Same H →
      ∃ (_ : Group.IsNilpotent G) (_ : Group.IsNilpotent H),
        (Same (G × H) ↔ Group.nilpotencyClass G = Group.nilpotencyClass H)) ∧
    (¬ Same (DihedralGroup 4 × DihedralGroup 8) ∧
      Nat.card (upperCentralSeries (DihedralGroup 4 × DihedralGroup 8) 1) = 4 ∧
      Nat.card ((⊤ : Subgroup (DihedralGroup 4 × DihedralGroup 8)).lowerCentralSeries 2) = 2) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) →
      Same G ∧ center G = commutator G ∧ ∃ _ : Group.IsNilpotent G, Group.nilpotencyClass G = 2) ∧
    (∀ a, 1 ≤ a → (∀ i < a, upperCentralSeries (DihedralGroup (2 ^ a)) i = Rt (2 ^ a) (a - i)) ∧
      (∀ j, 1 ≤ j → (⊤ : Subgroup (DihedralGroup (2 ^ a))).lowerCentralSeries j = Rt (2 ^ a) j) ∧
      Matched (DihedralGroup (2 ^ a)) a ∧ Same (DihedralGroup (2 ^ a))) ∧
    (upperCentralSeries (DihedralGroup 4 × DihedralGroup 4) 1
        = (⊤ : Subgroup (DihedralGroup 4 × DihedralGroup 4)).lowerCentralSeries 1 ∧
      Nat.card (upperCentralSeries (DihedralGroup 4 × DihedralGroup 4) 1) = 4 ∧
      upperCentralSeries (DihedralGroup 4 × DihedralGroup 4) 2 = ⊤) ∧
    Nat.card (Multiplicative (ZMod 2) × DihedralGroup 4) = Nat.card (DihedralGroup 8) := by
  refine ⟨⟨S3_series.2.2.2, D4_same, Q8_same, D8_same, C2D4_not_same, D4D4_same⟩,
    ⟨S3_series.2.1, S3_series.2.2.1⟩, fun G _ => same_iff,
    fun G _ _ => ⟨same_of_class_le_one, same_class_two⟩,
    fun G H _ _ _ _ sG sH => prod_same_iff sG sH, D4D8_test,
    fun p _ G _ h n => p_cubed_same p h n,
    fun a ha => dihedral_two_pow_same a ha, D4D4_terms, ?_⟩
  simp [Nat.card_eq_fintype_card, DihedralGroup.card]

/-! ### class-two.01 -/

/-- `x.grp.nilpotent.class-two.01.solution`. -/
theorem q8_computations :
    let i : QuaternionGroup 2 := .a 1
    let j : QuaternionGroup 2 := .xa 0
    let m1 : QuaternionGroup 2 := .a 2
    ⁅i⁻¹, j⁻¹⁆ = m1 ∧ m1 ≠ 1 ∧ m1 * m1 = 1 ∧ i * i = m1 ∧ ⁅(i ^ 3)⁻¹, j⁻¹⁆ = m1 ∧
      (i * j) ^ 2 = m1 ∧ i ^ 2 * j ^ 2 = 1 ∧
      (∀ n ∈ Finset.Icc 1 8, ((i * j) ^ n = i ^ n * j ^ n ↔ n ∈ ({1, 4, 5, 8} : Finset ℕ))) := by
  decide +kernel

/-! ### Heisenberg groups -/

@[ext]
structure Heis (R : Type*) where
  a : R
  b : R
  c : R
  deriving DecidableEq

section Heis

variable {R : Type*} [CommRing R]

instance : Mul (Heis R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One (Heis R) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis R) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] theorem mul_a (x y : Heis R) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : Heis R) : (x * y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : Heis R) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] theorem one_a : (1 : Heis R).a = 0 := rfl
@[simp] theorem one_b : (1 : Heis R).b = 0 := rfl
@[simp] theorem one_c : (1 : Heis R).c = 0 := rfl
@[simp] theorem inv_a (x : Heis R) : x⁻¹.a = -x.a := rfl
@[simp] theorem inv_b (x : Heis R) : x⁻¹.b = -x.b := rfl
@[simp] theorem inv_c (x : Heis R) : x⁻¹.c = -x.c + x.a * x.b := rfl

instance : Group (Heis R) :=
  Group.ofLeftAxioms
    (fun x y z => by ext <;> simp <;> ring)
    (fun x => by ext <;> simp)
    (fun x => by ext <;> simp)

theorem pow_formula (x : Heis R) (n : ℕ) :
    x ^ n = ⟨n * x.a, n * x.b, n * x.c + (n.choose 2 : ℕ) * (x.a * x.b)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    have e : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [pow_succ, ih, e]
    ext <;> simp <;> ring

end Heis

/-- `x.grp.nilpotent.class-two.02.solution`. -/
theorem heisenberg_integers :
    let x : Heis ℤ := ⟨1, 0, 0⟩
    let y : Heis ℤ := ⟨0, 1, 0⟩
    ⁅x⁻¹, y⁻¹⁆ = ⟨0, 0, 1⟩ ∧ ⁅y⁻¹, x⁻¹⁆ = ⟨0, 0, -1⟩ ∧
      (∀ n : ℤ, x ^ n * y ^ n = ⟨n, n, n ^ 2⟩) ∧
      (∀ n : ℤ, (x * y) ^ n = ⟨n, n, n * (n + 1) / 2⟩) := by
  intro x y
  have hx : ∀ n : ℤ, x ^ n = ⟨n, 0, 0⟩ := by
    intro n
    induction n with
    | zero => rw [zpow_zero]; rfl
    | succ n ih => rw [zpow_add_one, ih]; ext <;> simp [x]
    | pred n ih => rw [zpow_sub_one, ih]; ext <;> simp [x] <;> ring
  have hy : ∀ n : ℤ, y ^ n = ⟨0, n, 0⟩ := by
    intro n
    induction n with
    | zero => rw [zpow_zero]; rfl
    | succ n ih => rw [zpow_add_one, ih]; ext <;> simp [y]
    | pred n ih => rw [zpow_sub_one, ih]; ext <;> simp [y] <;> ring
  have hxy : ∀ n : ℤ, ∃ t : ℤ, (x * y) ^ n = ⟨n, n, t⟩ ∧ 2 * t = n * (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨0, by rw [zpow_zero]; rfl, by ring⟩
    | succ n ih =>
      obtain ⟨t, e, h⟩ := ih
      refine ⟨t + 1 + n, ?_, by linear_combination h⟩
      rw [zpow_add_one, e]; ext <;> simp [x, y] <;> ring
    | pred n ih =>
      obtain ⟨t, e, h⟩ := ih
      refine ⟨t + n, ?_, by linear_combination h⟩
      rw [zpow_sub_one, e]; ext <;> simp [x, y] <;> ring
  refine ⟨by decide, by decide, fun n => ?_, fun n => ?_⟩
  · rw [hx, hy]; ext <;> simp [sq]
  · obtain ⟨t, e, h⟩ := hxy n
    rw [e]; congr 1; omega

/-! ### class-two.03 -/

section Mp3

variable (p : ℕ)

theorem pp (p : ℕ) : (p : ZMod (p ^ 2)) * p = 0 := by
  have := ZMod.natCast_self (p ^ 2)
  push_cast at this
  rw [← sq]; exact this

/-- The maps `z ↦ (1 + kp) z + b` of `ℤ/p²`. -/
def M : Subgroup (Equiv.Perm (ZMod (p ^ 2))) where
  carrier := {f | ∃ k b : ZMod (p ^ 2), ∀ z, f z = (1 + k * (p : ZMod (p ^ 2))) * z + b}
  one_mem' := ⟨0, 0, fun z => by simp⟩
  mul_mem' := by
    rintro f g ⟨k, b, hf⟩ ⟨l, c, hg⟩
    refine ⟨k + l, (1 + k * (p : ZMod (p ^ 2))) * c + b, fun z => ?_⟩
    rw [Equiv.Perm.mul_apply, hg, hf]
    linear_combination (k * l * z) * pp p
  inv_mem' := by
    rintro f ⟨k, b, hf⟩
    refine ⟨-k, -((1 - k * (p : ZMod (p ^ 2))) * b), fun z => ?_⟩
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hf]
    linear_combination (k * k * (z - b)) * pp p

def aff (k b : ZMod (p ^ 2)) : Equiv.Perm (ZMod (p ^ 2)) where
  toFun z := (1 + k * (p : ZMod (p ^ 2))) * z + b
  invFun z := (1 - k * (p : ZMod (p ^ 2))) * (z - b)
  left_inv z := by
    show (1 - k * (p : ZMod (p ^ 2))) * ((1 + k * (p : ZMod (p ^ 2))) * z + b - b) = z
    linear_combination (-(k * k * z)) * pp p
  right_inv z := by
    show (1 + k * (p : ZMod (p ^ 2))) * ((1 - k * (p : ZMod (p ^ 2))) * (z - b)) + b = z
    linear_combination (-(k * k * (z - b))) * pp p

@[simp] theorem aff_apply (k b z : ZMod (p ^ 2)) : aff p k b z = (1 + k * (p : ZMod (p ^ 2))) * z + b := rfl

def el (k b : ZMod (p ^ 2)) : M p := ⟨aff p k b, k, b, fun _ => rfl⟩

theorem el_surj (f : M p) : ∃ k b, f = el p k b := by
  obtain ⟨k, b, h⟩ := f.2
  exact ⟨k, b, Subtype.ext (Equiv.ext h)⟩

theorem el_eq_iff (k b l c : ZMod (p ^ 2)) :
    el p k b = el p l c ↔ k * (p : ZMod (p ^ 2)) = l * (p : ZMod (p ^ 2)) ∧ b = c := by
  constructor
  · intro h
    have h' : ∀ z, (1 + k * (p : ZMod (p ^ 2))) * z + b = (1 + l * (p : ZMod (p ^ 2))) * z + c := fun z =>
      congrArg (fun f : M p => f.1 z) h
    have h0 : b = c := by simpa using h' 0
    have h1 := h' 1
    rw [h0] at h1
    exact ⟨by linear_combination h1, h0⟩
  · rintro ⟨h, rfl⟩
    exact Subtype.ext (Equiv.ext fun z => by simp [el, h])

theorem el_pow (hp : p.Prime) (odd : p ≠ 2) (k b : ZMod (p ^ 2)) :
    el p k b ^ p = el p 0 ((p : ZMod (p ^ 2)) * b) := by
  have upow : ∀ n : ℕ, (1 + k * (p : ZMod (p ^ 2))) ^ n = 1 + n * k * p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (1 + k * (p : ZMod (p ^ 2))) n, ih]; push_cast
      linear_combination ((n : ZMod (p ^ 2)) * k * k) * pp p
  have it : ∀ (n : ℕ) (z), (el p k b ^ n).1 z
      = (1 + k * (p : ZMod (p ^ 2))) ^ n * z + b * ∑ i ∈ Finset.range n, (1 + k * (p : ZMod (p ^ 2))) ^ i := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ (el p k b) n, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih]
      show (1 + k * (p : ZMod (p ^ 2))) ^ n * ((1 + k * (p : ZMod (p ^ 2))) * z + b) + _ = _
      rw [Finset.sum_range_succ, pow_succ (1 + k * (p : ZMod (p ^ 2))) n]; ring
  have dvd : p ∣ ∑ i ∈ Finset.range p, i := by
    have h := Finset.sum_range_id_mul_two p
    have : p ∣ (∑ i ∈ Finset.range p, i) * 2 := h ▸ dvd_mul_right _ _
    exact (Nat.Coprime.dvd_of_dvd_mul_right
      ((Nat.coprime_primes hp Nat.prime_two).mpr odd) this)
  have s0 : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2))) * p = 0 := by
    obtain ⟨m, hm⟩ := dvd
    rw [← Nat.cast_sum, hm, Nat.cast_mul]
    linear_combination (m : ZMod (p ^ 2)) * pp p
  have sum : ∑ i ∈ Finset.range p, (1 + k * (p : ZMod (p ^ 2))) ^ i = (p : ZMod (p ^ 2)) := by
    simp only [upow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    linear_combination k * s0
  apply Subtype.ext
  apply Equiv.ext
  intro z
  rw [it, sum, upow]
  show _ = (1 + 0 * (p : ZMod (p ^ 2))) * z + p * b
  linear_combination (k * z) * pp p

theorem M_facts (hp : p.Prime) (odd : p ≠ 2) :
    (∀ f : M p, f ∈ Set.range (fun g : M p => g ^ p) ↔
      ∃ t : ZMod (p ^ 2), ∀ z, f.1 z = z + (p : ZMod (p ^ 2)) * t) ∧
    Set.range (fun g : M p => g ^ p) = (center (M p) : Set (M p)) ∧
    Nat.card (Set.range (fun g : M p => g ^ p)) = p ∧
    Nat.card {g : M p | g ^ p = 1} = p ^ 2 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have tr : ∀ f : M p, f ∈ Set.range (fun g : M p => g ^ p) ↔ ∃ t, f = el p 0 (p * t) := by
    intro f
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨k, b, rfl⟩ := el_surj p g
      exact ⟨b, el_pow p hp odd k b⟩
    · rintro ⟨t, rfl⟩
      exact ⟨el p 0 t, el_pow p hp odd 0 t⟩
  have mulz : ∀ x : ZMod (p ^ 2), (p : ZMod (p ^ 2)) * x = 0 → ∃ t : ZMod (p ^ 2), x = (p : ZMod (p ^ 2)) * t := by
    intro x hx
    have : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hx
    rw [ZMod.natCast_eq_zero_iff] at this
    have h2 : p * p ∣ p * x.val := (dvd_of_eq (sq p).symm).trans this
    obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left hp.pos h2
    exact ⟨m, by rw [← Nat.cast_mul, ← hm, ZMod.natCast_zmod_val]⟩
  have cen : ∀ f : M p, f ∈ center (M p) ↔ ∃ t, f = el p 0 (p * t) := by
    intro f
    constructor
    · intro hf
      obtain ⟨u, b, rfl⟩ := el_surj p f
      rw [mem_center_iff] at hf
      have h1 := congrArg (fun f : M p => f.1 0) (hf (el p 0 1))
      have h2 := congrArg (fun f : M p => f.1 0) (hf (el p 1 0))
      change (1 + 0 * (p : ZMod (p ^ 2))) * ((1 + u * p) * 0 + b) + 1
        = (1 + u * p) * ((1 + 0 * p) * 0 + 1) + b at h1
      change (1 + 1 * (p : ZMod (p ^ 2))) * ((1 + u * p) * 0 + b) + 0
        = (1 + u * p) * ((1 + 1 * p) * 0 + 0) + b at h2
      have u0 : u * p = 0 := by linear_combination -h1
      have b0 : (p : ZMod (p ^ 2)) * b = 0 := by linear_combination h2
      obtain ⟨t, ht⟩ := mulz b b0
      exact ⟨t, (el_eq_iff p _ _ _ _).mpr ⟨by rw [u0, zero_mul], ht⟩⟩
    · rintro ⟨t, rfl⟩
      rw [mem_center_iff]
      intro g
      obtain ⟨k, b, rfl⟩ := el_surj p g
      apply Subtype.ext
      apply Equiv.ext
      intro z
      show (1 + k * (p : ZMod (p ^ 2))) * ((1 + 0 * p) * z + (p : ZMod (p ^ 2)) * t) + b
        = (1 + 0 * p) * ((1 + k * (p : ZMod (p ^ 2))) * z + b) + p * t
      linear_combination (k * t) * pp p
  have red : ∀ i j : ℕ, (p : ZMod (p ^ 2)) * i = p * j → i < p → j < p → i = j := by
    intro i j h hi hj
    have : ((p * i : ℕ) : ZMod (p ^ 2)) = ((p * j : ℕ) : ZMod (p ^ 2)) := by push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff] at this
    have h2 : p * i ≡ p * j [MOD p * p] := (sq p) ▸ this
    have := Nat.ModEq.mul_left_cancel' hp.ne_zero h2
    exact this.eq_of_lt_of_lt hi hj
  have small : ∀ x : ZMod (p ^ 2), ∃ i : Fin p, (p : ZMod (p ^ 2)) * x = (p : ZMod (p ^ 2)) * ((i : ℕ) : ZMod (p ^ 2)) := by
    intro x
    refine ⟨⟨x.val % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.mod_add_div x.val p]
    push_cast
    linear_combination (((x.val / p : ℕ)) : ZMod (p ^ 2)) * pp p
  refine ⟨fun f => ?_, ?_, ?_, ?_⟩
  · rw [tr]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, fun z => by simp [el]⟩
    · rintro ⟨t, h⟩
      exact ⟨t, Subtype.ext (Equiv.ext fun z => by rw [h]; simp [el])⟩
  · ext f
    rw [tr, SetLike.mem_coe, cen]
  · let φ : Fin p → Set.range (fun g : M p => g ^ p) :=
      fun i => ⟨el p 0 (p * (i : ℕ)), (tr _).mpr ⟨_, rfl⟩⟩
    have bij : Function.Bijective φ := by
      constructor
      · intro i j h
        have := ((el_eq_iff p _ _ _ _).mp (congrArg Subtype.val h)).2
        exact Fin.ext (red _ _ this i.2 j.2)
      · rintro ⟨f, hf⟩
        obtain ⟨t, rfl⟩ := (tr f).mp hf
        obtain ⟨i, hi⟩ := small t
        exact ⟨i, Subtype.ext (by simp only [φ, hi])⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ bij), Nat.card_fin]
  · have ker : ∀ k b, el p k b ^ p = 1 ↔ (p : ZMod (p ^ 2)) * b = 0 := by
      intro k b
      have one : (1 : M p) = el p 0 0 := Subtype.ext (Equiv.ext fun z => by simp [el])
      rw [el_pow p hp odd, one, el_eq_iff]
      simp
    let φ : Fin p × Fin p → {g : M p | g ^ p = 1} := fun i =>
      ⟨el p (i.1 : ℕ) (p * (i.2 : ℕ)), (ker _ _).mpr (by
        linear_combination ((i.2 : ℕ) : ZMod (p ^ 2)) * pp p)⟩
    have bij : Function.Bijective φ := by
      constructor
      · intro i j h
        obtain ⟨h1, h2⟩ := (el_eq_iff p _ _ _ _).mp (congrArg Subtype.val h)
        rw [mul_comm, mul_comm (((j.1 : ℕ)) : ZMod (p ^ 2))] at h1
        exact Prod.ext (Fin.ext (red _ _ h1 i.1.2 j.1.2)) (Fin.ext (red _ _ h2 i.2.2 j.2.2))
      · rintro ⟨f, hf⟩
        obtain ⟨k, b, rfl⟩ := el_surj p f
        obtain ⟨t, ht⟩ := mulz b ((ker k b).mp hf)
        obtain ⟨i, hi⟩ := small k
        obtain ⟨j, hj⟩ := small t
        refine ⟨(i, j), Subtype.ext ((el_eq_iff p _ _ _ _).mpr ⟨?_, ?_⟩)⟩
        · rw [mul_comm, ← hi, mul_comm]
        · rw [ht, hj]
    rw [← Nat.card_congr (Equiv.ofBijective φ bij), Nat.card_prod, Nat.card_fin, sq]

end Mp3

/-- `x.grp.nilpotent.class-two.03.solution`. -/
theorem pth_power_maps :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Set.range (fun g : Heis (ZMod p) => g ^ p) = {1} ∧
      Nat.card {g : Heis (ZMod p) | g ^ p = 1} = p ^ 3 ∧
      ((∀ f : M p, f ∈ Set.range (fun g : M p => g ^ p) ↔
          ∃ t : ZMod (p ^ 2), ∀ z, f.1 z = z + (p : ZMod (p ^ 2)) * t) ∧
        Set.range (fun g : M p => g ^ p) = (center (M p) : Set (M p)) ∧
        Nat.card (Set.range (fun g : M p => g ^ p)) = p ∧
        Nat.card {g : M p | g ^ p = 1} = p ^ 2) ∧
      IsEmpty (Heis (ZMod p) ≃* M p)) ∧
    (¬ ∀ a b : DihedralGroup 4, (a * b) ^ 2 = a ^ 2 * b ^ 2) ∧
    (¬ ∀ a b : QuaternionGroup 2, (a * b) ^ 2 = a ^ 2 * b ^ 2) := by
  refine ⟨fun p _ odd => ?_, by decide +kernel, by decide +kernel⟩
  have hp : p.Prime := Fact.out
  have triv : ∀ g : Heis (ZMod p), g ^ p = 1 := by
    intro g
    have c : (p.choose 2 : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact hp.dvd_choose_self (by omega) (lt_of_le_of_ne hp.two_le (Ne.symm odd))
    rw [pow_formula]
    ext <;> simp [c]
  have card : Nat.card (Heis (ZMod p)) = p ^ 3 := by
    let e : Heis (ZMod p) ≃ ZMod p × ZMod p × ZMod p :=
      ⟨fun x => (x.a, x.b, x.c), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring
  have r1 : Set.range (fun g : Heis (ZMod p) => g ^ p) = {1} := by
    simp only [triv, Set.range_const]
  have m := M_facts p hp odd
  refine ⟨r1, ?_, m, ⟨fun e => ?_⟩⟩
  · rw [← card]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv triv)
  · have : Set.range (fun g : M p => g ^ p) = {1} := by
      ext f
      constructor
      · rintro ⟨g, rfl⟩
        obtain ⟨x, rfl⟩ := e.surjective g
        show (e x) ^ p = 1
        rw [← map_pow, triv, map_one]
      · rintro rfl
        exact ⟨1, one_pow _⟩
    have c := m.2.2.1
    rw [this] at c
    simp at c
    exact hp.ne_one c.symm

/-! ### class-two.04 -/

/-- `x.grp.nilpotent.class-two.04.solution`. -/
theorem generators_of_order_p :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (G : Type*) [Group G], commutator G ≤ center G →
      ∀ S : Set G, Subgroup.closure S = ⊤ → (∀ x ∈ S, x ^ p = 1) → ∀ x : G, x ^ p = 1) ∧
    (commutator (DihedralGroup 4) ≤ center (DihedralGroup 4) ∧
      Subgroup.closure ({DihedralGroup.sr 0, DihedralGroup.sr 3} : Set (DihedralGroup 4)) = ⊤ ∧
      orderOf (DihedralGroup.sr 0 : DihedralGroup 4) = 2 ∧ orderOf (DihedralGroup.sr 3 : DihedralGroup 4) = 2 ∧
      orderOf (DihedralGroup.r 1 : DihedralGroup 4) = 4 ∧ (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 ≠ 1 ∧
      ¬ ∀ a b : DihedralGroup 4, (a * b) ^ 2 = a ^ 2 * b ^ 2) := by
  constructor
  · intro p _ odd G _ hc S hS hx x
    have hp : p.Prime := Fact.out
    have central : ∀ a b : G, ⁅a, b⁆ ∈ center G := fun a b =>
      hc (by rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top a) (mem_top b))
    have key : ∀ a b : G, a ^ p = 1 → b ^ p = 1 → (a * b) ^ p = 1 := by
      intro a b ha hb
      set z := ⁅b, a⁆ with hz
      have zc : ∀ g : G, Commute z g := fun g => (mem_center_iff.mp (central b a) g).symm
      have ba : b * a = z * a * b := by rw [hz, commutatorElement_def]; group
      have bna : ∀ n : ℕ, b ^ n * a = z ^ n * a * b ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          calc b ^ (n + 1) * a = b * (b ^ n * a) := by rw [pow_succ', mul_assoc]
            _ = b * z ^ n * (a * b ^ n) := by rw [ih]; simp only [mul_assoc]
            _ = z ^ n * (b * a) * b ^ n := by
              rw [(((zc b).pow_left n).eq).symm]; simp only [mul_assoc]
            _ = z ^ (n + 1) * a * b ^ (n + 1) := by
              rw [ba, pow_succ z, pow_succ' b]; simp only [mul_assoc]
      have prod : ∀ n : ℕ, (a * b) ^ n = a ^ n * b ^ n * z ^ (n.choose 2) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have e : (n + 1).choose 2 = n.choose 2 + n := by
            rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
          have m : b ^ n * (a * b) = a * b ^ (n + 1) * z ^ n := by
            rw [← mul_assoc, bna, mul_assoc, ← pow_succ, mul_assoc,
              ((zc (a * b ^ (n + 1))).pow_left n).eq]
          calc (a * b) ^ (n + 1) = a ^ n * b ^ n * z ^ (n.choose 2) * (a * b) := by
                rw [pow_succ, ih]
            _ = a ^ n * b ^ n * (a * b) * z ^ (n.choose 2) := by
              rw [mul_assoc, ((zc (a * b)).pow_left _).eq, ← mul_assoc]
            _ = a ^ n * (b ^ n * (a * b)) * z ^ (n.choose 2) := by simp only [mul_assoc]
            _ = a ^ (n + 1) * b ^ (n + 1) * z ^ ((n + 1).choose 2) := by
              rw [m, e, pow_add z, ((Commute.refl z).pow_pow n (n.choose 2)).eq.symm,
                pow_succ a]
              simp only [mul_assoc]
      have zp : z ^ p = 1 := by
        have h := bna p
        rw [hb, one_mul, mul_one] at h
        exact mul_right_cancel (h.symm.trans (one_mul a).symm)
      obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega : 2 ≠ 0)
        (lt_of_le_of_ne hp.two_le (Ne.symm odd))
      rw [prod, ha, hb, hm, pow_mul, zp, one_pow, one_mul, one_mul]
    have : x ∈ Subgroup.closure S := hS ▸ mem_top x
    induction this using closure_induction with
    | mem y hy => exact hx y hy
    | one => exact one_pow _
    | mul a b _ _ ha hb => exact key a b ha hb
    | inv a _ ha => rw [inv_pow, ha, inv_one]
  · refine ⟨?_, ?_, ?_, ?_, DihedralGroup.orderOf_r_one, by decide, by decide +kernel⟩
    · have h : ∀ a b g : DihedralGroup 4,
          g * (a * b * a⁻¹ * b⁻¹) = (a * b * a⁻¹ * b⁻¹) * g := by decide +kernel
      rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      rw [mem_center_iff, commutatorElement_def]
      exact h a b
    · rw [eq_top_iff]
      intro x _
      have h0 : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ Subgroup.closure {DihedralGroup.sr 0, DihedralGroup.sr 3} := subset_closure (by simp)
      have h1 : (DihedralGroup.sr 3 : DihedralGroup 4) ∈ Subgroup.closure {DihedralGroup.sr 0, DihedralGroup.sr 3} := subset_closure (by simp)
      have all : ∀ y : DihedralGroup 4, ∃ i j : Fin 4,
          y = (DihedralGroup.sr 0 * DihedralGroup.sr 3) ^ (i : ℕ) ∨ y = DihedralGroup.sr 0 * (DihedralGroup.sr 0 * DihedralGroup.sr 3) ^ (j : ℕ) := by
        decide +kernel
      obtain ⟨i, j, h | h⟩ := all x
      · rw [h]; exact pow_mem (mul_mem h0 h1) _
      · rw [h]; exact mul_mem h0 (pow_mem (mul_mem h0 h1) _)
    · exact orderOf_eq_prime (by decide) (by decide)
    · exact orderOf_eq_prime (by decide) (by decide)

end Arche.Lessons.Sol.L6.B17
