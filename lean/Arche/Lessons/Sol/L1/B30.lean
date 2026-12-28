import Mathlib

/-! Certificates for witnesses of false claims about cosets, conjugation and quotients. -/

namespace Arche.Lessons.Sol.L1.B30

open scoped Pointwise

/-- Groups of order less than six are commutative. -/
theorem comm_of_card_lt_six (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hcyc : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hc
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic G := isCyclic_of_prime_card hc
    let := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have h15 : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 := by omega
  rcases h15 with h1 | h2 | h3 | h4 | h5
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · exact hcyc 2 Nat.prime_two h2
  · exact hcyc 3 Nat.prime_three h3
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h4]; norm_num)
    exact this.is_comm.comm a b
  · exact hcyc 5 (by norm_num) h5

/-- grp.cosets.false-centre-of-quotient.witness -/
theorem centre_of_quotient :
    ((alternatingGroup (Fin 3)).Normal ∧ (alternatingGroup (Fin 3)).index = 2 ∧
      (∀ x y : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3), x * y = y * x) ∧
      Nat.card (Subgroup.center (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3))) = 2 ∧
      Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ ∧
      Nat.card ((Subgroup.center (Equiv.Perm (Fin 3))).map
        (QuotientGroup.mk' (alternatingGroup (Fin 3)))) = 1) ∧
    ((∀ z : DihedralGroup 4, z ∈ Subgroup.center (DihedralGroup 4) ↔ z = 1 ∨ z = DihedralGroup.r 1 ^ 2) ∧
      Nat.card (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) = 4 ∧
      (∀ x y : DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4), x * y = y * x) ∧
      Nat.card (Subgroup.center (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4))) = 4 ∧
      (Subgroup.center (DihedralGroup 4)).map
        (QuotientGroup.mk' (Subgroup.center (DihedralGroup 4))) = ⊥) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
      Subgroup.center (G ⧸ N) = (Subgroup.center G).map (QuotientGroup.mk' N)) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (g : G),
      (QuotientGroup.mk g : G ⧸ N) ∈ Subgroup.center (G ⧸ N) ↔ ∀ h : G, g * h * g⁻¹ * h⁻¹ ∈ N) := by
  have hidx : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  have hq : Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := hidx
  have hcomm : ∀ x y : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3), x * y = y * x := by
    have : Finite (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := inferInstance
    intro x y
    exact comm_of_card_lt_six _ (by omega) x y
  have htop : Subgroup.center (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = ⊤ :=
    eq_top_iff.mpr fun x _ => Subgroup.mem_center_iff.mpr fun g => hcomm g x
  have hc2 : Nat.card (Subgroup.center (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3))) = 2 := by
    rw [htop, Subgroup.card_top, hq]
  have hz : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_center_iff] at hz
    rw [Subgroup.mem_bot]
    revert z
    decide
  have hmap : Nat.card ((Subgroup.center (Equiv.Perm (Fin 3))).map
        (QuotientGroup.mk' (alternatingGroup (Fin 3)))) = 1 := by
    rw [hz, Subgroup.map_bot, Subgroup.card_bot]
  have hZ : ∀ z : DihedralGroup 4, z ∈ Subgroup.center (DihedralGroup 4) ↔
      z = 1 ∨ z = DihedralGroup.r 1 ^ 2 := by
    intro z
    rw [Subgroup.mem_center_iff]
    revert z
    decide
  have hZc : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
    have : (Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) =
        ({1, DihedralGroup.r 1 ^ 2} : Set (DihedralGroup 4)) := by
      ext z; simpa using hZ z
    rw [← SetLike.coe_sort_coe, this, Nat.card_coe_set_eq]
    exact Set.ncard_pair (by decide)
  have hq4 : Nat.card (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) = 4 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (DihedralGroup 4))
    rw [DihedralGroup.nat_card, hZc] at h
    omega
  have hcomm4 : ∀ x y : DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4), x * y = y * x := by
    intro x y
    exact comm_of_card_lt_six _ (by omega) x y
  have htop4 : Subgroup.center (DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) = ⊤ :=
    eq_top_iff.mpr fun x _ => Subgroup.mem_center_iff.mpr fun g => hcomm4 g x
  refine ⟨⟨inferInstance, hidx, hcomm, hc2, hz, hmap⟩,
    ⟨hZ, hq4, hcomm4, by rw [htop4, Subgroup.card_top, hq4],
      QuotientGroup.map_mk'_self _⟩, ?_, ?_⟩
  · intro h
    have := h (Equiv.Perm (Fin 3)) (alternatingGroup (Fin 3))
    rw [this] at hc2
    omega
  · intro G _ N _ g
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h k
      rw [← QuotientGroup.eq_one_iff]
      have := h (QuotientGroup.mk k)
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [← this]; group
    · intro h x
      induction x using QuotientGroup.induction_on with
      | H k =>
        have := (QuotientGroup.eq_one_iff _).mpr (h k)
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
        exact this.symm

/-- grp.cosets.false-commuting-with-a-non-generating-set.witness -/
theorem commuting_with_non_generating_set :
    let s : DihedralGroup 4 := DihedralGroup.sr 0;
    let t : DihedralGroup 4 := DihedralGroup.r 1 ^ 2;
    let r : DihedralGroup 4 := DihedralGroup.r 1;
    (s * s = s * s ∧ s * t = t * s ∧ r * s ≠ s * r ∧ s ∉ Subgroup.center (DihedralGroup 4) ∧
      Nat.card (Subgroup.closure ({s, t} : Set (DihedralGroup 4))) = 4) ∧
    (¬ ∀ (G : Type) [Group G] (S : Set G) (x : G), (∀ y ∈ S, x * y = y * x) →
      x ∈ Subgroup.center G) ∧
    (∀ (G : Type*) [Group G] (S : Set G) (x : G), (∀ y ∈ S, x * y = y * x) →
      ∀ y ∈ Subgroup.closure S, x * y = y * x) ∧
    (∀ (G : Type*) [Group G] (S : Set G), (Subgroup.center G : Set G) ⊆ Subgroup.centralizer S) := by
  intro s t r
  have hst : s * t = t * s := by decide
  have hrs : r * s ≠ s * r := by decide
  have hns : s ∉ Subgroup.center (DihedralGroup 4) := by
    intro h
    exact hrs (Subgroup.mem_center_iff.mp h r)
  have hcard : Nat.card (Subgroup.closure ({s, t} : Set (DihedralGroup 4))) = 4 := by
    let V : Subgroup (DihedralGroup 4) :=
      { carrier := {x | x = 1 ∨ x = s ∨ x = t ∨ x = s * t}
        one_mem' := Or.inl rfl
        mul_mem' := by
          intro a b ha hb
          have key : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = s ∨ a = t ∨ a = s * t) →
              (b = 1 ∨ b = s ∨ b = t ∨ b = s * t) →
              (a * b = 1 ∨ a * b = s ∨ a * b = t ∨ a * b = s * t) := by
            simp only [s, t]; decide
          exact key a b ha hb
        inv_mem' := by
          intro a ha
          have key : ∀ a : DihedralGroup 4, (a = 1 ∨ a = s ∨ a = t ∨ a = s * t) →
              (a⁻¹ = 1 ∨ a⁻¹ = s ∨ a⁻¹ = t ∨ a⁻¹ = s * t) := by
            simp only [s, t]; decide
          exact key a ha }
    have hV : Subgroup.closure ({s, t} : Set (DihedralGroup 4)) = V := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · intro x hx
        have hs : s ∈ Subgroup.closure ({s, t} : Set (DihedralGroup 4)) :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        have ht : t ∈ Subgroup.closure ({s, t} : Set (DihedralGroup 4)) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        rcases hx with rfl | rfl | rfl | rfl
        · exact one_mem _
        · exact hs
        · exact ht
        · exact mul_mem hs ht
    have hset : (V : Set (DihedralGroup 4)) =
        (({1, s, t, s * t} : Finset (DihedralGroup 4)) : Set (DihedralGroup 4)) := by
      ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rfl
    rw [hV, ← SetLike.coe_sort_coe, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    simp only [s, t]; decide
  refine ⟨⟨rfl, hst, hrs, hns, hcard⟩, ?_, ?_, ?_⟩
  · intro h
    refine hns (h (DihedralGroup 4) {s, t} s ?_)
    rintro y (rfl | rfl)
    · rfl
    · exact hst
  · intro G _ S x hx y hy
    have hle : Subgroup.closure S ≤ Subgroup.centralizer {x} := by
      rw [Subgroup.closure_le]
      intro z hz
      exact Subgroup.mem_centralizer_iff.mpr fun w hw => by
        rw [Set.mem_singleton_iff.mp hw]; exact hx z hz
    exact Subgroup.mem_centralizer_iff.mp (hle hy) x rfl
  · intro G _ S z hz
    exact Subgroup.mem_centralizer_iff.mpr fun y _ => Subgroup.mem_center_iff.mp hz y

/-- Zero versus positive, the compatible partition of the naturals under addition. -/
def zeroPos : AddCon ℕ where
  r a b := a = 0 ↔ b = 0
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h k => h.trans k⟩
  add' h k := by rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff, h, k]

/-- grp.cosets.false-compatible-partition-in-a-monoid.witness -/
theorem compatible_partition_in_a_monoid :
    (∀ a a' b b' : ℕ, zeroPos a a' → zeroPos b b' → zeroPos (a + b) (a' + b')) ∧
    (∀ a b : ℕ, zeroPos a b ↔ (a = 0 ↔ b = 0)) ∧
    {b : ℕ | zeroPos 0 b} = {0} ∧
    {b : ℕ | zeroPos 1 b} = {b | 0 < b} ∧
    (∀ a : ℕ, (fun x => a + x) '' {b : ℕ | zeroPos 0 b} = {a}) ∧
    (zeroPos 1 2 ∧ (1 : ℕ) ≠ 2) ∧
    (¬ ∀ (M : Type) [AddMonoid M] (c : AddCon M) (b : M),
      ∃ a : M, {x | c b x} = (fun y => a + y) '' {y | c 0 y}) ∧
    (¬ ∃ x : ℕ, x + 1 = 0) := by
  have hr : ∀ a b : ℕ, zeroPos a b ↔ (a = 0 ↔ b = 0) := fun _ _ => Iff.rfl
  have h0 : {b : ℕ | zeroPos 0 b} = {0} := by
    ext b; simp [hr]
  have h1 : {b : ℕ | zeroPos 1 b} = {b | 0 < b} := by
    ext b; simp [hr, Nat.pos_iff_ne_zero]
  have htr : ∀ a : ℕ, (fun x => a + x) '' {b : ℕ | zeroPos 0 b} = {a} := by
    intro a; rw [h0, Set.image_singleton, Nat.add_zero]
  have h12 : zeroPos 1 2 := by rw [hr]; omega
  refine ⟨fun _ _ _ _ h k => zeroPos.add h k, hr, h0, h1, htr, ⟨h12, by omega⟩, ?_, by omega⟩
  intro h
  obtain ⟨a, ha⟩ := h ℕ zeroPos 1
  rw [htr a] at ha
  have e1 : (1 : ℕ) ∈ {x : ℕ | zeroPos 1 x} := zeroPos.refl 1
  have e2 : (2 : ℕ) ∈ {x : ℕ | zeroPos 1 x} := h12
  rw [ha, Set.mem_singleton_iff] at e1 e2
  omega

/-- grp.cosets.false-conjugate-in-subgroup.witness -/
theorem conjugate_in_subgroup :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2;
    let g : Equiv.Perm (Fin 3) := Equiv.swap 1 2;
    let H := alternatingGroup (Fin 3);
    (c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0) ∧
    (∀ x, x ∈ H ↔ x = 1 ∨ x = c ∨ x = c⁻¹) ∧
    g * c * g⁻¹ = c⁻¹ ∧ g ∉ H ∧ c⁻¹ ≠ c ∧
    (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
    (∀ h ∈ H, h * c * h⁻¹ = c) ∧
    (¬ ∀ (G : Type) [Group G] (K : Subgroup G) (x y : K), IsConj (x : G) (y : G) → IsConj x y) ∧
    (∀ (G : Type*) [Group G] (K : Subgroup G) (x : K),
      Subtype.val '' {y : K | IsConj x y} ⊆ {z : G | IsConj (x : G) z} ∩ K) := by
  intro c g H
  have hmem : ∀ x, x ∈ H ↔ x = 1 ∨ x = c ∨ x = c⁻¹ := by
    intro x
    simp only [H, c, Equiv.Perm.mem_alternatingGroup]
    revert x
    decide
  have hg : g * c * g⁻¹ = c⁻¹ := by simp only [g, c]; decide
  have hgH : g ∉ H := by
    simp only [H, g, Equiv.Perm.mem_alternatingGroup]; decide
  have hne : c⁻¹ ≠ c := by simp only [c]; decide
  have hconj : ∀ h ∈ H, h * c * h⁻¹ = c := by
    intro h hh
    rcases (hmem h).mp hh with rfl | rfl | rfl <;> group
  have hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
    intro x hx y hy
    rcases (hmem x).mp hx with rfl | rfl | rfl <;>
      rcases (hmem y).mp hy with rfl | rfl | rfl <;> group
  refine ⟨by simp only [c]; decide, hmem, hg, hgH, hne, hcomm, hconj, ?_, ?_⟩
  · intro hyp
    have hc : c ∈ H := (hmem c).mpr (Or.inr (Or.inl rfl))
    have h := hyp (Equiv.Perm (Fin 3)) H ⟨c, hc⟩ ⟨c⁻¹, inv_mem hc⟩
      (isConj_iff.mpr ⟨g, hg⟩)
    obtain ⟨k, hk⟩ := isConj_iff.mp h
    have hk' : (k : Equiv.Perm (Fin 3)) * c * (k : Equiv.Perm (Fin 3))⁻¹ = c⁻¹ :=
      congrArg Subtype.val hk
    rw [hconj k k.2] at hk'
    exact hne hk'.symm
  · rintro G _ K x _ ⟨y, hy, rfl⟩
    exact ⟨K.subtype.map_isConj hy, y.2⟩

/-- The affine maps of the rationals, as a group of permutations. -/
def Aff : Subgroup (Equiv.Perm ℚ) where
  carrier := {f | ∃ α β : ℚ, α ≠ 0 ∧ ∀ q, f q = α * q + β}
  one_mem' := ⟨1, 0, one_ne_zero, fun q => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
    refine ⟨a * c, a * d + b, mul_ne_zero ha hc, fun q => ?_⟩
    rw [Equiv.Perm.mul_apply, hf, hg]; ring
  inv_mem' := by
    rintro f ⟨a, b, ha, hf⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun q => ?_⟩
    apply f.injective
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hf]
    field_simp
    ring

/-- Doubling. -/
def dbl : Aff :=
  ⟨Equiv.mulLeft₀ (2 : ℚ) two_ne_zero, 2, 0, two_ne_zero, fun q => by simp⟩

/-- Translation by one. -/
def tr : Aff :=
  ⟨Equiv.addRight (1 : ℚ), 1, 1, one_ne_zero, fun q => by simp⟩

/-- grp.cosets.false-conjugate-into-is-equal.witness -/
theorem conjugate_into_is_equal :
    let a : Aff := dbl;
    let t : Aff := tr;
    let H : Subgroup Aff := Subgroup.zpowers t;
    let aH : Subgroup Aff := H.map (MulAut.conj a).toMonoidHom;
    (∀ q : ℚ, (a : Equiv.Perm ℚ) q = 2 * q) ∧ (∀ q : ℚ, (t : Equiv.Perm ℚ) q = q + 1) ∧
    (∀ x : Aff, x ∈ aH ↔ ∃ m : ℤ, x = t ^ (2 * m)) ∧
    aH < H ∧
    (∀ q : ℚ, ((a⁻¹ * t * a : Aff) : Equiv.Perm ℚ) q = q + 1 / 2) ∧
    a⁻¹ * t * a ∉ H ∧
    ¬ (H.map (MulAut.conj a⁻¹).toMonoidHom ≤ H) ∧
    Nonempty (H ≃* aH) ∧
    (¬ ∀ (G : Type) [Group G] (g : G) (K : Subgroup G),
      K.map (MulAut.conj g).toMonoidHom ≤ K → K.map (MulAut.conj g).toMonoidHom = K) := by
  intro a t H aH
  have ha : ∀ q : ℚ, (a : Equiv.Perm ℚ) q = 2 * q := fun q => rfl
  have ht : ∀ q : ℚ, (t : Equiv.Perm ℚ) q = q + 1 := fun q => rfl
  have htpow : ∀ (m : ℤ) (q : ℚ), ((t ^ m : Aff) : Equiv.Perm ℚ) q = q + m := by
    intro m q
    have : ((t ^ m : Aff) : Equiv.Perm ℚ) = Equiv.addRight (m : ℚ) := by
      rw [SubgroupClass.coe_zpow]
      show (Equiv.addRight (1 : ℚ)) ^ m = _
      rw [Equiv.zsmul_addRight]
      simp
    rw [this]; rfl
  have hainv : ∀ q : ℚ, ((a⁻¹ : Aff) : Equiv.Perm ℚ) q = q / 2 := by
    intro q
    apply (a : Equiv.Perm ℚ).injective
    rw [InvMemClass.coe_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, ha]
    ring
  have hmul : ∀ (x y : Aff) (q : ℚ), ((x * y : Aff) : Equiv.Perm ℚ) q =
      (x : Equiv.Perm ℚ) ((y : Equiv.Perm ℚ) q) := fun _ _ _ => rfl
  have hext : ∀ x y : Aff, (∀ q : ℚ, (x : Equiv.Perm ℚ) q = (y : Equiv.Perm ℚ) q) → x = y :=
    fun x y h => Subtype.ext (Equiv.ext h)
  have hconj : a * t * a⁻¹ = t ^ (2 : ℤ) := by
    apply hext
    intro q
    rw [hmul, hmul, htpow, ha, ht, hainv]
    push_cast; ring
  have hcm : ∀ m : ℤ, MulAut.conj a (t ^ m) = t ^ (2 * m) := by
    intro m
    rw [map_zpow, MulAut.conj_apply, hconj, ← zpow_mul]
  have hmemA : ∀ x : Aff, x ∈ aH ↔ ∃ m : ℤ, x = t ^ (2 * m) := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ⟨m, hcm m⟩
    · rintro ⟨m, rfl⟩
      exact ⟨t ^ m, Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) m, hcm m⟩
  have htn : t ∉ aH := by
    intro h
    obtain ⟨m, hm⟩ := (hmemA t).mp h
    have := congrArg (fun x : Aff => (x : Equiv.Perm ℚ) 0) hm
    simp only [htpow, ht] at this
    have h2 : (1 : ℤ) = 2 * m := by
      have h3 : ((1 : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
        rw [zero_add, zero_add] at this
        rw [Int.cast_one]; exact this
      exact_mod_cast h3
    omega
  have hlt : aH < H := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      obtain ⟨m, rfl⟩ := (hmemA x).mp hx
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) _
    · intro h
      exact htn (h ▸ Subgroup.mem_zpowers t)
  have hhalf : ∀ q : ℚ, ((a⁻¹ * t * a : Aff) : Equiv.Perm ℚ) q = q + 1 / 2 := by
    intro q
    rw [hmul, hmul, hainv, ht, ha]; ring
  have hnot : a⁻¹ * t * a ∉ H := by
    intro h
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h
    have := congrArg (fun x : Aff => (x : Equiv.Perm ℚ) 0) hm
    simp only [htpow, hhalf] at this
    have h2 : (2 : ℤ) * m = 1 := by
      have h3 : ((2 * m : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
        push_cast; rw [zero_add, zero_add] at this; rw [this]; norm_num
      exact_mod_cast h3
    omega
  refine ⟨ha, ht, hmemA, hlt, hhalf, hnot, ?_,
    ⟨H.equivMapOfInjective _ (MulAut.conj a).injective⟩, ?_⟩
  · intro h
    apply hnot
    apply h
    refine ⟨t, Subgroup.mem_zpowers t, ?_⟩
    show MulAut.conj a⁻¹ t = _
    rw [MulAut.conj_apply, inv_inv]
  · intro h
    exact hlt.ne (h Aff a H hlt.le)

/-- grp.cosets.false-conjugate-twice-by-gh.witness -/
theorem conjugate_twice_by_gh :
    let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
    let h : Equiv.Perm (Fin 3) := Equiv.swap 0 2;
    let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
    g * x * g⁻¹ = x ∧ h * (g * x * g⁻¹) * h⁻¹ = Equiv.swap 2 1 ∧
    ((g * h) 0 = 2 ∧ (g * h) 2 = 1 ∧ (g * h) 1 = 0) ∧
    (g * h) * x * (g * h)⁻¹ = Equiv.swap 0 2 ∧
    (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 ∧
    ((h * g) 0 = 1 ∧ (h * g) 1 = 2 ∧ (h * g) 2 = 0) ∧
    (h * g) * x * (h * g)⁻¹ = Equiv.swap 1 2 ∧
    (¬ ∀ (G : Type) [Group G] (g h x : G), h * (g * x * g⁻¹) * h⁻¹ = (g * h) * x * (g * h)⁻¹) ∧
    (∀ (G : Type*) [Group G] (g h x : G), h * (g * x * g⁻¹) * h⁻¹ = (h * g) * x * (h * g)⁻¹) := by
  intro g h x
  have h1 : h * (g * x * g⁻¹) * h⁻¹ = Equiv.swap 2 1 := by simp only [g, h, x]; decide
  have h2 : (g * h) * x * (g * h)⁻¹ = Equiv.swap 0 2 := by simp only [g, h, x]; decide
  have h3 : (Equiv.swap 2 1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2 := by decide
  refine ⟨by simp only [g, x]; decide, h1, by simp only [g, h]; decide, h2, by decide,
    by simp only [g, h]; decide, by simp only [g, h, x]; decide, ?_, ?_⟩
  · intro hyp
    have := hyp (Equiv.Perm (Fin 3)) g h x
    rw [h1, h2] at this
    exact h3 this
  · intro G _ a b c
    group

/-- A subgroup containing every square is normal. -/
theorem normal_of_squares {G : Type*} [Group G] (Q : Subgroup G) (h : ∀ g : G, g * g ∈ Q) :
    Q.Normal := by
  refine ⟨fun x hx g => ?_⟩
  have e : g * x * g⁻¹ = (g * x) * (g * x) * x⁻¹ * (g⁻¹ * g⁻¹) := by group
  rw [e]
  exact mul_mem (mul_mem (h _) (inv_mem hx)) (h _)

/-- grp.cosets.false-contains-squares-means-index-two.witness -/
theorem contains_squares :
    let V := Multiplicative (ZMod 2 × ZMod 2);
    ((∀ x : V, x * x = 1) ∧ (∀ x : V, x * x ∈ (⊥ : Subgroup V)) ∧ (⊥ : Subgroup V) ≠ ⊤ ∧
      (⊥ : Subgroup V).index = 4) ∧
    (¬ ∀ (G : Type) [Group G] (Q : Subgroup G), Q ≠ ⊤ → (∀ g : G, g * g ∈ Q) → Q.index = 2) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 4 → ∀ Q : Subgroup G, Q ≠ ⊤ →
      (∀ g : G, g * g ∈ Q) → Q.index = 2) ∧
    (∀ (G : Type*) [Group G] (Q : Subgroup G), (∀ g : G, g * g ∈ Q) →
      ∃ _ : Q.Normal, ∀ x : G ⧸ Q, x * x = 1) ∧
    (∀ (G : Type*) [Group G] [Finite G] (Q : Subgroup G), (∀ g : G, g * g ∈ Q) →
      Subgroup.closure (Set.range fun g : G => g * g) ≤ Q ∧
      (∃ k : ℕ, (Subgroup.closure (Set.range fun g : G => g * g)).index = 2 ^ k) ∧
      ∃ k : ℕ, Q.index = 2 ^ k) ∧
    (∀ k : ℕ, 1 ≤ k → (∀ x : Fin k → Multiplicative (ZMod 2), x * x = 1) ∧
      (⊥ : Subgroup (Fin k → Multiplicative (ZMod 2))) ≠ ⊤ ∧
      (⊥ : Subgroup (Fin k → Multiplicative (ZMod 2))).index = 2 ^ k) := by
  intro V
  have hsq : ∀ x : V, x * x = 1 := by
    intro x; revert x; unfold V; decide
  have hidx : (⊥ : Subgroup V).index = 4 := by
    rw [Subgroup.index_bot]
    simp [V, Nat.card_eq_fintype_card]
  have hmem : ∀ x : V, x * x ∈ (⊥ : Subgroup V) := fun x => Subgroup.mem_bot.mpr (hsq x)
  have hne : (⊥ : Subgroup V) ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hidx
    omega
  refine ⟨⟨hsq, hmem, hne, hidx⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h V ⊥ hne hmem
    omega
  · intro G _ _ hc Q hQ hs
    have hm : Q.index * Nat.card Q = Nat.card G := Q.index_mul_card
    have h1 : Q.index ≠ 1 := fun h => hQ (Subgroup.index_eq_one.mp h)
    have h0 : Q.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hpos : 0 < Nat.card G := Nat.card_pos
    have h3 : Nat.card G ≠ 3 := by
      intro h3
      apply hQ
      rw [eq_top_iff]
      intro g _
      have hg : g ^ 3 = 1 := by rw [← h3]; exact pow_card_eq_one'
      have e : g = (g * g) * (g * g) := by
        have : g ^ 4 = g := by rw [pow_succ, hg, one_mul]
        calc g = g ^ 4 := this.symm
          _ = (g * g) * (g * g) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [e]
      exact hs _
    have hle : Q.index ≤ 3 := by
      have : Q.index ≤ Nat.card G := Nat.le_of_dvd hpos ⟨_, hm.symm⟩
      omega
    have : Q.index ≠ 3 := by
      intro hi
      have : 3 ∣ Nat.card G := ⟨Nat.card Q, by rw [← hm, hi]⟩
      omega
    omega
  · intro G _ Q hs
    have hn := normal_of_squares Q hs
    refine ⟨hn, fun x => ?_⟩
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
      exact hs g
  · intro G _ _ Q hs
    set Q0 := Subgroup.closure (Set.range fun g : G => g * g) with hQ0
    have hle : Q0 ≤ Q := by
      rw [hQ0, Subgroup.closure_le]
      rintro _ ⟨g, rfl⟩
      exact hs g
    have hs0 : ∀ g : G, g * g ∈ Q0 := fun g => Subgroup.subset_closure ⟨g, rfl⟩
    have hn := normal_of_squares Q0 hs0
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 (G ⧸ Q0) := by
      intro x
      refine ⟨1, ?_⟩
      induction x using QuotientGroup.induction_on with
      | H g =>
        rw [pow_one, sq, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
        exact hs0 g
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
    have hk' : Q0.index = 2 ^ k := hk
    refine ⟨hle, ⟨k, hk'⟩, ?_⟩
    have hd : Q.index ∣ 2 ^ k := hk' ▸ Subgroup.index_dvd_of_le hle
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨j, hj⟩
  · intro k hk
    have hsqk : ∀ x : Fin k → Multiplicative (ZMod 2), x * x = 1 := by
      intro x
      funext i
      have : ∀ y : Multiplicative (ZMod 2), y * y = 1 := by decide
      exact this (x i)
    have hik : (⊥ : Subgroup (Fin k → Multiplicative (ZMod 2))).index = 2 ^ k := by
      rw [Subgroup.index_bot, Nat.card_fun]
      simp [Nat.card_eq_fintype_card]
    refine ⟨hsqk, ?_, hik⟩
    intro h
    rw [h, Subgroup.index_top] at hik
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega

/-- The exponent used modulo 561. -/
theorem carmichael_aux (a : ℕ) (ha : a.Coprime 561) : a ^ 80 ≡ 1 [MOD 561] := by
  have key : ∀ p e : ℕ, p ∣ 561 → Nat.totient p = e → e ∣ 80 → a ^ 80 ≡ 1 [MOD p] := by
    intro p e hp he ⟨d, hd⟩
    have h := Nat.ModEq.pow_totient (Nat.Coprime.coprime_dvd_right hp ha)
    rw [he] at h
    rw [hd, pow_mul]
    simpa using h.pow d
  have h3 := key 3 2 (by norm_num) (by decide) (by norm_num)
  have h11 := key 11 10 (by norm_num) (by decide) (by norm_num)
  have h17 := key 17 16 (by norm_num) (by decide) (by norm_num)
  have h33 := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 3 11)).mp ⟨h3, h11⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime (3 * 11) 17)).mp ⟨h33, h17⟩

set_option exponentiation.threshold 1000 in
/-- grp.cosets.false-converse-of-fermat.witness -/
theorem converse_of_fermat :
    ((341 : ℕ) = 11 * 31 ∧ ¬ Nat.Prime 341 ∧ (2 : ℕ) ^ 10 = 3 * 341 + 1 ∧
      2 ^ 340 ≡ 1 [MOD 341]) ∧
    ((561 : ℕ) = 3 * 11 * 17 ∧ ¬ Nat.Prime 561 ∧
      ∀ a : ℕ, a.Coprime 561 → a ^ 560 ≡ 1 [MOD 561]) ∧
    (¬ ∀ n : ℕ, 1 < n → (∃ a, 1 < a ∧ a < n - 1 ∧ a ^ (n - 1) ≡ 1 [MOD n]) → n.Prime) ∧
    (¬ ∀ n : ℕ, 1 < n → (∀ a : ℕ, a.Coprime n → a ^ (n - 1) ≡ 1 [MOD n]) → n.Prime) ∧
    (∀ n a : ℕ, 1 < n → a ^ (n - 1) ≡ 1 [MOD n] → a.Coprime n) ∧
    (∀ (n : ℕ) (u : (ZMod n)ˣ), u ^ (n - 1) = 1 ↔ orderOf u ∣ n - 1) ∧
    (∀ p : ℕ, p.Prime → Nat.card (ZMod p)ˣ = p - 1) ∧
    (∀ n : ℕ, 1 < n → ¬ n.Prime → Nat.card (ZMod n)ˣ = n.totient ∧ n.totient < n - 1) ∧
    (Nat.totient 561 = 320 ∧ (320 : ℕ) = 2 * 10 * 16 ∧ Nat.lcm (Nat.lcm 2 10) 16 = 80 ∧
      (∀ a : ℕ, a.Coprime 561 → a ^ 80 ≡ 1 [MOD 561]) ∧
      (∀ u : (ZMod 561)ˣ, orderOf u ∣ 80) ∧ 80 ∣ 560) := by
  have h340 : 2 ^ 340 ≡ 1 [MOD 341] := by
    have h : 2 ^ 10 ≡ 1 [MOD 341] := by decide
    have := h.pow 34
    rwa [← pow_mul, one_pow] at this
  have h560 : ∀ a : ℕ, a.Coprime 561 → a ^ 560 ≡ 1 [MOD 561] := by
    intro a ha
    have := (carmichael_aux a ha).pow 7
    rwa [← pow_mul, one_pow] at this
  have np341 : ¬ Nat.Prime 341 := by norm_num
  have np561 : ¬ Nat.Prime 561 := by norm_num
  have hcard : ∀ n : ℕ, 0 < n → Nat.card (ZMod n)ˣ = n.totient := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  refine ⟨⟨by norm_num, np341, by norm_num, h340⟩, ⟨by norm_num, np561, h560⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro h
    exact np341 (h 341 (by norm_num) ⟨2, by norm_num, by norm_num, h340⟩)
  · intro h
    exact np561 (h 561 (by norm_num) h560)
  · intro n a hn h
    have h1 : Nat.Coprime (a ^ (n - 1)) n := by
      have := h.gcd_eq
      rwa [Nat.gcd_one_left] at this
    exact (Nat.coprime_pow_left_iff (by omega) a n).mp h1
  · intro n u
    exact orderOf_dvd_iff_pow_eq_one.symm
  · intro p hp
    rw [hcard p hp.pos, Nat.totient_prime hp]
  · intro n hn hnp
    refine ⟨hcard n (by omega), ?_⟩
    have h1 := Nat.totient_lt n hn
    have h2 : n.totient ≠ n - 1 := fun h => hnp ((Nat.totient_eq_iff_prime (by omega)).mp h)
    omega
  · have ht : Nat.totient 561 = 320 := by
      have e : (561 : ℕ) = 3 * 11 * 17 := by norm_num
      rw [e, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
        Nat.totient_prime (by norm_num)]
    refine ⟨ht, by norm_num, by decide, carmichael_aux, ?_, by norm_num⟩
    intro u
    apply orderOf_dvd_of_pow_eq_one
    have h := carmichael_aux (u : ZMod 561).val (ZMod.val_coe_unit_coprime u)
    rw [← ZMod.natCast_eq_natCast_iff] at h
    push_cast [ZMod.natCast_zmod_val] at h
    exact Units.ext (by push_cast; exact h)

/-- grp.cosets.false-converse-of-lagrange.witness -/
theorem converse_of_lagrange :
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧ 6 ∣ 12 ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6) ∧
    (Finset.univ.filter fun x : alternatingGroup (Fin 4) => orderOf x = 3).card = 8 ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (d : ℕ), d ∣ Nat.card G →
      ∃ H : Subgroup G, Nat.card H = d) := by
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have hno : ∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6 := by
    intro H h6
    have hidx : H.index = 2 := by
      have := H.index_mul_card
      rw [h6, h12] at this
      omega
    have hsub : (Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1 ) ⊆
        (Set.toFinite (H : Set (alternatingGroup (Fin 4)))).toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Set.Finite.mem_toFinset]
      have e : x = (x ^ 2) ^ 2 := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hx.2, one_mul]
      rw [SetLike.mem_coe, e]
      exact Subgroup.sq_mem_of_index_two hidx _
    have h9 : (Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1 ).card = 9 := by
      decide
    have := Finset.card_le_card hsub
    rw [h9, ← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq] at this
    have h6' : Nat.card (H : Set (alternatingGroup (Fin 4))) = 6 := h6
    omega
  have h8 : (Finset.univ.filter fun x : alternatingGroup (Fin 4) => orderOf x = 3).card = 8 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have e : (Finset.univ.filter fun x : alternatingGroup (Fin 4) => orderOf x = 3) =
        Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1 ∧ x ≠ 1 :=
      Finset.filter_congr fun x _ => orderOf_eq_prime_iff
    rw [e]
    decide
  refine ⟨h12, by norm_num, hno, h8, ?_⟩
  intro h
  obtain ⟨H, hH⟩ := h (alternatingGroup (Fin 4)) 6 (by rw [h12]; norm_num)
  exact hno H hH

/-- grp.cosets.false-cyclic-over-abelian-normal.witness -/
theorem cyclic_over_abelian_normal :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2;
    let N := alternatingGroup (Fin 3);
    (c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0) ∧ N = Subgroup.zpowers c ∧ IsCyclic N ∧ N.Normal ∧
    N.index = 2 ∧ IsCyclic (Equiv.Perm (Fin 3) ⧸ N) ∧
    a * c = Equiv.swap 1 2 ∧ c * a = Equiv.swap 0 2 ∧ a * c ≠ c * a ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ x y : G, x * y = y * x) ∧
    (¬ ∀ (G : Type) [Group G] (K : Subgroup G) [K.Normal], (∀ x ∈ K, ∀ y ∈ K, x * y = y * x) →
      IsCyclic (G ⧸ K) → ∀ x y : G, x * y = y * x) := by
  intro a c N
  have hN3 : Nat.card N = 3 := by
    have : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup]; simp [Nat.factorial]
    exact this
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hNc : IsCyclic N := isCyclic_of_prime_card hN3
  have hcN : c ∈ N := by
    simp only [c, N, Equiv.Perm.mem_alternatingGroup]; decide
  have hz : N = Subgroup.zpowers c := by
    have hmem : ∀ x, x ∈ N → x = 1 ∨ x = c ∨ x = c * c := by
      intro x
      simp only [N, c, Equiv.Perm.mem_alternatingGroup]
      revert x
      decide
    apply le_antisymm
    · intro x hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · exact mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
    · exact Subgroup.zpowers_le.mpr hcN
  have hidx : N.index = 2 := alternatingGroup.index_eq_two
  have hn : N.Normal := inferInstanceAs (alternatingGroup (Fin 3)).Normal
  have hq : Nat.card (Equiv.Perm (Fin 3) ⧸ N) = 2 := hidx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hqc : IsCyclic (Equiv.Perm (Fin 3) ⧸ N) := isCyclic_of_prime_card hq
  have h1 : a * c = Equiv.swap 1 2 := by simp only [a, c]; decide
  have h2 : c * a = Equiv.swap 0 2 := by simp only [a, c]; decide
  have h3 : a * c ≠ c * a := by simp only [a, c]; decide
  refine ⟨by simp only [c]; decide, hz, hNc, hn, hidx, hqc, h1, h2, h3,
    fun G _ _ h x y => comm_of_card_lt_six G h x y, ?_⟩
  intro h
  refine h3 (h (Equiv.Perm (Fin 3)) N ?_ hqc a c)
  intro x hx y hy
  rw [hz] at hx hy
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [← zpow_add, ← zpow_add, add_comm]

/-- grp.cosets.false-dedekind-without-containment.witness -/
theorem dedekind_without_containment :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), ¬ H ≤ L →
      (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) ≠ ((H : Set G) * (K : Set G)) ∩ (L : Set G)) ∧
    (let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1);
      let L : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 2);
      let K : Subgroup (Equiv.Perm (Fin 3)) := ⊥;
      (H : Set (Equiv.Perm (Fin 3))) * ((K ⊓ L : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) = H ∧
      ((H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3)))) ∩ (L : Set (Equiv.Perm (Fin 3))) = {1} ∧
      ¬ H ≤ L) ∧
    (let V := Multiplicative (ZMod 2 × ZMod 2);
      let H : Subgroup V := Subgroup.zpowers (Multiplicative.ofAdd (1, 0));
      let K : Subgroup V := Subgroup.zpowers (Multiplicative.ofAdd (0, 1));
      let L : Subgroup V := Subgroup.zpowers (Multiplicative.ofAdd (1, 1));
      (H : Set V) * (K : Set V) = Set.univ ∧ ((H : Set V) * (K : Set V)) ∩ (L : Set V) = L ∧
      K ⊓ L = ⊥ ∧ (H : Set V) * ((K ⊓ L : Subgroup V) : Set V) = H ∧
      ¬ ((H : Set V) * ((K ⊓ L : Subgroup V) : Set V) ⊆ ((H : Set V) * (K : Set V)) ∩ (L : Set V)) ∧
      ¬ (((H : Set V) * (K : Set V)) ∩ (L : Set V) ⊆ (H : Set V) * ((K ⊓ L : Subgroup V) : Set V))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H K L hHL h
    apply hHL
    intro x hx
    have : x ∈ (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) :=
      ⟨x, hx, 1, one_mem _, mul_one x⟩
    rw [h] at this
    exact this.2
  · intro H L K
    have hmemH : ∀ x, x ∈ H → x = 1 ∨ x = Equiv.swap 0 1 := by
      intro x hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have h2 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    have hmemL : ∀ x, x ∈ L → x = 1 ∨ x = Equiv.swap 0 2 := by
      intro x hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have h2 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    have hbot : ((K ⊓ L : Subgroup _) : Set (Equiv.Perm (Fin 3))) = {1} := by
      simp [K]
    have hK : (K : Set (Equiv.Perm (Fin 3))) = {1} := by simp [K]
    have hmul1 : (H : Set (Equiv.Perm (Fin 3))) * {1} = H := by
      rw [Set.mul_singleton]; simp
    have hHL : ¬ H ≤ L := by
      intro h
      rcases hmemL _ (h (Subgroup.mem_zpowers _)) with e | e
      · exact absurd e (by decide)
      · exact absurd e (by decide)
    refine ⟨by rw [hbot, hmul1], ?_, hHL⟩
    rw [hK, hmul1]
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      rcases hmemH x h1 with rfl | rfl
      · rfl
      · rcases hmemL _ h2 with e | e
        · exact absurd e (by decide)
        · exact absurd e (by decide)
    · rintro rfl
      exact ⟨one_mem _, one_mem _⟩
  · intro V H K L
    have hz : ∀ g : V, g * g = 1 → ∀ x, x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
      intro g hg x
      constructor
      · intro hx
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two, hg]
        rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
        · left; rw [zpow_mul, h2, one_zpow]
        · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    have hsq : ∀ x : V, x * x = 1 := by intro x; revert x; unfold V; decide
    have hH : ∀ x : V, x ∈ H ↔ x = 1 ∨ x = Multiplicative.ofAdd (1, 0) := hz _ (hsq _)
    have hK : ∀ x : V, x ∈ K ↔ x = 1 ∨ x = Multiplicative.ofAdd (0, 1) := hz _ (hsq _)
    have hL : ∀ x : V, x ∈ L ↔ x = 1 ∨ x = Multiplicative.ofAdd (1, 1) := hz _ (hsq _)
    have huniv : (H : Set V) * (K : Set V) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      have key : ∀ x : V, ∃ h k : V, (h = 1 ∨ h = Multiplicative.ofAdd (1, 0)) ∧
          (k = 1 ∨ k = Multiplicative.ofAdd (0, 1)) ∧ h * k = x := by
        unfold V; decide
      obtain ⟨h, k, hh, hk, e⟩ := key x
      exact ⟨h, (hH h).mpr hh, k, (hK k).mpr hk, e⟩
    have hKL : K ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Subgroup.mem_bot]
      rcases (hK x).mp hx.1 with e | e
      · exact e
      · rcases (hL x).mp hx.2 with e' | e'
        · exact e'
        · rw [e] at e'
          exact absurd e' (by unfold V; decide)
    have hHKL : (H : Set V) * ((K ⊓ L : Subgroup V) : Set V) = H := by
      rw [hKL, Subgroup.coe_bot, Set.mul_singleton]; simp
    have hint : ((H : Set V) * (K : Set V)) ∩ (L : Set V) = L := by
      rw [huniv, Set.univ_inter]
    refine ⟨huniv, hint, hKL, hHKL, ?_, ?_⟩
    · rw [hHKL, hint]
      intro h
      rcases (hL _).mp (h (show Multiplicative.ofAdd (1, 0) ∈ (H : Set V) from
        Subgroup.mem_zpowers _)) with e | e
      · exact absurd e (by unfold V; decide)
      · exact absurd e (by unfold V; decide)
    · rw [hHKL, hint]
      intro h
      rcases (hH _).mp (h (show Multiplicative.ofAdd (1, 1) ∈ (L : Set V) from
        Subgroup.mem_zpowers _)) with e | e
      · exact absurd e (by unfold V; decide)
      · exact absurd e (by unfold V; decide)

/-- grp.cosets.false-disjoint-subgroups-commute.witness -/
theorem disjoint_subgroups_commute :
    let n : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
    let m : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2;
    let H := Subgroup.zpowers n;
    let K := alternatingGroup (Fin 3);
    let c := n * m * n⁻¹ * m⁻¹;
    (m 0 = 1 ∧ m 1 = 2 ∧ m 2 = 0) ∧ K = Subgroup.zpowers m ∧ H ⊓ K = ⊥ ∧ K.Normal ∧
    n * m = Equiv.swap 1 2 ∧ m * n = Equiv.swap 0 2 ∧ n * m ≠ m * n ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ x y : G, x * y = y * x) ∧
    c = m⁻¹ * m⁻¹ ∧ c = m ∧ n * m * n⁻¹ = m⁻¹ ∧ c ∈ K ∧ m * n⁻¹ * m⁻¹ = Equiv.swap 1 2 ∧
    c = n * (m * n⁻¹ * m⁻¹) ∧ ¬ H.Normal ∧ c ∉ H ∧
    (¬ ∀ (G : Type) [Group G] (A B : Subgroup G), A ⊓ B = ⊥ → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) := by
  intro n m H K c
  have hmemH : ∀ x, x ∈ H → x = 1 ∨ x = n := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h2 : n ^ (2 : ℤ) = 1 := by simp only [n]; decide
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left; rw [zpow_mul, h2, one_zpow]
    · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  have hmemK : ∀ x, x ∈ K → x = 1 ∨ x = m ∨ x = m * m := by
    intro x
    simp only [K, m, Equiv.Perm.mem_alternatingGroup]
    revert x
    decide
  have hmK : m ∈ K := by simp only [m, K, Equiv.Perm.mem_alternatingGroup]; decide
  have hz : K = Subgroup.zpowers m := by
    apply le_antisymm
    · intro x hx
      rcases hmemK x hx with rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · exact mul_mem (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
    · exact Subgroup.zpowers_le.mpr hmK
  have hnK : n ∉ K := by simp only [n, K, Equiv.Perm.mem_alternatingGroup]; decide
  have hinf : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    rcases hmemH x hx.1 with e | e
    · exact e
    · exact absurd (e ▸ hx.2) hnK
  have h1 : n * m = Equiv.swap 1 2 := by simp only [n, m]; decide
  have h2 : m * n = Equiv.swap 0 2 := by simp only [n, m]; decide
  have h3 : n * m ≠ m * n := by simp only [n, m]; decide
  have hc1 : c = m⁻¹ * m⁻¹ := by simp only [c, n, m]; decide
  have hc2 : c = m := by simp only [c, n, m]; decide
  have hc3 : n * m * n⁻¹ = m⁻¹ := by simp only [n, m]; decide
  have hc4 : m * n⁻¹ * m⁻¹ = Equiv.swap 1 2 := by simp only [n, m]; decide
  have hcH : c ∉ H := by
    intro h
    rw [hc2] at h
    rcases hmemH m h with e | e
    · exact absurd e (by simp only [m]; decide)
    · exact absurd e (by simp only [m, n]; decide)
  have hHn : ¬ H.Normal := by
    intro h
    have := h.conj_mem n (Subgroup.mem_zpowers _) m
    rcases hmemH _ this with e | e
    · exact absurd e (by simp only [m, n]; decide)
    · exact absurd e (by simp only [m, n]; decide)
  refine ⟨by simp only [m]; decide, hz, hinf, inferInstanceAs (alternatingGroup (Fin 3)).Normal,
    h1, h2, h3, fun G _ _ h x y => comm_of_card_lt_six G h x y, hc1, hc2, hc3, hc2 ▸ hmK, hc4,
    by simp only [c, mul_assoc], hHn, hcH, ?_⟩
  intro h
  exact h3 (h (Equiv.Perm (Fin 3)) H K hinf n (Subgroup.mem_zpowers _) m hmK)

/-- grp.cosets.false-distributive-law-for-products.witness -/
theorem distributive_law_for_products :
    let V := Multiplicative (ZMod 2 × ZMod 2);
    let a : V := Multiplicative.ofAdd (1, 0);
    let b : V := Multiplicative.ofAdd (0, 1);
    let d : V := Multiplicative.ofAdd (1, 1);
    let H : Subgroup V := Subgroup.zpowers a;
    let K : Subgroup V := Subgroup.zpowers b;
    let L : Subgroup V := Subgroup.zpowers d;
    d = a * b ∧ K ⊓ L = ⊥ ∧ (H : Set V) * ((K ⊓ L : Subgroup V) : Set V) = H ∧
    Nat.card H = 2 ∧ (H : Set V) * (K : Set V) = Set.univ ∧ (H : Set V) * (L : Set V) = Set.univ ∧
    (H : Set V) * ((K ⊓ L : Subgroup V) : Set V) ≠
      ((H : Set V) * (K : Set V)) ∩ ((H : Set V) * (L : Set V)) ∧
    b = 1 * b ∧ b = a * d ∧ b ∈ ((H : Set V) * (K : Set V)) ∩ ((H : Set V) * (L : Set V)) ∧
    (¬ ∃ h ∈ H, ∃ k ∈ K ⊓ L, h * k = b) ∧
    (∀ (G : Type*) [Group G] (A B C : Subgroup G),
      (A : Set G) * ((B ⊓ C : Subgroup G) : Set G) ⊆
        ((A : Set G) * (B : Set G)) ∩ ((A : Set G) * (C : Set G))) := by
  intro V a b d H K L
  have hsq : ∀ x : V, x * x = 1 := by intro x; revert x; unfold V; decide
  have hz : ∀ g : V, ∀ x, x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
    intro g x
    constructor
    · intro hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two, hsq]
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have hH : ∀ x : V, x ∈ H ↔ x = 1 ∨ x = a := hz a
  have hK : ∀ x : V, x ∈ K ↔ x = 1 ∨ x = b := hz b
  have hL : ∀ x : V, x ∈ L ↔ x = 1 ∨ x = d := hz d
  have hd : d = a * b := by unfold d a b V; decide
  have hb1 : b ≠ 1 := by unfold b V; decide
  have hbd : b ≠ d := by unfold b d V; decide
  have hba : b ≠ a := by unfold b a V; decide
  have ha1 : a ≠ 1 := by unfold a V; decide
  have hKL : K ⊓ L = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    rcases (hK x).mp hx.1 with e | e
    · exact e
    · rcases (hL x).mp hx.2 with e' | e'
      · exact e'
      · exact absurd (e.symm.trans e') hbd
  have hHKL : (H : Set V) * ((K ⊓ L : Subgroup V) : Set V) = H := by
    rw [hKL, Subgroup.coe_bot, Set.mul_singleton]; simp
  have hcard : Nat.card H = 2 := by
    have : (H : Set V) = {1, a} := by
      ext x; simpa using hH x
    rw [← SetLike.coe_sort_coe, this, Nat.card_coe_set_eq]
    exact Set.ncard_pair ha1.symm
  have huK : (H : Set V) * (K : Set V) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    have key : ∀ x : V, ∃ h k : V, (h = 1 ∨ h = a) ∧ (k = 1 ∨ k = b) ∧ h * k = x := by
      unfold a b V; decide
    obtain ⟨h, k, hh, hk, e⟩ := key x
    exact ⟨h, (hH h).mpr hh, k, (hK k).mpr hk, e⟩
  have huL : (H : Set V) * (L : Set V) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    have key : ∀ x : V, ∃ h k : V, (h = 1 ∨ h = a) ∧ (k = 1 ∨ k = d) ∧ h * k = x := by
      unfold a d V; decide
    obtain ⟨h, k, hh, hk, e⟩ := key x
    exact ⟨h, (hH h).mpr hh, k, (hL k).mpr hk, e⟩
  have hbH : b ∉ H := by
    intro h
    rcases (hH b).mp h with e | e
    · exact hb1 e
    · exact hba e
  refine ⟨hd, hKL, hHKL, hcard, huK, huL, ?_, (one_mul b).symm, by unfold a b d V; decide,
    by rw [huK, huL]; exact ⟨trivial, trivial⟩, ?_, ?_⟩
  · rw [hHKL, huK, huL, Set.inter_self]
    intro h
    exact hbH (show b ∈ (H : Set V) by rw [h]; trivial)
  · rintro ⟨h, hh, k, hk, e⟩
    rw [hKL, Subgroup.mem_bot] at hk
    rw [hk, mul_one] at e
    exact hbH (e ▸ hh)
  · rintro G _ A B C _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨x, hx, y, hy.1, rfl⟩, ⟨x, hx, y, hy.2, rfl⟩⟩

/-- grp.cosets.false-element-conjugate-to-inverse.witness -/
theorem element_conjugate_to_inverse :
    let u : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1;
    let cyc : Fin 4 → Fin 4 → Fin 4 → Equiv.Perm (Fin 4) :=
      fun a b c => Equiv.swap a b * Equiv.swap b c;
    let c := cyc 0 1 2;
    (u⁻¹ = Multiplicative.ofAdd 2 ∧ ¬ IsConj u u⁻¹) ∧
    (∀ y : Equiv.Perm (Fin 4), (∃ g ∈ alternatingGroup (Fin 4), g * c * g⁻¹ = y) ↔
      y = cyc 0 1 2 ∨ y = cyc 0 2 3 ∨ y = cyc 0 3 1 ∨ y = cyc 1 3 2) ∧
    c⁻¹ = cyc 0 2 1 ∧
    (¬ ∃ g ∈ alternatingGroup (Fin 4), g * c * g⁻¹ = c⁻¹) ∧
    Subgroup.center (alternatingGroup (Fin 4)) = ⊥ ∧
    (∀ g : Equiv.Perm (Fin 4), g * c * g⁻¹ = c⁻¹ ↔
      g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 2 ∨ g = Equiv.swap 1 2) ∧
    (Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 ∧ Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 2) = -1 ∧
      Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 2) = -1) ∧
    (¬ ∀ (G : Type) [Group G] (x : G), IsConj x x⁻¹) := by
  intro u cyc c
  have hu : u⁻¹ = Multiplicative.ofAdd 2 := by unfold u; decide
  have hnu : ¬ IsConj u u⁻¹ := by
    rw [isConj_iff_eq]; unfold u; decide
  have hclass : ∀ y : Equiv.Perm (Fin 4), (∃ g ∈ alternatingGroup (Fin 4), g * c * g⁻¹ = y) ↔
      y = cyc 0 1 2 ∨ y = cyc 0 2 3 ∨ y = cyc 0 3 1 ∨ y = cyc 1 3 2 := by
    simp only [c, cyc, Equiv.Perm.mem_alternatingGroup]
    decide
  have hinv : c⁻¹ = cyc 0 2 1 := by simp only [c, cyc]; decide
  have hno : ¬ ∃ g ∈ alternatingGroup (Fin 4), g * c * g⁻¹ = c⁻¹ := by
    rw [hclass]; simp only [c, cyc]; decide
  have hz : Subgroup.center (alternatingGroup (Fin 4)) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_center_iff] at hz
    rw [Subgroup.mem_bot]
    revert z
    decide
  have hS : ∀ g : Equiv.Perm (Fin 4), g * c * g⁻¹ = c⁻¹ ↔
      g = Equiv.swap 0 1 ∨ g = Equiv.swap 0 2 ∨ g = Equiv.swap 1 2 := by
    simp only [c, cyc]; decide
  refine ⟨⟨hu, hnu⟩, hclass, hinv, hno, hz, hS, by decide, ?_⟩
  intro h
  exact hnu (h _ u)

end Arche.Lessons.Sol.L1.B30
