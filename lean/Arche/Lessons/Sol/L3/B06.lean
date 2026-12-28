import Mathlib
import Arche.Lessons.Catalogue.Actions.CommutingProbability

/-! Certificates for solutions of exercises on the class equation and on classes and subgroups. -/

namespace Arche.Lessons.Sol.L3.B06

open Subgroup ConjClasses

/-! ### class-equation.13 -/

/-- In a non-abelian finite group of order below `12` the order is `6`, `8` or `10`. -/
lemma small_orders (G : Type*) [Group G] [Finite G] (hG : ¬ ∀ a b : G, a * b = b * a)
    (h : Nat.card G < 12) : Nat.card G = 6 ∨ Nat.card G = 8 ∨ Nat.card G = 10 := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have prime : ∀ q, q.Prime → Nat.card G ≠ q := by
    intro q hq hc
    have : Fact q.Prime := ⟨hq⟩
    have : IsCyclic G := isCyclic_of_prime_card hc
    exact hG (IsCyclic.commGroup (α := G)).mul_comm
  have sq : ∀ q, q.Prime → Nat.card G ≠ q ^ 2 := by
    intro q hq hc
    have : Fact q.Prime := ⟨hq⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := q) (G := G) hc
    exact hG this.is_comm.comm
  have h1 : Nat.card G ≠ 1 := by
    intro hc
    have := (Nat.card_eq_one_iff_unique.mp hc).1
    exact hG fun a b => Subsingleton.elim _ _
  have h2 := prime 2 Nat.prime_two
  have h3 := prime 3 Nat.prime_three
  have h5 := prime 5 Nat.prime_five
  have h7 := prime 7 (by norm_num)
  have h11 := prime 11 (by norm_num)
  have h4 := sq 2 Nat.prime_two
  have h9 := sq 3 Nat.prime_three
  norm_num at h4 h9
  omega

lemma small_ambivalent (G : Type*) [Group G] [Finite G] (hG : ¬ ∀ a b : G, a * b = b * a)
    (h : Nat.card G < 12) (x : G) : IsConj x x⁻¹ := by
  by_cases hx2 : x * x = 1
  · rw [inv_eq_of_mul_eq_one_right hx2]
  have hn1 : orderOf x ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    exact hx2 (by rw [h1, one_mul])
  have hn2 : orderOf x ≠ 2 := by
    intro h2
    have := pow_orderOf_eq_one x
    rw [h2, pow_two] at this
    exact hx2 this
  have hnG : orderOf x ≠ Nat.card G := by
    intro hc
    have : IsCyclic G := isCyclic_of_orderOf_eq_card x hc
    exact hG (IsCyclic.commGroup (α := G)).mul_comm
  have hdvd : orderOf x ∣ Nat.card G := orderOf_dvd_natCard x
  have key : Nat.card G = 2 * orderOf x ∧ (orderOf x = 3 ∨ orderOf x = 4 ∨ orderOf x = 5) := by
    have hle : orderOf x ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos hdvd
    rcases small_orders G hG h with hc | hc | hc <;> rw [hc] at hdvd hle hnG ⊢ <;>
      generalize orderOf x = n at * <;> interval_cases n <;> omega
  obtain ⟨hcard, hn⟩ := key
  set H := zpowers x with hH
  have hindex : H.index = 2 := by
    have h1 := H.card_mul_index
    rw [hH, Nat.card_zpowers, hcard, mul_comm 2] at h1
    exact Nat.eq_of_mul_eq_mul_left (orderOf_pos x) h1
  have : H.Normal := normal_of_index_eq_two hindex
  have hex : ∃ y : G, y * x ≠ x * y := by
    by_contra hc
    push Not at hc
    have hle : (QuotientGroup.mk' H).ker ≤ center G := by
      rw [QuotientGroup.ker_mk', hH, zpowers_le, mem_center_iff]
      exact hc
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card (p := 2) (by rw [← index_eq_card, hindex])
    exact hG ((QuotientGroup.mk' H).isMulCommutative_of_isCyclic_of_ker_le_center hle).is_comm.comm
  obtain ⟨y, hy⟩ := hex
  have hyx : y * x * y⁻¹ ∈ H := ‹H.Normal›.conj_mem x (mem_zpowers x) y
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hyx
  have hy2 : y * y ∈ H := by
    have := sq_mem_of_index_two hindex y
    rwa [pow_two] at this
  have hcomm : (y * y) * x * (y * y)⁻¹ = x := by
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hy2
    rw [← hj]
    group
  have hkk : x ^ (k * k) = x := by
    calc x ^ (k * k) = (y * x * y⁻¹) ^ k := by rw [zpow_mul, hk]
      _ = y * x ^ k * y⁻¹ := conj_zpow ..
      _ = (y * y) * x * (y * y)⁻¹ := by rw [hk]; group
      _ = x := hcomm
  have hk1 : ((k * k : ℤ) : ZMod (orderOf x)) = ((1 : ℤ) : ZMod (orderOf x)) := by
    rw [ZMod.intCast_eq_intCast_iff, ← zpow_eq_zpow_iff_modEq, hkk, zpow_one]
  have hkne : (k : ZMod (orderOf x)) ≠ ((1 : ℤ) : ZMod (orderOf x)) := by
    intro hc
    rw [ZMod.intCast_eq_intCast_iff, ← zpow_eq_zpow_iff_modEq, zpow_one, hk] at hc
    exact hy (by simpa [mul_inv_eq_iff_eq_mul] using hc)
  have hkm : (k : ZMod (orderOf x)) = ((-1 : ℤ) : ZMod (orderOf x)) := by
    push_cast at hk1 hkne ⊢
    have d : ∀ n, n = 3 ∨ n = 4 ∨ n = 5 → ∀ a : ZMod n, a * a = 1 → a ≠ 1 → a = -1 := by
      rintro n (rfl | rfl | rfl) <;> decide
    exact d _ hn _ hk1 hkne
  rw [ZMod.intCast_eq_intCast_iff, ← zpow_eq_zpow_iff_modEq, zpow_neg_one, hk] at hkm
  exact isConj_iff.mpr ⟨y, hkm⟩

/-- `C₃ ⋊ C₄`, a generator of `C₄` inverting `C₃`. -/
@[ext] structure Dic3 where
  a : ZMod 3
  b : ZMod 4
deriving DecidableEq, Fintype

def sgn (b : ZMod 4) : ZMod 3 := (-1) ^ b.val

instance : Mul Dic3 := ⟨fun u v => ⟨u.a + sgn u.b * v.a, u.b + v.b⟩⟩
instance : One Dic3 := ⟨⟨0, 0⟩⟩
instance : Inv Dic3 := ⟨fun u => ⟨-(sgn (-u.b) * u.a), -u.b⟩⟩
instance : Group Dic3 :=
  Group.ofLeftAxioms (by decide) (by decide) (by decide)

theorem dihedral_ambivalent (n : ℕ) (x : DihedralGroup n) : IsConj x x⁻¹ := by
  rw [isConj_iff]
  cases x with
  | r i => exact ⟨.sr 0, by simp⟩
  | sr i => exact ⟨1, by simp⟩

/-- `x.grp.actions.class-equation.13.solution`. -/
theorem sol_ce13 :
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (¬ ∀ a b : alternatingGroup (Fin 4), a * b = b * a) ∧
      ∃ x : alternatingGroup (Fin 4), (x : Equiv.Perm (Fin 4)) = c[0, 1, 2] ∧ ¬ IsConj x x⁻¹ ∧
        Finset.univ.image (fun g : alternatingGroup (Fin 4) => ((g * x * g⁻¹ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)))
          = {c[0, 1, 2], c[0, 2, 3], c[0, 3, 1], c[1, 3, 2]}) ∧
    (∀ (G : Type*) [Group G] [Finite G], (¬ ∀ a b : G, a * b = b * a) → Nat.card G < 12 →
      (Nat.card G = 6 ∨ Nat.card G = 8 ∨ Nat.card G = 10) ∧ ∀ x : G, IsConj x x⁻¹) ∧
    (Nat.card Dic3 = 12 ∧ (¬ ∀ a b : Dic3, a * b = b * a) ∧
      orderOf (⟨0, 1⟩ : Dic3) = 4 ∧
      Finset.univ.image (fun g : Dic3 => g * ⟨0, 1⟩ * g⁻¹) = {⟨0, 1⟩, ⟨1, 1⟩, ⟨2, 1⟩} ∧
      ¬ IsConj (⟨0, 1⟩ : Dic3) (⟨0, 1⟩ : Dic3)⁻¹) ∧
    (∀ (n : ℕ) (x : DihedralGroup n), IsConj x x⁻¹) := by
  refine ⟨⟨?_, by decide, ⟨⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, rfl, by decide, by decide⟩⟩,
    fun G _ _ h1 h2 => ⟨small_orders G h1 h2, small_ambivalent G h1 h2⟩,
    ⟨?_, by decide, ?_, by decide, by decide⟩, dihedral_ambivalent⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

/-! ### class-equation.15 -/

open Arche.Lessons.Catalogue.Actions.CommutingProbability in
theorem order_p_cubed (G : Type*) [Group G] (p : ℕ) (hp : p.Prime) (hc : Nat.card G = p ^ 3)
    (hG : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = p ∧ (∀ a : G, a ∉ center G → (conjugatesOf a).ncard = p) ∧
    Nat.card {C : ConjClasses G // C.carrier.Nontrivial} = p ^ 2 - 1 ∧
    Nat.card (ConjClasses G) = p ^ 2 + p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp.ne_zero)
  have hpg : IsPGroup p G := IsPGroup.of_card hc
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hc]
    exact one_lt_pow₀ hp.one_lt (by norm_num)
  have hz : Nat.card (center G) = p := by
    have hnt := hpg.center_nontrivial
    have h1 : 1 < Nat.card (center G) := Finite.one_lt_card_iff_nontrivial.mpr hnt
    have h2 : Nat.card (center G) ∣ p ^ 3 := hc ▸ card_subgroup_dvd_card _
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp h2
    interval_cases k
    · rw [e] at h1; simp at h1
    · rw [e, pow_one]
    · exfalso
      have hi : (center G).index = p := by
        have := (center G).card_mul_index
        rw [e, hc, pow_succ p 2] at this
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
      have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := p) (by rw [← index_eq_card, hi])
      exact hG (isMulCommutative_of_isCyclic_quotient_center_self (G := G)).is_comm.comm
    · exfalso
      have : center G = ⊤ := eq_top_of_card_eq _ (by rw [e, hc])
      exact hG fun a b => (mem_center_iff.mp (this ▸ mem_top b : b ∈ center G) a)
  have hsize : ∀ a : G, a ∉ center G → (conjugatesOf a).ncard = p := by
    intro a ha
    have hlt : center G < centralizer {a} := by
      refine lt_of_le_of_ne (center_le_centralizer _) fun h => ha ?_
      rw [h]; exact mem_centralizer_singleton_iff.mpr rfl
    have h2 : Nat.card (centralizer {a}) ∣ p ^ 3 := hc ▸ card_subgroup_dvd_card _
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp h2
    have h3 : p < Nat.card (centralizer {a}) := by
      rw [← hz]
      refine lt_of_le_of_ne (card_le_of_le hlt.le) fun h => hlt.ne ?_
      exact eq_of_le_of_card_ge hlt.le h.ge
    rw [e] at h3
    have hk2 : 1 < k := by
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (show p ^ 1 < p ^ k by rwa [pow_one])
      exact this
    have hk3 : k ≠ 3 := by
      rintro rfl
      have : centralizer {a} = ⊤ := eq_top_of_card_eq _ (by rw [e, hc])
      apply ha
      rw [mem_center_iff]
      intro g
      exact mem_centralizer_singleton_iff.mp (this ▸ mem_top g : g ∈ centralizer {a})
    have hk' : k = 2 := by omega
    have hi : (centralizer {a}).index = p := by
      have := (centralizer {a}).card_mul_index
      rw [e, hc, hk', pow_succ p 2] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) this
    have := index_centralizer_eq_ncard a
    rw [← hi, this]
  have houter : ∀ C ∈ outer G, C.carrier.ncard = p := by
    intro C hC
    induction C using Quotient.inductionOn with
    | h a =>
      change (ConjClasses.mk a).carrier.ncard = p
      have hn : (ConjClasses.mk a).carrier.Nontrivial := mem_outer.mp hC
      have ha : a ∉ center G := by
        intro ha
        have : ConjClasses.mk a ∈ (noncenter G)ᶜ := (mk_bijOn G).mapsTo ha
        exact this ((mem_noncenter _).mpr hn)
      rw [show (ConjClasses.mk a).carrier = conjugatesOf a from by
        ext b; rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        exact isConj_comm]
      exact hsize a ha
  have e1 := class_equation (G := G)
  rw [Finset.sum_congr rfl houter, Finset.sum_const, smul_eq_mul, hz, hc] at e1
  have hm : (outer G).card = p ^ 2 - 1 := by
    have h1 : ((outer G).card + 1) * p = p ^ 2 * p := by
      rw [add_mul, one_mul, ← pow_succ, add_comm]; exact e1
    have := Nat.eq_of_mul_eq_mul_right hp.pos h1
    omega
  refine ⟨hz, hsize, ?_, ?_⟩
  · rw [← hm, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun C => mem_outer.symm)
  · rw [card_classes, hz, hm]
    have : 1 ≤ p ^ 2 := pow_pos hp.pos 2
    omega

/-- Upper unitriangular `3 × 3` matrices over `ZMod p`, by their three entries. -/
@[ext] structure Heis (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p

namespace Heis
variable {p : ℕ}
instance : Mul (Heis p) := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩⟩
instance : One (Heis p) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis p) := ⟨fun u => ⟨-u.a, -u.b, u.a * u.b - u.c⟩⟩
lemma mul_def (u v : Heis p) : u * v = ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩ := rfl
lemma one_def : (1 : Heis p) = ⟨0, 0, 0⟩ := rfl
lemma inv_def (u : Heis p) : u⁻¹ = ⟨-u.a, -u.b, u.a * u.b - u.c⟩ := rfl
instance : Group (Heis p) :=
  Group.ofLeftAxioms
    (fun u v w => by ext <;> simp only [mul_def] <;> ring)
    (fun u => by ext <;> simp [mul_def, one_def])
    (fun u => by ext <;> simp only [mul_def, one_def, inv_def] <;> ring)
def equiv : Heis p ≃ ZMod p × ZMod p × ZMod p :=
  ⟨fun u => (u.a, u.b, u.c), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
lemma card [NeZero p] : Nat.card (Heis p) = p ^ 3 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring
lemma noncomm (hp : p.Prime) : ¬ ∀ u v : Heis p, u * v = v * u := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have := congrArg Heis.c (h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩)
  simp [mul_def] at this
end Heis

/-- `F_p³ ⋊ C_p`, the generator acting by a single Jordan block. -/
@[ext] structure Jor (p : ℕ) where
  x : ZMod p
  y : ZMod p
  z : ZMod p
  t : ZMod p

namespace Jor
variable {p : ℕ}
def h (t : ZMod p) : ZMod p := t * (t - 1) * 2⁻¹
instance : Mul (Jor p) := ⟨fun u v =>
  ⟨u.x + v.x + u.t * v.y + h u.t * v.z, u.y + v.y + u.t * v.z, u.z + v.z, u.t + v.t⟩⟩
instance : One (Jor p) := ⟨⟨0, 0, 0, 0⟩⟩
lemma mul_def (u v : Jor p) : u * v =
  ⟨u.x + v.x + u.t * v.y + h u.t * v.z, u.y + v.y + u.t * v.z, u.z + v.z, u.t + v.t⟩ := rfl
lemma one_def : (1 : Jor p) = ⟨0, 0, 0, 0⟩ := rfl

variable [Fact p.Prime]

lemma two_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
  simpa using h2

lemma h_add (hp : p ≠ 2) (s t : ZMod p) : h (s + t) = h s + h t + s * t := by
  have := two_ne hp
  unfold h; field_simp; ring

lemma h_zero : h (0 : ZMod p) = 0 := by simp [h]
lemma h_one : h (1 : ZMod p) = 0 := by simp [h]

/-- The inverse: `(-J^{-t} v, -t)`. -/
def inv' (u : Jor p) : Jor p :=
  ⟨-(u.x - u.t * u.y + h (-u.t) * u.z), -(u.y - u.t * u.z), -u.z, -u.t⟩

@[reducible] def group (hp : p ≠ 2) : Group (Jor p) :=
  letI : Inv (Jor p) := ⟨inv'⟩
  Group.ofLeftAxioms
    (fun u v w => by
      ext <;> simp only [mul_def]
      · rw [h_add hp]; ring
      all_goals ring)
    (fun u => by ext <;> simp [mul_def, one_def, h_zero])
    (fun u => by
      have hh : h (-u.t) = -h u.t + u.t * u.t := by
        have := h_add hp u.t (-u.t)
        rw [add_neg_cancel, h_zero] at this
        linear_combination -this
      change (inv' u) * u = 1
      ext <;> simp only [mul_def, one_def, inv'] <;> (try rw [hh]) <;> ring)

omit [Fact p.Prime] in
lemma card [NeZero p] : Nat.card (Jor p) = p ^ 4 := by
  let e : Jor p ≃ ZMod p × ZMod p × ZMod p × ZMod p :=
    ⟨fun u => (u.x, u.y, u.z, u.t), fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring

lemma facts (hp : p ≠ 2) : let := group hp
    (¬ ∀ u v : Jor p, u * v = v * u) ∧ Nat.card (center (Jor p)) = p := by
  let := group hp
  have mem : ∀ u : Jor p, u ∈ center (Jor p) ↔ u.y = 0 ∧ u.z = 0 ∧ u.t = 0 := by
    intro u
    rw [mem_center_iff]
    constructor
    · intro hu
      have e1 := congrArg Jor.y (hu ⟨0, 0, 1, 0⟩)
      simp [mul_def] at e1
      have ht : u.t = 0 := e1
      have e2 := hu ⟨0, 0, 0, 1⟩
      have ex := congrArg Jor.x e2
      have ey := congrArg Jor.y e2
      simp [mul_def, ht, h_zero, h_one] at ex ey
      have hz : u.z = 0 := by linear_combination ey
      exact ⟨by linear_combination ex, hz, ht⟩
    · rintro ⟨hy, hz, ht⟩ g
      ext <;> simp only [mul_def, hy, hz, ht, h_zero] <;> ring
  constructor
  · intro hc
    have : (⟨0, 0, 1, 0⟩ : Jor p) ∈ center (Jor p) :=
      mem_center_iff.mpr fun g => hc g _
    exact one_ne_zero ((mem _).mp this).2.1
  · have e : center (Jor p) ≃ ZMod p :=
      { toFun := fun u => u.1.x
        invFun := fun c => ⟨⟨c, 0, 0, 0⟩, (mem _).mpr ⟨rfl, rfl, rfl⟩⟩
        left_inv := fun u => by
          obtain ⟨hy, hz, ht⟩ := (mem _).mp u.2
          apply Subtype.ext
          ext <;> simp [hy, hz, ht]
        right_inv := fun c => rfl }
    rw [Nat.card_congr e, Nat.card_zmod]
end Jor

lemma singleton_classes (G : Type*) [Group G] :
    Nat.card {C : ConjClasses G // ¬ C.carrier.Nontrivial} = Nat.card (center G) :=
  (Nat.card_congr ((mk_bijOn G).equiv _)).symm

/-- The sizes of the conjugacy classes. -/
def classSizes (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Multiset ℕ :=
  (Finset.univ.image fun x : G => Finset.univ.image fun g => g * x * g⁻¹).val.map Finset.card

/-- `F_2` unitriangular matrices form `D₄`: `(a, b, c)` goes to `s^a (sr)^b (r²)^(c + ab)`. -/
def heisD4 (u : Heis 2) : DihedralGroup 4 :=
  .sr 0 ^ u.a.val * .sr 1 ^ u.b.val * .r 2 ^ (u.c + u.a * u.b).val

lemma heisD4_iso : Nonempty (Heis 2 ≃* DihedralGroup 4) := by
  have mul : ∀ a b c d e f : ZMod 2, heisD4 (⟨a, b, c⟩ * ⟨d, e, f⟩) =
      heisD4 ⟨a, b, c⟩ * heisD4 ⟨d, e, f⟩ := by
    unfold heisD4; simp only [Heis.mul_def]; decide
  have inj : ∀ a b c d e f : ZMod 2, heisD4 ⟨a, b, c⟩ = heisD4 ⟨d, e, f⟩ →
      a = d ∧ b = e ∧ c = f := by
    unfold heisD4; decide
  have hinj : Function.Injective heisD4 := fun u v huv => by
    obtain ⟨h1, h2, h3⟩ := inj u.a u.b u.c v.a v.b v.c huv
    exact Heis.ext h1 h2 h3
  have : Finite (Heis 2) := Finite.of_equiv _ (Heis.equiv (p := 2)).symm
  have hbij : Function.Bijective heisD4 :=
    (Nat.bijective_iff_injective_and_card heisD4).mpr
      ⟨hinj, by rw [Heis.card, DihedralGroup.nat_card]; norm_num⟩
  exact ⟨MulEquiv.ofBijective (MulHom.mk heisD4 fun u v => mul u.a u.b u.c v.a v.b v.c) hbij⟩

/-- `x.grp.actions.class-equation.15.solution`. -/
theorem sol_ce15 :
    ((Nat.card (center (DihedralGroup 4)) = 2 ∧ Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧
        classSizes (DihedralGroup 4) = {1, 1, 2, 2, 2}) ∧
      (Nat.card (center (QuaternionGroup 2)) = 2 ∧ Nat.card (ConjClasses (QuaternionGroup 2)) = 5 ∧
        classSizes (QuaternionGroup 2) = {1, 1, 2, 2, 2})) ∧
    (∀ (p : ℕ), p.Prime → ∀ (G : Type*) [Group G], Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) →
      Nat.card (center G) = p ∧ (∀ a : G, a ∉ center G → (conjugatesOf a).ncard = p) ∧
      Nat.card {C : ConjClasses G // C.carrier.Nontrivial} = p ^ 2 - 1 ∧
      Nat.card (ConjClasses G) = p ^ 2 + p - 1) ∧
    (∀ (p : ℕ), p.Prime → ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂),
      Nat.card G₁ = p ^ 4 ∧ (¬ ∀ a b : G₁, a * b = b * a) ∧ Nat.card (center G₁) = p ^ 2 ∧
      (∀ a : G₁, a ∉ center G₁ → (conjugatesOf a).ncard = p) ∧
      Nat.card G₂ = p ^ 4 ∧ (¬ ∀ a b : G₂, a * b = b * a) ∧ Nat.card (center G₂) = p ∧
      Nat.card {C : ConjClasses G₁ // ¬ C.carrier.Nontrivial} ≠
        Nat.card {C : ConjClasses G₂ // ¬ C.carrier.Nontrivial}) ∧
    (classSizes (DihedralGroup 4 × Multiplicative (ZMod 2)) = {1, 1, 1, 1, 2, 2, 2, 2, 2, 2} ∧
      Nat.card (center (DihedralGroup 8)) = 2 ∧
      (∀ x : DihedralGroup 8, x ∈ center (DihedralGroup 8) ↔ x = 1 ∨ x = .r 4) ∧
      classSizes (DihedralGroup 8) = {1, 1, 2, 2, 2, 4, 4}) ∧
    (Nonempty (Heis 2 ≃* DihedralGroup 4) ∧
      classSizes (QuaternionGroup 2 × Multiplicative (ZMod 2)) =
        {1, 1, 1, 1, 2, 2, 2, 2, 2, 2}) := by
  have d8 : ∀ x : DihedralGroup 8, x ∈ center (DihedralGroup 8) ↔ x = 1 ∨ x = .r 4 := by
    simp only [mem_center_iff]; decide
  have d8c : Nat.card (center (DihedralGroup 8)) = 2 := by
    have : (center (DihedralGroup 8) : Set (DihedralGroup 8)) = {1, .r 4} := by
      ext x; exact d8 x
    change Nat.card (center (DihedralGroup 8) : Set (DihedralGroup 8)) = 2
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  refine ⟨?_, fun p hp G _ h1 h2 => order_p_cubed G p hp h1 h2, ?_, ⟨by decide, d8c, d8, by decide⟩, heisD4_iso, by decide⟩
  · have a := order_p_cubed (DihedralGroup 4) 2 Nat.prime_two
      (by rw [DihedralGroup.nat_card]; norm_num) (by decide)
    have b := order_p_cubed (QuaternionGroup 2) 2 Nat.prime_two
      (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num) (by decide)
    exact ⟨⟨a.1, a.2.2.2, by decide⟩, ⟨b.1, b.2.2.2, by decide⟩⟩
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have H := order_p_cubed (Heis p) p hp Heis.card (Heis.noncomm hp)
    have c1 : Nat.card (Heis p × Multiplicative (ZMod p)) = p ^ 4 := by
      rw [Nat.card_prod, Heis.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; ring
    have n1 : ¬ ∀ a b : Heis p × Multiplicative (ZMod p), a * b = b * a := fun h =>
      Heis.noncomm hp fun u v => congrArg Prod.fst (h (u, 1) (v, 1))
    have mem : ∀ u : Heis p × Multiplicative (ZMod p),
        u ∈ center (Heis p × Multiplicative (ZMod p)) ↔ u.1 ∈ center (Heis p) := by
      intro u
      simp only [mem_center_iff]
      constructor
      · intro h g; exact congrArg Prod.fst (h (g, 1))
      · intro h g; exact Prod.ext (h g.1) (mul_comm _ _)
    have z1 : Nat.card (center (Heis p × Multiplicative (ZMod p))) = p ^ 2 := by
      have e : center (Heis p × Multiplicative (ZMod p)) ≃ center (Heis p) × Multiplicative (ZMod p) :=
        { toFun := fun u => (⟨u.1.1, (mem _).mp u.2⟩, u.1.2)
          invFun := fun v => ⟨(v.1.1, v.2), (mem _).mpr v.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_prod, H.1, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod, pow_two]
    have s1 : ∀ a : Heis p × Multiplicative (ZMod p), a ∉ center _ → (conjugatesOf a).ncard = p := by
      intro a ha
      have : conjugatesOf a = (fun h => (h, a.2)) '' conjugatesOf a.1 := by
        ext b
        simp only [conjugatesOf, Set.mem_ofPred_eq, Set.mem_image, isConj_iff]
        constructor
        · rintro ⟨c, rfl⟩
          exact ⟨c.1 * a.1 * c.1⁻¹, ⟨c.1, rfl⟩, Prod.ext rfl (by simp)⟩
        · rintro ⟨h, ⟨c, rfl⟩, rfl⟩
          exact ⟨(c, 1), Prod.ext rfl (by simp)⟩
      rw [this, Set.ncard_image_of_injective _ fun x y h => congrArg Prod.fst h]
      exact H.2.1 _ (fun h => ha ((mem _).mpr h))
    have fin : ∀ (G₂ : Type) [Group G₂], Nat.card G₂ = p ^ 4 → (¬ ∀ a b : G₂, a * b = b * a) →
        Nat.card (center G₂) = p → ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂),
        Nat.card G₁ = p ^ 4 ∧ (¬ ∀ a b : G₁, a * b = b * a) ∧ Nat.card (center G₁) = p ^ 2 ∧
        (∀ a : G₁, a ∉ center G₁ → (conjugatesOf a).ncard = p) ∧
        Nat.card G₂ = p ^ 4 ∧ (¬ ∀ a b : G₂, a * b = b * a) ∧ Nat.card (center G₂) = p ∧
        Nat.card {C : ConjClasses G₁ // ¬ C.carrier.Nontrivial} ≠
          Nat.card {C : ConjClasses G₂ // ¬ C.carrier.Nontrivial} := by
      intro G₂ _ c2 n2 z2
      refine ⟨Heis p × Multiplicative (ZMod p), G₂, inferInstance, inferInstance,
        c1, n1, z1, s1, c2, n2, z2, ?_⟩
      rw [singleton_classes, singleton_classes, z1, z2]
      intro h
      have := Nat.pow_right_injective hp.two_le (h.trans (pow_one p).symm)
      omega
    by_cases h2 : p = 2
    · subst h2
      refine fin (DihedralGroup 8) ?_ (by decide) d8c
      rw [DihedralGroup.nat_card]; norm_num
    · let := Jor.group (p := p) h2
      exact fin (Jor p) Jor.card (Jor.facts h2).1 (Jor.facts h2).2

/-! ### class-equation.16 -/

lemma coprime_aut {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (h : Nat.Coprime (Nat.card G) (Nat.card (MulAut N))) : N ≤ center G := by
  set γ : G →* MulAut N := MulAut.conjNormal with hγ
  have h1 : Nat.card γ.range ∣ Nat.card G := card_range_dvd γ
  have h2 : Nat.card γ.range ∣ Nat.card (MulAut N) := card_subgroup_dvd_card _
  have h3 : Nat.card γ.range = 1 := Nat.eq_one_of_dvd_coprimes h h1 h2
  have h4 : γ.range = ⊥ := eq_bot_of_card_eq _ h3
  intro n hn
  rw [mem_center_iff]
  intro g
  have h5 : γ g = 1 := by
    have : γ g ∈ γ.range := ⟨g, rfl⟩
    rwa [h4, mem_bot] at this
  have h6 := congrArg (fun f : MulAut N => (f ⟨n, hn⟩ : G)) h5
  simp only [hγ, MulAut.conjNormal_apply, MulAut.one_apply] at h6
  exact mul_inv_eq_iff_eq_mul.mp h6

lemma aut_seven (N : Type*) [Group N] (h : Nat.card N = 7) : Nat.card (MulAut N) = 6 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : IsCyclic N := isCyclic_of_prime_card h
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  rw [IsCyclic.card_mulAut, h]
  decide

/-- `C₇ ⋊ C₃`. -/
@[ext] structure F21 where
  x : ZMod 7
  y : ZMod 3
deriving DecidableEq, Fintype

def tw (y : ZMod 3) : ZMod 7 := 2 ^ y.val
lemma tw_add : ∀ a b : ZMod 3, tw (a + b) = tw a * tw b := by decide
instance : Mul F21 := ⟨fun u v => ⟨u.x + tw u.y * v.x, u.y + v.y⟩⟩
instance : One F21 := ⟨⟨0, 0⟩⟩
instance : Inv F21 := ⟨fun u => ⟨-(tw (-u.y) * u.x), -u.y⟩⟩
lemma F21.mul_def (u v : F21) : u * v = ⟨u.x + tw u.y * v.x, u.y + v.y⟩ := rfl
instance : Group F21 :=
  Group.ofLeftAxioms
    (fun u v w => by
      ext <;> simp only [F21.mul_def]
      · rw [tw_add]; ring
      · ring)
    (by decide) (by decide)

def proj : F21 →* Multiplicative (ZMod 3) where
  toFun u := .ofAdd u.y
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `x.grp.actions.class-equation.16.solution`. -/
theorem sol_ce16 :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      Nat.Coprime (Nat.card G) (Nat.card (MulAut N)) → N ≤ center G) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      Nat.card G = 35 → Nat.card N = 7 → N ≤ center G) ∧
    (Nat.card F21 = 21 ∧ ∃ N : Subgroup F21, N.Normal ∧ Nat.card N = 7 ∧ ¬ N ≤ center F21 ∧
      Nat.card (MulAut N) = 6 ∧ Nat.gcd (Nat.card F21) (Nat.card (MulAut N)) = 3) := by
  refine ⟨fun G _ _ N _ h => coprime_aut N h, ?_, ?_⟩
  · intro G _ N _ hG hN
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    apply coprime_aut
    rw [hG, aut_seven N hN]
    decide
  · have c : Nat.card F21 = 21 := by rw [Nat.card_eq_fintype_card]; decide
    have k : Nat.card proj.ker = 7 := by
      have e : proj.ker ≃ ZMod 7 :=
        { toFun := fun u => u.1.x
          invFun := fun a => ⟨⟨a, 0⟩, rfl⟩
          left_inv := fun u => by
            have h : u.1.y = 0 := u.2
            apply Subtype.ext
            exact F21.ext rfl h.symm
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_zmod]
    have a := aut_seven proj.ker k
    refine ⟨c, proj.ker, inferInstance, k, ?_, a, by rw [c, a]; decide⟩
    intro h
    have := mem_center_iff.mp (h (show (⟨1, 0⟩ : F21) ∈ proj.ker from rfl)) ⟨0, 1⟩
    exact absurd this (by decide)

/-! ### classes-and-subgroups.01 -/

def R : Subgroup (DihedralGroup 4) where
  carrier := {x | x = .r 0 ∨ x = .r 1 ∨ x = .r 2 ∨ x = .r 3}
  one_mem' := by decide
  mul_mem' {a b} := by revert a b; simp only [Set.mem_ofPred_eq]; decide
  inv_mem' {a} := by revert a; simp only [Set.mem_ofPred_eq]; decide

def K : Subgroup (DihedralGroup 4) where
  carrier := {x | x = 1 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2}
  one_mem' := by decide
  mul_mem' {a b} := by revert a b; simp only [Set.mem_ofPred_eq]; decide
  inv_mem' {a} := by revert a; simp only [Set.mem_ofPred_eq]; decide

instance : DecidablePred (· ∈ R) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .r 1 ∨ x = .r 2 ∨ x = .r 3))
instance : DecidablePred (· ∈ K) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2))

lemma abelian_classes (H : Type*) [Group H] (h : ∀ a b : H, a * b = b * a) :
    (∀ a b : H, IsConj a b ↔ a = b) ∧ Nat.card (ConjClasses H) = Nat.card H := by
  have e : ∀ a b : H, IsConj a b ↔ a = b := by
    intro a b
    refine ⟨fun hc => ?_, fun hc => hc ▸ IsConj.refl a⟩
    obtain ⟨c, hc⟩ := isConj_iff.mp hc
    rw [h c a, mul_inv_cancel_right] at hc
    exact hc
  exact ⟨e, (Nat.card_congr (Equiv.ofBijective ConjClasses.mk
    ⟨fun a b hab => (e a b).mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab),
      ConjClasses.mk_surjective⟩)).symm⟩

/-- `x.grp.actions.classes-and-subgroups.01.solution`. -/
theorem sol_cs01 :
    R = zpowers (.r 1) ∧ (K : Set (DihedralGroup 4)) = {1, .r 2, .sr 0, .sr 2} ∧
    R.index = 2 ∧ K.index = 2 ∧ R.Normal ∧ K.Normal ∧
    (Finset.univ.image (fun g : DihedralGroup 4 => g * 1 * g⁻¹) = {1} ∧
      Finset.univ.image (fun g : DihedralGroup 4 => g * .r 2 * g⁻¹) = {.r 2} ∧
      Finset.univ.image (fun g : DihedralGroup 4 => g * .r 1 * g⁻¹) = {.r 1, .r 3} ∧
      Finset.univ.image (fun g : DihedralGroup 4 => g * .sr 0 * g⁻¹) = {.sr 0, .sr 2} ∧
      Finset.univ.image (fun g : DihedralGroup 4 => g * .sr 3 * g⁻¹) = {.sr 3, .sr 1}) ∧
    ((∀ a b : R, IsConj a b ↔ a = b) ∧ (∀ a b : K, IsConj a b ↔ a = b)) ∧
    (Nat.card (ConjClasses R) = 4 ∧ Nat.card (ConjClasses K) = 4 ∧
      Nat.card (ConjClasses (DihedralGroup 4)) = 5) ∧
    (centralizer {(.r 1 : DihedralGroup 4)} = R ∧ centralizer {(.sr 0 : DihedralGroup 4)} = K) := by
  have cR : Nat.card R = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have cK : Nat.card K = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have c8 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have iR : R.index = 2 := by have := R.card_mul_index; rw [cR, c8] at this; omega
  have iK : K.index = 2 := by have := K.card_mul_index; rw [cK, c8] at this; omega
  have aR := abelian_classes R (by decide)
  have aK := abelian_classes K (by decide)
  have d4 := order_p_cubed (DihedralGroup 4) 2 Nat.prime_two (by rw [c8]; norm_num) (by decide)
  refine ⟨?_, ?_, iR, iK, normal_of_index_eq_two iR, normal_of_index_eq_two iK,
    ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨aR.1, aK.1⟩,
    ⟨by rw [aR.2, cR], by rw [aK.2, cK], d4.2.2.2⟩, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      rcases hx with rfl | rfl | rfl | rfl <;> rw [mem_zpowers_iff]
      exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
    · rw [zpowers_le]; decide
  · ext x; rfl
  · ext x; rw [mem_centralizer_singleton_iff]; change x * .r 1 = .r 1 * x ↔ x ∈ R; revert x; decide
  · ext x; rw [mem_centralizer_singleton_iff]; change x * .sr 0 = .sr 0 * x ↔ x ∈ K; revert x; decide

/-! ### classes-and-subgroups.02 -/

/-- `x.grp.actions.classes-and-subgroups.02.solution`. Part (b) is stated for the witness
`D4 × C2`, with `D4 = DihedralGroup 4` and `C2 = Multiplicative (ZMod 2)`; its centre is
`{e, r²} × C2`. -/
theorem sol_cs02 :
    (∀ (G : Type*) [Group G] [Finite G],
      (Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1} : ℚ) / (Nat.card (G × G) : ℚ) ≠ 3 / 4) ∧
    (Nat.card (DihedralGroup 4 × Multiplicative (ZMod 2)) = 16 ∧
      (∀ x : DihedralGroup 4 × Multiplicative (ZMod 2),
        x ∈ center (DihedralGroup 4 × Multiplicative (ZMod 2)) ↔ x.1 = 1 ∨ x.1 = .r 2) ∧
      Nat.card (center (DihedralGroup 4 × Multiplicative (ZMod 2))) = 4 ∧
      (center (DihedralGroup 4 × Multiplicative (ZMod 2))).index = 4 ∧
      Nat.card (ConjClasses (DihedralGroup 4 × Multiplicative (ZMod 2))) = 10 ∧
      (Nat.card {q : (DihedralGroup 4 × Multiplicative (ZMod 2)) ×
            (DihedralGroup 4 × Multiplicative (ZMod 2)) // q.1 * q.2 = q.2 * q.1} : ℚ) /
          (Nat.card ((DihedralGroup 4 × Multiplicative (ZMod 2)) ×
            (DihedralGroup 4 × Multiplicative (ZMod 2))) : ℚ) = 5 / 8) := by
  constructor
  · intro G _ _
    by_cases h : ∀ a b : G, a * b = b * a
    · have e : Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1} = Nat.card (G × G) :=
        Nat.card_congr (Equiv.subtypeUnivEquiv fun q => h q.1 q.2)
      rw [e, div_self (by exact_mod_cast (Nat.card_pos (α := G × G)).ne')]
      norm_num
    · have := (Arche.Lessons.Catalogue.Actions.CommutingProbability.certificate G h).2.2.1
      intro e
      rw [e] at this
      norm_num at this
  · let G := DihedralGroup 4 × Multiplicative (ZMod 2)
    have c : Nat.card G = 16 := by
      rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have n : ¬ ∀ a b : G, a * b = b * a := by decide
    have m : ∀ x : G, x ∈ center G ↔ x.1 = 1 ∨ x.1 = .r 2 := by
      intro x
      rw [mem_center_iff]
      revert x; decide
    have z : Nat.card (center G) = 4 := by
      have : (center G : Set G) = ({1, .r 2} : Finset (DihedralGroup 4)) ×ˢ
          (Finset.univ : Finset (Multiplicative (ZMod 2))) := by
        ext x
        rw [SetLike.mem_coe, m, Finset.mem_coe, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_univ, and_true]
      change Nat.card (center G : Set G) = 4
      rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rfl
    have i : (center G).index = 4 := by
      have := (center G).card_mul_index; rw [z, c] at this; omega
    have cert := Arche.Lessons.Catalogue.Actions.CommutingProbability.certificate G n
    have k : (Nat.card (ConjClasses G) : ℚ) = 5 / 8 * Nat.card G := cert.1.2.2.mpr i
    rw [c] at k
    have k' : Nat.card (ConjClasses G) = 10 := by
      have : (Nat.card (ConjClasses G) : ℚ) = 10 := by rw [k]; norm_num
      exact_mod_cast this
    exact ⟨c, m, z, i, k', cert.2.2.2.mpr i⟩

/-! ### classes-and-subgroups.03 -/

open Equiv

instance : DecidablePred (· ∈ alternatingGroup (Fin 4)) := fun _ =>
  decidable_of_iff _ Perm.mem_alternatingGroup.symm

def xx : Perm (Fin 4) := c[0, 1] * c[2, 3]
def yy : Perm (Fin 4) := c[0, 1, 2]

def V4 : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = xx ∨ g = c[0, 2] * c[1, 3] ∨ g = c[0, 3] * c[1, 2]}
  one_mem' := by decide
  mul_mem' {a b} := by revert a b; simp only [Set.mem_ofPred_eq]; decide
  inv_mem' {a} := by revert a; simp only [Set.mem_ofPred_eq]; decide

instance : DecidablePred (· ∈ V4) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = xx ∨ g = c[0, 2] * c[1, 3] ∨ g = c[0, 3] * c[1, 2]))

/-- The classes of `N` into which the class of `x` in `S₄` breaks. -/
def pieces (N : Subgroup (Perm (Fin 4))) [DecidablePred (· ∈ N)] (x : Perm (Fin 4)) :
    Finset (Finset N) :=
  (Finset.univ.filter fun n : N => IsConj x (n : Perm (Fin 4))).image
    fun n => Finset.univ.image fun h : N => h * n * h⁻¹

set_option maxRecDepth 20000 in
/-- `x.grp.actions.classes-and-subgroups.03.solution`. -/
theorem sol_cs03 :
    (V4.Normal ∧ V4.index = 6 ∧ (∀ a b : V4, a * b = b * a) ∧
      (Finset.univ.filter fun g => IsConj xx g) =
        {xx, c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} ∧
      Nat.card (centralizer {xx}) = 8 ∧ V4 ⊔ centralizer {xx} = centralizer {xx} ∧
      (V4 ⊔ centralizer {xx}).index = 3 ∧
      (pieces V4 xx).card = 3 ∧ ∀ c ∈ pieces V4 xx, c.card = 1) ∧
    ((Finset.univ.filter fun g => IsConj yy g).card = 8 ∧
      Nat.card (centralizer {yy}) = 3 ∧ centralizer {yy} = zpowers yy ∧
      centralizer {yy} ≤ alternatingGroup (Fin 4) ∧
      alternatingGroup (Fin 4) ⊔ centralizer {yy} = alternatingGroup (Fin 4) ∧
      (alternatingGroup (Fin 4) ⊔ centralizer {yy}).index = 2 ∧
      (pieces (alternatingGroup (Fin 4)) yy).card = 2 ∧
      ∀ c ∈ pieces (alternatingGroup (Fin 4)) yy, c.card = 4) := by
  have c24 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have cV : Nat.card V4 = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have nV : V4.Normal := ⟨fun n hn g => by
    have : ∀ n g : Perm (Fin 4), n ∈ V4 → g * n * g⁻¹ ∈ V4 := by decide
    exact this n g hn⟩
  have iV : V4.index = 6 := by have := V4.card_mul_index; rw [cV, c24] at this; omega
  have mx : ∀ g, g ∈ centralizer {xx} ↔ g * xx = xx * g := fun g => mem_centralizer_singleton_iff
  have my : ∀ g, g ∈ centralizer {yy} ↔ g * yy = yy * g := fun g => mem_centralizer_singleton_iff
  have cx : Nat.card (centralizer {xx}) = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mx), Nat.card_eq_fintype_card]; decide
  have cy : Nat.card (centralizer {yy}) = 3 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight my), Nat.card_eq_fintype_card]; decide
  have le : V4 ≤ centralizer {xx} := fun g hg => by
    have : ∀ g ∈ V4, g * xx = xx * g := by decide
    exact (mx g).mpr (this g hg)
  have ix : (centralizer {xx}).index = 3 := by
    have := (centralizer {xx}).card_mul_index; rw [cx, c24] at this; omega
  have zy : zpowers yy = centralizer {yy} := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr ((my _).mpr rfl)) ?_
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [cy, Nat.card_zpowers, orderOf_eq_prime (p := 3) (by decide) (by decide)]
  have leA : centralizer {yy} ≤ alternatingGroup (Fin 4) := by
    rw [← zy, zpowers_le, Perm.mem_alternatingGroup]; decide
  refine ⟨⟨nV, iV, by decide, by decide, cx, sup_eq_right.mpr le, by rw [sup_eq_right.mpr le, ix],
    by decide, by decide⟩, by decide, cy, zy.symm, leA, sup_eq_left.mpr leA, ?_, by decide, by decide⟩
  rw [sup_eq_left.mpr leA]
  exact alternatingGroup.index_eq_two

/-! ### classes-and-subgroups.05 -/

/-- `x.grp.actions.classes-and-subgroups.05.solution`. -/
theorem sol_cs05 :
    (∃ S : Set (Multiplicative (ZMod 4)), (1 : Multiplicative (ZMod 4)) ∈ S ∧
      (∀ x ∈ S, ∀ g, g * x * g⁻¹ ∈ S) ∧ S.ncard = 2 ∧
      S.ncard ∣ Nat.card (Multiplicative (ZMod 4)) ∧
      ¬ ∃ H : Subgroup (Multiplicative (ZMod 4)), (H : Set _) = S) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 4 → ∀ S : Set G, (1 : G) ∈ S →
      (∀ x ∈ S, ∀ g, g * x * g⁻¹ ∈ S) → S.ncard ∣ Nat.card G → ∃ H : Subgroup G, (H : Set G) = S) ∧
    (∃ S : Finset (DihedralGroup 6), S = {1, .sr 0, .sr 4, .sr 2} ∧
      (∀ x ∈ S, ∀ g, g * x * g⁻¹ ∈ S) ∧ S.card = 4 ∧ S.card ∣ Nat.card (DihedralGroup 6) ∧
      (.sr 0 * .sr 4 : DihedralGroup 6) ∉ S) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G), (∀ x ∈ N, ∀ g : G, g * x * g⁻¹ ∈ N) → N.Normal) := by
  refine ⟨?_, ?_, ?_, fun G _ N h => ⟨h⟩⟩
  · refine ⟨{1, .ofAdd 1}, Set.mem_insert _ _, ?_, ?_, ?_, ?_⟩
    · intro x hx g
      rwa [mul_comm g, mul_inv_cancel_right]
    · exact Set.ncard_pair (by decide)
    · rw [Set.ncard_pair (by decide), Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      norm_num
    · rintro ⟨H, hH⟩
      have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈ H := by
        rw [← SetLike.mem_coe, hH]; exact Or.inr rfl
      have h2 := H.mul_mem h1 h1
      rw [← SetLike.mem_coe, hH] at h2
      rcases h2 with h2 | h2
      · exact absurd h2 (by decide)
      · exact absurd (Set.mem_singleton_iff.mp h2) (by decide)
  · intro G _ _ hG S h1 _ hd
    have hpos : 0 < Nat.card G := Nat.card_pos
    have : S.ncard = 1 ∨ S.ncard = Nat.card G := by
      have hle := Nat.le_of_dvd hpos hd
      have h0 : S.ncard ≠ 0 := fun h => by
        rw [h] at hd; exact hpos.ne' (zero_dvd_iff.mp hd)
      interval_cases hc : Nat.card G <;> interval_cases hs : S.ncard <;> omega
    rcases this with h | h
    · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h
      refine ⟨⊥, ?_⟩
      rw [ha] at h1 ⊢
      rw [coe_bot, Set.mem_singleton_iff.mp h1]
    · refine ⟨⊤, ?_⟩
      rw [coe_top, eq_comm]
      exact Set.eq_of_subset_of_ncard_le (Set.subset_univ S) (by rw [Set.ncard_univ, h])
  · refine ⟨_, rfl, by decide, by decide, ?_, by decide⟩
    rw [DihedralGroup.nat_card]; decide

/-! ### classes-and-subgroups.06 -/

/-- `x.grp.actions.classes-and-subgroups.06.solution`. -/
theorem sol_cs06 :
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H.index = 2 → ∀ x : H,
      Odd (Nat.card (centralizer {(x : G)})) → ∃ y z : H, ¬ IsConj y z ∧
        conjugatesOf (x : G) = Subtype.val '' conjugatesOf y ∪ Subtype.val '' conjugatesOf z) ∧
    (Even (Nat.card (Multiplicative (ZMod 4))) ∧
      (.ofAdd 1 : Multiplicative (ZMod 4))⁻¹ = .ofAdd 3 ∧
      ¬ IsConj (.ofAdd 1 : Multiplicative (ZMod 4)) (.ofAdd 1)⁻¹) ∧
    (∀ (G : Type*) [Group G] [Finite G], Even (Nat.card G) → ∃ x : G, x ≠ 1 ∧ x⁻¹ = x) := by
  refine ⟨?_, ⟨?_, by decide, by decide⟩, ?_⟩
  · intro G _ _ H hH x hodd
    have hC : centralizer {(x : G)} ≤ H := by
      intro c hc
      have h1 : orderOf c ∣ Nat.card (centralizer {(x : G)}) := by
        have := orderOf_dvd_natCard (⟨c, hc⟩ : centralizer {(x : G)})
        rwa [orderOf_mk] at this
      obtain ⟨k, hk⟩ := hodd.of_dvd_nat h1
      have h2 : (c ^ 2) ^ (k + 1) = c := by
        rw [← pow_mul, show 2 * (k + 1) = orderOf c + 1 by omega, pow_succ, pow_orderOf_eq_one,
          one_mul]
      rw [← h2]
      exact H.pow_mem (sq_mem_of_index_two hH c) _
    obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
      by_contra h
      push Not at h
      rw [(eq_top_iff' H).mpr h, index_top] at hH
      omega
    have : H.Normal := normal_of_index_eq_two hH
    have hz : g * (x : G) * g⁻¹ ∈ H := this.conj_mem _ x.2 g
    refine ⟨x, ⟨_, hz⟩, ?_, ?_⟩
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      have e : (c : G) * x * (c : G)⁻¹ = g * x * g⁻¹ := congrArg Subtype.val hc
      have : g⁻¹ * c ∈ centralizer {(x : G)} := by
        rw [mem_centralizer_singleton_iff]
        calc g⁻¹ * c * x = g⁻¹ * ((c : G) * x * (c : G)⁻¹) * c := by group
          _ = x * (g⁻¹ * c) := by rw [e]; group
      have h2 := hC this
      apply hg
      have h3 := H.mul_mem c.2 (H.inv_mem h2)
      simpa using h3
    · ext b
      constructor
      · intro hb
        obtain ⟨a, rfl⟩ := isConj_iff.mp hb
        by_cases ha : a ∈ H
        · left
          exact ⟨⟨a, ha⟩ * x * ⟨a, ha⟩⁻¹, isConj_iff.mpr ⟨_, rfl⟩, rfl⟩
        · right
          have h' : a * g⁻¹ ∈ H := by
            rw [mul_mem_iff_of_index_two hH, inv_mem_iff]
            exact iff_of_false ha hg
          refine ⟨⟨a * g⁻¹, h'⟩ * ⟨_, hz⟩ * ⟨a * g⁻¹, h'⟩⁻¹, isConj_iff.mpr ⟨_, rfl⟩, ?_⟩
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact H.subtype.map_isConj hw
        · exact (show IsConj (x : G) (g * x * g⁻¹) from isConj_iff.mpr ⟨g, rfl⟩).trans
            (H.subtype.map_isConj hw)
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide
  · intro G _ _ h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (even_iff_two_dvd.mp h)
    refine ⟨x, ?_, ?_⟩
    · rintro rfl; simp at hx
    · have := pow_orderOf_eq_one x
      rw [hx, pow_two] at this
      exact inv_eq_of_mul_eq_one_right this

end Arche.Lessons.Sol.L3.B06
