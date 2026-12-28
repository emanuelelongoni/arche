import Mathlib

/-!
Certificates for the worked solutions of Exercises 10 to 16 on Burnside's normal complement
theorem and Exercise 1 on central extensions.
-/

namespace Arche.Lessons.Sol.L5.B3

open Subgroup
open scoped commutatorElement

/-- x.grp.extensions.central-extensions.01.solution -/
theorem central_square {G : Type*} [Group G] :
    (∀ g h : G, Commute ⁅h, g⁆ g →
      (g * h) ^ 2 = g * (h * g) * h ∧ g * (h * g) * h = g * (⁅h, g⁆ * g * h) * h ∧
      g * (⁅h, g⁆ * g * h) * h = ⁅h, g⁆ * g ^ 2 * h ^ 2) ∧
    (commutator G ≤ center G → ∀ g h : G, Commute ⁅h, g⁆ g) ∧
    (∀ (Q : Type*) [CommGroup Q] (π : G →* Q), π.ker ≤ center G →
      ∀ g h : G, ⁅h, g⁆ ∈ center G ∧ Commute ⁅h, g⁆ g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h hc
    refine ⟨by rw [pow_two]; group, by rw [commutatorElement_def]; group, ?_⟩
    have e : g * ⁅h, g⁆ = ⁅h, g⁆ * g := hc.eq.symm
    calc g * (⁅h, g⁆ * g * h) * h = (g * ⁅h, g⁆) * g * h * h := by simp only [mul_assoc]
      _ = ⁅h, g⁆ * g ^ 2 * h ^ 2 := by rw [e]; simp only [pow_two, mul_assoc]
  · intro hZ g h
    have : ⁅h, g⁆ ∈ center G :=
      hZ (commutator_mem_commutator (mem_top h) (mem_top g))
    exact (mem_center_iff.mp this g).symm
  · intro Q _ π hπ g h
    have : ⁅h, g⁆ ∈ center G := hπ (by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
        mul_comm])
    exact ⟨this, (mem_center_iff.mp this g).symm⟩

/-- A finite group with a Sylow subgroup of prime order squared or less is commutative on it. -/
lemma sylow_comm_of_le_two {G : Type*} [Group G] {p n : ℕ} [Fact p.Prime] {P : Subgroup G}
    [Finite P] (hn : Nat.card P = p ^ n) (h : n ≤ 2) : IsMulCommutative P := by
  interval_cases n
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (by simpa using hn)).1
    exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  · have : IsCyclic P := isCyclic_of_prime_card (p := p) (by simpa using hn)
    exact ⟨⟨fun a b => (IsCyclic.commGroup (α := P)).mul_comm a b⟩⟩
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hn

lemma lower_bound {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (x y : G) (hx : x ∈ P) (hy : y ∈ P) (hG : ∃ g : G, g * x * g⁻¹ = y)
    (hN : ∀ u ∈ normalizer (P : Set G), u * x * u⁻¹ ≠ y) :
    24 ≤ Nat.card G ∧ (p ≠ 2 → 108 ≤ Nat.card G) := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hn3 : 3 ≤ n := by
    by_contra h
    have : IsMulCommutative (P : Subgroup G) := sylow_comm_of_le_two hn (by omega)
    obtain ⟨g, hg⟩ := hG
    obtain ⟨u, hu, e⟩ := P.conj_eq_normalizer_conj_of_mem x g⁻¹ hx (by rw [inv_inv, hg]; exact hy)
    refine hN u⁻¹ (inv_mem hu) ?_
    rw [inv_inv, ← e, inv_inv, hg]
  have h1 : Nat.card (Sylow p G) ≠ 1 := by
    intro h
    have hs : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h).1
    have : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
    obtain ⟨g, hg⟩ := hG
    refine hN g ?_ hg
    change g ∈ normalizer ((P : Subgroup G) : Set G)
    rw [normalizer_eq_top (H := (P : Subgroup G))]
    exact mem_top _
  have hmod := card_sylow_modEq_one p G
  have hpos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  have hge : p + 1 ≤ Nat.card (Sylow p G) := by
    have h2 : p ∣ Nat.card (Sylow p G) - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hdvd : Nat.card (Sylow p G) ∣ (P : Subgroup G).index := P.card_dvd_index
  have hidx : Nat.card (Sylow p G) ≤ (P : Subgroup G).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) hdvd
  have hcard : p ^ n * (P : Subgroup G).index = Nat.card G := by
    rw [← hn]; exact card_mul_index _
  have hp2 := hp.two_le
  have hpow : p ^ 3 ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn3
  have hbig : p ≠ 2 → 108 ≤ Nat.card G := by
    intro h
    have h3 : 3 ≤ p := by omega
    have : 27 ≤ p ^ n := le_trans (Nat.pow_le_pow_left h3 3) hpow
    calc 108 = 27 * 4 := by norm_num
      _ ≤ p ^ n * (P : Subgroup G).index := Nat.mul_le_mul this (by omega)
      _ = _ := hcard
  refine ⟨?_, hbig⟩
  by_cases h : p = 2
  · have hodd : ¬ 2 ∣ (P : Subgroup G).index := by
      subst h; exact P.not_dvd_index
    have : 3 ≤ (P : Subgroup G).index := by omega
    have h8 : 8 ≤ p ^ n := le_trans (Nat.pow_le_pow_left hp2 3) hpow
    calc 24 = 8 * 3 := by norm_num
      _ ≤ p ^ n * (P : Subgroup G).index := Nat.mul_le_mul h8 this
      _ = _ := hcard
  · exact le_trans (by norm_num) (hbig h)

abbrev S4 := Equiv.Perm (Fin 4)
def x4 : S4 := Equiv.swap 0 2 * Equiv.swap 1 3
def y4 : S4 := Equiv.swap 0 1 * Equiv.swap 2 3
def r4 : S4 := finRotate 4
def s4 : S4 := Equiv.swap 1 3

/-- x.grp.extensions.burnside-normal-complement.10.solution -/
theorem ex10 :
    (∃ P : Sylow 2 S4, (P : Subgroup S4) = closure {r4, s4} ∧ x4 ∈ P ∧ y4 ∈ P ∧
      (∃ g : S4, g * x4 * g⁻¹ = y4) ∧
      (∀ u ∈ normalizer (P : Set S4), u * x4 * u⁻¹ ≠ y4) ∧ Nat.card S4 = 24 ∧
      normalizer (P : Set S4) = (P : Subgroup S4) ∧ Nat.card (Sylow 2 S4) = 3 ∧
      x4 = r4 ^ 2 ∧ ∀ h ∈ (P : Subgroup S4), h * x4 = x4 * h) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) (x y : G),
      x ∈ P → y ∈ P → (∃ g : G, g * x * g⁻¹ = y) →
      (∀ u ∈ normalizer (P : Set G), u * x * u⁻¹ ≠ y) →
      24 ≤ Nat.card G ∧ (p ≠ 2 → 108 ≤ Nat.card G)) := by
  refine ⟨?_, fun G _ _ p _ P x y hx hy hG hN => lower_bound P x y hx hy hG hN⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set Q : Subgroup S4 := centralizer {x4} with hQ
  have mem : ∀ u : S4, u ∈ Q ↔ x4 * u = u * x4 := fun u => by
    rw [hQ, mem_centralizer_singleton_iff]; exact eq_comm
  have hcard : Nat.card Q = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card]
    decide
  have hS : Nat.card S4 = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hidx : Q.index = 3 := by
    have := Q.card_mul_index
    rw [hcard, hS] at this; omega
  have h2 : IsPGroup 2 Q := IsPGroup.of_card (n := 3) (by rw [hcard]; norm_num)
  let P : Sylow 2 S4 := h2.toSylow (by rw [hidx]; norm_num)
  have hP : (P : Subgroup S4) = Q := rfl
  have hcl : Q = closure {r4, s4} := by
    apply le_antisymm
    · intro u hu
      have key : ∀ u : S4, x4 * u = u * x4 → ∃ i : Fin 4, ∃ j : Fin 2,
          u = r4 ^ (i : ℕ) * s4 ^ (j : ℕ) := by decide
      obtain ⟨i, j, rfl⟩ := key u ((mem u).mp hu)
      exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)
    · rw [closure_le]
      rintro u (rfl | rfl)
      · exact (mem _).mpr (by decide)
      · exact (mem _).mpr (by decide)
  have hx : x4 ∈ Q := (mem _).mpr rfl
  have hy : y4 ∈ Q := (mem _).mpr (by decide)
  have hNQ : normalizer (P : Set S4) = (P : Subgroup S4) := by
    refine le_antisymm (fun u hu => ?_) le_normalizer
    have hu' : ∀ h : S4, x4 * h = h * x4 ↔ x4 * (u * h * u⁻¹) = (u * h * u⁻¹) * x4 := by
      intro h
      change u ∈ normalizer (Q : Set S4) at hu
      have := mem_normalizer_iff.mp hu h
      rwa [mem, mem] at this
    have key : ∀ u : S4, (∀ h : S4, x4 * h = h * x4 ↔
        x4 * (u * h * u⁻¹) = (u * h * u⁻¹) * x4) → x4 * u = u * x4 := by
      decide +kernel
    exact (mem u).mpr (key u hu')
  have h3 : Nat.card (Sylow 2 S4) = 3 := by
    rw [P.card_eq_index_normalizer, hNQ, hP, hidx]
  refine ⟨P, hP.trans hcl, hx, hy, by decide, ?_, hS, hNQ, h3, by decide,
    fun h hh => ((mem h).mp hh).symm⟩
  intro u hu
  have hu' : ∀ h : S4, x4 * h = h * x4 ↔ x4 * (u * h * u⁻¹) = (u * h * u⁻¹) * x4 := by
    intro h
    change u ∈ normalizer (Q : Set S4) at hu
    have := mem_normalizer_iff.mp hu h
    change h ∈ Q ↔ u * h * u⁻¹ ∈ Q at this
    rwa [mem, mem] at this
  have key : ∀ u : S4, (∀ h : S4, x4 * h = h * x4 ↔
      x4 * (u * h * u⁻¹) = (u * h * u⁻¹) * x4) → u * x4 * u⁻¹ ≠ y4 := by
    decide +kernel
  exact key u hu'

/-- Part (a) of Exercise 11, for any finite group. -/
lemma center_inf_commutator_le {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) : center G ⊓ commutator G ⊓ (P : Subgroup G) ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
  intro z hz
  obtain ⟨⟨hzc, hzd⟩, hzP⟩ := hz
  have key : ∀ (k : ℕ) (g₀ : G), g₀⁻¹ * z ^ k * g₀ ∈ (P : Subgroup G) →
      g₀⁻¹ * z ^ k * g₀ = z ^ k := by
    intro k g₀ _
    have := mem_center_iff.mp (pow_mem hzc k) g₀⁻¹
    rw [this, inv_mul_cancel_right]
  have hV := MonoidHom.transfer_eq_pow (Group.Abelianization.of : (P : Subgroup G) →* _) z key
  have h1 : MonoidHom.transfer (Group.Abelianization.of : (P : Subgroup G) →* _) z = 1 :=
    Group.Abelianization.commutator_le_ker _ hzd
  rw [h1] at hV
  have h2 : (⟨z ^ (P : Subgroup G).index, MonoidHom.transfer_eq_pow_aux z key⟩ : (P : Subgroup G))
      ∈ commutator (P : Subgroup G) := by
    rw [← Group.Abelianization.ker_of]
    exact hV.symm
  have h3 : z ^ (P : Subgroup G).index ∈ ⁅(P : Subgroup G), (P : Subgroup G)⁆ := by
    rw [← map_subtype_commutator]
    exact ⟨_, h2, rfl⟩
  have hco : ((P : Subgroup G).index).Coprime (orderOf z) := by
    obtain ⟨k, hk⟩ := P.isPGroup ⟨z, hzP⟩
    have : orderOf z ∣ p ^ k := by
      apply orderOf_dvd_of_pow_eq_one
      exact congrArg Subtype.val hk
    exact Nat.Coprime.coprime_dvd_right this
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr P.not_dvd_index).symm.pow_right k)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hco
  rw [← hm]
  exact pow_mem h3 m

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
def mI : SL := ⟨!![2, 0; 0, 2], by decide⟩
def qi : SL := ⟨!![0, 2; 1, 0], by decide⟩
def qj : SL := ⟨!![1, 1; 1, 2], by decide⟩

def Q8 : Subgroup SL where
  carrier := {g | g ^ 4 = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have : ∀ a b : SL, a ^ 4 = 1 → b ^ 4 = 1 → (a * b) ^ 4 = 1 := by decide +kernel
    exact this a b ha hb
  inv_mem' {a} ha := by
    change a⁻¹ ^ 4 = 1
    rw [inv_pow, show a ^ 4 = 1 from ha, inv_one]

instance : DecidablePred (· ∈ Q8) := fun g => inferInstanceAs (Decidable (g ^ 4 = 1))

def qf : QuaternionGroup 2 → SL
  | .a k => qi ^ (ZMod.val (n := 4) k)
  | .xa k => qj * qi ^ (ZMod.val (n := 4) k)

lemma sl_facts : Fintype.card SL = 24 ∧ mI ≠ 1 ∧ mI ^ 2 = 1 ∧ (mI : Matrix (Fin 2) (Fin 2) (ZMod 3)) = -1 := by
  decide +kernel

lemma Q8_card : Nat.card Q8 = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma Q8_iso : Nonempty (QuaternionGroup 2 ≃* Q8) := by
  have hm : ∀ a b : QuaternionGroup 2, qf (a * b) = qf a * qf b := by decide +kernel
  have hq : ∀ a : QuaternionGroup 2, qf a ∈ Q8 := by decide +kernel
  have hinj : ∀ a b : QuaternionGroup 2, qf a = qf b → a = b := by decide +kernel
  have hsurj : ∀ g : SL, g ∈ Q8 → ∃ a, qf a = g := by decide +kernel
  let f : QuaternionGroup 2 →* Q8 :=
    MonoidHom.mk' (fun a => ⟨qf a, hq a⟩) (fun a b => Subtype.ext (hm a b))
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro a b h
    exact hinj a b (congrArg Subtype.val h)
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := hsurj g hg
    exact ⟨a, Subtype.ext ha⟩

lemma sl_example :
    Nat.card SL = 24 ∧ (∀ g : SL, g ∈ center SL ↔ g = 1 ∨ g = mI) ∧ orderOf mI = 2 ∧
    (mI : Matrix (Fin 2) (Fin 2) (ZMod 3)) = -1 ∧
    ∃ Q : Sylow 2 SL, (Q : Subgroup SL).Normal ∧ Nat.card (Q : Subgroup SL) = 8 ∧
      Nonempty (QuaternionGroup 2 ≃* (Q : Subgroup SL)) ∧ commutator SL = (Q : Subgroup SL) ∧
      (∀ g : SL, g ∈ ⁅(Q : Subgroup SL), (Q : Subgroup SL)⁆ ↔ g = 1 ∨ g = mI) ∧
      ¬ IsMulCommutative (Q : Subgroup SL) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hc, hne, hsq, hm⟩ := sl_facts
  have hS : Nat.card SL = 24 := by rw [Nat.card_eq_fintype_card, hc]
  have hidx : Q8.index = 3 := by
    have := Q8.card_mul_index
    rw [Q8_card, hS] at this; omega
  have hpg : IsPGroup 2 Q8 := IsPGroup.of_card (n := 3) (by rw [Q8_card]; norm_num)
  have hnorm : Q8.Normal := ⟨fun a ha g => by
    have key : ∀ a g : SL, a ^ 4 = 1 → (g * a * g⁻¹) ^ 4 = 1 := by decide +kernel
    exact key a g ha⟩
  have hcomm : commutator SL = Q8 := by
    apply le_antisymm
    · rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      have key : ∀ a b : SL, ⁅a, b⁆ ^ 4 = 1 := by decide +kernel
      exact key a b
    · intro q hq
      have key : ∀ q : SL, q ^ 4 = 1 → ∃ a b : SL, q = ⁅a, b⁆ := by decide +kernel
      obtain ⟨a, b, rfl⟩ := key q hq
      exact commutator_mem_commutator (mem_top a) (mem_top b)
  have hij : mI = ⁅qi, qj⁆ := by decide +kernel
  have hqi : qi ∈ Q8 := by change qi ^ 4 = 1; decide +kernel
  have hqj : qj ∈ Q8 := by change qj ^ 4 = 1; decide +kernel
  have hQQ : ∀ g : SL, g ∈ ⁅Q8, Q8⁆ ↔ g = 1 ∨ g = mI := by
    intro g
    constructor
    · intro hg
      let Z : Subgroup SL := zpowers mI
      have hZ : ∀ g : SL, g ∈ Z → g = 1 ∨ g = mI := by
        intro g hg
        obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
        have ho : orderOf mI = 2 := orderOf_eq_prime hsq hne
        rw [← zpow_mod_orderOf, ho]
        rcases Int.emod_two_eq_zero_or_one k with h | h
        · left; simp [h]
        · right; simp [h]
      apply hZ
      refine (commutator_le.mpr ?_ : ⁅Q8, Q8⁆ ≤ Z) hg
      intro a ha b hb
      have key : ∀ a b : SL, a ^ 4 = 1 → b ^ 4 = 1 → ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = mI := by
        decide +kernel
      rcases key a b ha hb with h | h
      · rw [h]; exact one_mem _
      · rw [h]; exact mem_zpowers _
    · rintro (rfl | rfl)
      · exact one_mem _
      · rw [hij]; exact commutator_mem_commutator hqi hqj
  refine ⟨hS, ?_, orderOf_eq_prime hsq hne, hm, hpg.toSylow (by rw [hidx]; norm_num), hnorm,
    Q8_card, Q8_iso, hcomm, hQQ, ?_⟩
  · intro g
    rw [mem_center_iff]
    have key : ∀ g : SL, (∀ h : SL, h * g = g * h) ↔ g = 1 ∨ g = mI := by decide +kernel
    exact key g
  · intro h
    change IsMulCommutative Q8 at h
    have e : qi * qj = qj * qi :=
      congrArg Subtype.val (h.is_comm.comm (⟨qi, hqi⟩ : Q8) ⟨qj, hqj⟩)
    have ne : qi * qj ≠ qj * qi := by decide +kernel
    exact ne e

/-- x.grp.extensions.burnside-normal-complement.11.solution -/
theorem ex11 :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      center G ⊓ commutator G ⊓ (P : Subgroup G) ≤ ⁅(P : Subgroup G), (P : Subgroup G)⁆) ∧
    (∀ (G : Type*) [Group G] [Finite G], (∀ P : Sylow 2 G, IsMulCommutative (P : Subgroup G)) →
      ∀ z ∈ center G, orderOf z = 2 → z ∉ commutator G) ∧
    (Nat.card SL = 24 ∧ (∀ g : SL, g ∈ center SL ↔ g = 1 ∨ g = mI) ∧ orderOf mI = 2 ∧
      (mI : Matrix (Fin 2) (Fin 2) (ZMod 3)) = -1 ∧ mI ∈ commutator SL ∧
      ∃ Q : Sylow 2 SL, (Q : Subgroup SL).Normal ∧ Nat.card (Q : Subgroup SL) = 8 ∧
        Nonempty (QuaternionGroup 2 ≃* (Q : Subgroup SL)) ∧ commutator SL = (Q : Subgroup SL) ∧
        (∀ g : SL, g ∈ ⁅(Q : Subgroup SL), (Q : Subgroup SL)⁆ ↔ g = 1 ∨ g = mI) ∧
        ¬ IsMulCommutative (Q : Subgroup SL)) := by
  refine ⟨fun G _ _ p _ P => center_inf_commutator_le P, ?_, ?_⟩
  · intro G _ _ hab z hz ho hd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : IsPGroup 2 (zpowers z) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ho]; norm_num)
    obtain ⟨P, hP⟩ := h2.exists_le_sylow
    have hPab := hab P
    have := center_inf_commutator_le P ⟨⟨hz, hd⟩, hP (mem_zpowers z)⟩
    have hbot : ⁅(P : Subgroup G), (P : Subgroup G)⁆ = ⊥ := by
      rw [eq_bot_iff, commutator_le]
      intro a ha b hb
      rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Subtype.val (hPab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    rw [hbot, mem_bot] at this
    rw [this, orderOf_one] at ho
    omega
  · obtain ⟨h1, h2, h3, h4, Q, h5, h6, h7, h8, h9, h10⟩ := sl_example
    refine ⟨h1, h2, h3, h4, ?_, Q, h5, h6, h7, h8, h9, h10⟩
    rw [h8]
    exact commutator_le_self _ ((h9 mI).mpr (Or.inr rfl))

/-- A normal `p`-complement. -/
def HasNPC (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∃ K : Subgroup G, K.Normal ∧ ¬ p ∣ Nat.card K ∧ ∃ n, K.index = p ^ n

lemma npc_of_nilpotent {G : Type*} [Group G] [Finite G] (hG : Group.IsNilpotent G)
    (p : ℕ) [hp : Fact p.Prime] : HasNPC G p := by
  by_cases hdvd : p ∣ Nat.card G
  swap
  · exact ⟨⊤, inferInstance, by rwa [card_top], 0, by simp⟩
  have hmem : p ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp.out, hdvd, Nat.card_pos.ne'⟩
  have tfae := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 5
  obtain ⟨e⟩ := tfae.mp hG
  have hnorm : ∀ (q : ℕ) [Fact q.Prime] (P : Sylow q G), (P : Subgroup G).Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 4).mp hG
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have huni : Unique (Sylow p G) := Sylow.unique_of_normal P (hnorm p P)
  let ev : (∀ q : (Nat.card G).primeFactors, ∀ Q : Sylow (q : ℕ) G, (Q : Subgroup G)) →*
      (P : Subgroup G) :=
    (Pi.evalMonoidHom (fun Q : Sylow p G => ((Q : Subgroup G))) P).comp
      (Pi.evalMonoidHom (fun q : (Nat.card G).primeFactors =>
        ∀ Q : Sylow (q : ℕ) G, (Q : Subgroup G)) ⟨p, hmem⟩)
  have hev : Function.Surjective ev := by
    classical
    intro a
    have hsub : Subsingleton (Sylow p G) := inferInstance
    refine ⟨Pi.mulSingle (M := fun q : (Nat.card G).primeFactors =>
      ∀ Q : Sylow (q : ℕ) G, (Q : Subgroup G)) ⟨p, hmem⟩
      (Pi.mulSingle (M := fun Q : Sylow p G => (Q : Subgroup G)) P a), ?_⟩
    change (Pi.mulSingle (M := fun q : (Nat.card G).primeFactors =>
      ∀ Q : Sylow (q : ℕ) G, (Q : Subgroup G)) ⟨p, hmem⟩
      (Pi.mulSingle (M := fun Q : Sylow p G => (Q : Subgroup G)) P a)) ⟨p, hmem⟩ P = a
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  let f : G →* (P : Subgroup G) := ev.comp e.symm.toMonoidHom
  have hf : Function.Surjective f := hev.comp e.symm.surjective
  have hidx : f.ker.index = Nat.card (P : Subgroup G) := by
    rw [index_ker, MonoidHom.range_eq_top.mpr hf, card_top]
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup
  refine ⟨f.ker, inferInstance, ?_, n, hidx.trans hn⟩
  have h1 : Nat.card f.ker = (P : Subgroup G).index := by
    have a := f.ker.card_mul_index
    have b := (P : Subgroup G).card_mul_index
    rw [hidx, mul_comm] at a
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (a.trans b.symm)
  rw [h1]
  exact P.not_dvd_index

lemma nilpotent_of_npc {G : Type*} [Group G] [Finite G]
    (h : ∀ p : ℕ, p.Prime → HasNPC G p) : Group.IsNilpotent G := by
  apply ((Group.isNilpotent_of_finite_tfae (G := G)).out 4 1).mp
  intro p hp P
  classical
  let K : ℕ → Subgroup G := fun q => if hq : q.Prime then (h q hq).choose else ⊤
  let M : Subgroup G := ⨅ q ∈ (Nat.card G).primeFactors.erase p, K q
  have hK : ∀ q ∈ (Nat.card G).primeFactors.erase p, (K q).Normal ∧ ¬ q ∣ Nat.card (K q) ∧
      ∃ n, (K q).index = q ^ n := by
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have e : K q = (h q hq').choose := dite_eq_left hq'
    rw [e]
    exact (h q hq').choose_spec
  have hMn : M.Normal := by
    refine ⟨fun a ha g => ?_⟩
    simp only [M, mem_iInf] at ha ⊢
    intro q hq
    exact (hK q hq).1.conj_mem a (ha q hq) g
  have hPM : (P : Subgroup G) ≤ M := by
    refine le_iInf₂ fun q hq => ?_
    intro a ha
    obtain ⟨hn, _, n, hi⟩ := hK q hq
    have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    obtain ⟨k, hk⟩ := P.isPGroup ⟨a, ha⟩
    have hk' : a ^ p ^ k = 1 := congrArg Subtype.val hk
    have h1 : orderOf (QuotientGroup.mk' (K q) a) ∣ p ^ k :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hk', map_one])
    have h2 : orderOf (QuotientGroup.mk' (K q) a) ∣ q ^ n := by
      have := _root_.orderOf_dvd_natCard (QuotientGroup.mk' (K q) a)
      rwa [← index_eq_card, hi] at this
    have hco : (p ^ k).Coprime (q ^ n) :=
      Nat.Coprime.pow k n ((Nat.coprime_primes hp.out hq').mpr hqp.symm)
    have : orderOf (QuotientGroup.mk' (K q) a) = 1 := Nat.eq_one_of_dvd_coprimes hco h1 h2
    rw [orderOf_eq_one_iff] at this
    exact (QuotientGroup.eq_one_iff a).mp this
  have hMp : IsPGroup p M := by
    have hcard : Nat.card M = p ^ (Nat.card M).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
      intro q hq hqM
      by_contra hqp
      have hqG : q ∈ (Nat.card G).primeFactors.erase p :=
        Finset.mem_erase.mpr ⟨hqp, Nat.mem_primeFactors.mpr
          ⟨hq, hqM.trans (card_subgroup_dvd_card M), Nat.card_pos.ne'⟩⟩
      exact (hK q hqG).2.1 (hqM.trans (card_dvd_of_le (iInf₂_le q hqG)))
    exact IsPGroup.of_card hcard
  have := P.maximal_isPGroup.eq_of_le hMp hPM
  rw [this]
  exact hMn

/-- x.grp.extensions.burnside-normal-complement.12.solution -/
theorem ex12 (G : Type*) [Group G] [Finite G] :
    (∀ p : ℕ, p.Prime → ∃ K : Subgroup G, K.Normal ∧ ¬ p ∣ Nat.card K ∧ ∃ n, K.index = p ^ n) ↔
      Group.IsNilpotent G :=
  ⟨fun h => nilpotent_of_npc h, fun h p hp => by
    have : Fact p.Prime := ⟨hp⟩
    exact npc_of_nilpotent h p⟩

lemma not_both {G : Type*} [Group G]
    (h : ∃ K : Subgroup G, K.Normal ∧ Odd (Nat.card K) ∧
      ∃ _ : K.Normal, Nonempty (G ⧸ K ≃* Multiplicative (ZMod 2 × ZMod 2))) :
    ∃ H : Subgroup G, H.index = 2 := by
  obtain ⟨K, _, _, hn, ⟨e⟩⟩ := h
  let f : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod 2) (ZMod 2))
  let g : G →* Multiplicative (ZMod 2) := f.comp (e.toMonoidHom.comp (QuotientGroup.mk' K))
  have hg : Function.Surjective g := by
    have hf : Function.Surjective f := fun a =>
      ⟨Multiplicative.ofAdd (a.toAdd, 0), rfl⟩
    exact hf.comp (e.surjective.comp (QuotientGroup.mk'_surjective K))
  refine ⟨g.ker, ?_⟩
  rw [index_ker, MonoidHom.range_eq_top.mpr hg, card_top]
  simp

lemma klein_alternative {G : Type*} [Group G] [Finite G] (P : Sylow 2 G)
    (hP : IsKleinFour (P : Subgroup G)) :
    (∃ K : Subgroup G, K.Normal ∧ Odd (Nat.card K) ∧
      ∃ _ : K.Normal, Nonempty (G ⧸ K ≃* Multiplicative (ZMod 2 × ZMod 2))) ∨
    ¬ ∃ H : Subgroup G, H.index = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : Nat.card (P : Subgroup G) = 4 := hP.card_four
  have hab : ∀ a b : (P : Subgroup G), a * b = b * a := fun a b => by
    have hc : IsMulCommutative (P : Subgroup G) :=
      sylow_comm_of_le_two (p := 2) (n := 2) h4 le_rfl
    exact hc.is_comm.comm a b
  have hsq : ∀ a : (P : Subgroup G), a * a = 1 := fun a => IsKleinFour.mul_self a
  have hPodd : Odd (P : Subgroup G).index :=
    Nat.odd_iff.mpr (by have := P.not_dvd_index; omega)
  by_cases hN : normalizer (P : Set G) ≤ centralizer (P : Set G)
  · left
    let f := MonoidHom.transferSylow P hN
    have hc : IsComplement' f.ker (P : Subgroup G) :=
      MonoidHom.ker_transferSylow_isComplement' P hN
    have hK : Nat.card f.ker = (P : Subgroup G).index := hc.index_eq_card.symm
    let e : G ⧸ f.ker ≃* (P : Subgroup G) := hc.symm.QuotientMulEquiv
    have : IsKleinFour (P : Subgroup G) := hP
    obtain ⟨e2⟩ : Nonempty ((P : Subgroup G) ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
      IsKleinFour.nonempty_mulEquiv
    exact ⟨f.ker, inferInstance, hK ▸ hPodd, inferInstance, ⟨e.trans e2⟩⟩
  · right
    rintro ⟨H, hH⟩
    obtain ⟨u, hu, huc⟩ := not_le_iff_exists_mem_notMem.mp hN
    have hmem : ∀ a ∈ (P : Subgroup G), u * a * u⁻¹ ∈ (P : Subgroup G) := fun a ha =>
      (mem_normalizer_iff.mp hu a).mp ha
    let α : ↥(P : Subgroup G) → ↥(P : Subgroup G) := fun a => ⟨u * a * u⁻¹, hmem a a.2⟩
    have αmul : ∀ a b : (P : Subgroup G), α (a * b) = α a * α b := fun a b => by
      apply Subtype.ext; simp [α, mul_assoc]
    have αinj : Function.Injective α := fun a b h => by
      apply Subtype.ext
      have := congrArg Subtype.val h
      simpa [α] using this
    -- some odd power of `u` lies in `P`
    have hodd : ∃ m : ℕ, Odd m ∧ u ^ m ∈ (P : Subgroup G) := by
      let N := normalizer (P : Set G)
      have : ((P : Subgroup G).subgroupOf N).Normal := normal_in_normalizer
      refine ⟨((P : Subgroup G).subgroupOf N).index, ?_, ?_⟩
      · exact Odd.of_dvd_nat hPodd (relIndex_dvd_index_of_le le_normalizer)
      · have := ((P : Subgroup G).subgroupOf N).pow_index_mem ⟨u, hu⟩
        simpa [mem_subgroupOf] using this
    obtain ⟨m, hm, hum⟩ := hodd
    have hiter : ∀ (k : ℕ) (a : (P : Subgroup G)), ((α^[k] a : (P : Subgroup G)) : G) =
        u ^ k * a * (u ^ k)⁻¹ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro a
        rw [Function.iterate_succ_apply']
        change u * (α^[k] a : G) * u⁻¹ = _
        rw [ih, pow_succ']; group
    have hαm : ∀ a, α^[m] a = a := by
      intro a
      apply Subtype.ext
      rw [hiter]
      have := congrArg Subtype.val (hab ⟨u ^ m, hum⟩ a)
      change u ^ m * (a : G) = a * u ^ m at this
      rw [this, mul_inv_cancel_right]
    have hfix : ∀ a, α a = a → a = 1 := by
      intro a ha
      by_contra ha1
      apply huc
      rw [mem_centralizer_iff]
      suffices hid : ∀ b, α b = b by
        intro g hg
        have := congrArg Subtype.val (hid ⟨g, hg⟩)
        change u * g * u⁻¹ = g at this
        conv_lhs => rw [← this]
        group
      intro b
      have α1 : α 1 = 1 := by apply Subtype.ext; simp [α]
      by_cases hb1 : b = 1
      · rw [hb1, α1]
      by_cases hba : b = a
      · rw [hba, ha]
      have hαb1 : α b ≠ 1 := fun h => hb1 (αinj (h.trans α1.symm))
      have hαba : α b ≠ a := fun h => hba (αinj (h.trans ha.symm))
      have hfour : ∀ c : (P : Subgroup G), c = 1 ∨ c = a ∨ c = b ∨ c = a * b := by
        intro c
        classical
        have : Fintype (P : Subgroup G) := Fintype.ofFinite _
        have hc : c ∈ ({a * b, a, b, 1} : Finset (P : Subgroup G)) := by
          have h := IsKleinFour.eq_finset_univ (G := (P : Subgroup G)) (x := a) (y := b)
            ha1 hb1 (Ne.symm hba)
          rw [h]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        tauto
      rcases hfour (α b) with h | h | h | h
      · exact absurd h hαb1
      · exact absurd h hαba
      · exact h
      · -- `α` has order two on `b`, which contradicts that `m` is odd
        exfalso
        have h2 : α (α b) = b := by
          rw [h, αmul, ha, h, ← mul_assoc, hsq, one_mul]
        have h2' : α^[2] b = b := h2
        obtain ⟨k, hk⟩ := hm
        have : α^[m] b = α b := by
          rw [hk, add_comm, Function.iterate_add_apply, Function.iterate_mul,
            Function.iterate_fixed h2', Function.iterate_one]
        rw [hαm] at this
        rw [← this] at h
        have : a = 1 := by
          have := congrArg (· * b⁻¹) h
          simpa using this.symm
        exact ha1 this
    let f : ↥(P : Subgroup G) → ↥(P : Subgroup G) := fun a => a * α a
    have finj : Function.Injective f := by
      intro a b h
      have h1 : f (a * b) = 1 := by
        have : f (a * b) = f a * f b := by
          simp only [f, αmul]
          rw [mul_assoc, mul_assoc, ← mul_assoc b, hab b (α a), mul_assoc]
        rw [this, h, hsq]
      have h2 : α (a * b) = a * b := by
        have := eq_inv_of_mul_eq_one_right h1
        rw [this, inv_eq_of_mul_eq_one_right (hsq (a * b))]
      have h3 := hfix _ h2
      have := congrArg (· * b) h3
      simpa [mul_assoc, hsq] using this
    have fsurj := Finite.injective_iff_surjective.mp finj
    have hHn : H.Normal := normal_of_index_eq_two hH
    have hGH : commutator G ≤ H := by
      have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card (p := 2) (by rw [← index_eq_card, hH])
      let _ : CommGroup (G ⧸ H) := IsCyclic.commGroup
      have := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' H)
      rwa [QuotientGroup.ker_mk'] at this
    have hPH : (P : Subgroup G) ≤ H := by
      intro x hx
      obtain ⟨a, ha⟩ := fsurj ⟨x, hx⟩
      apply hGH
      have hainv : (a : G)⁻¹ = a :=
        inv_eq_of_mul_eq_one_right (congrArg Subtype.val (hsq a))
      have hαinv : (u * (a : G) * u⁻¹)⁻¹ = u * a * u⁻¹ :=
        inv_eq_of_mul_eq_one_right (congrArg Subtype.val (hsq (α a)))
      have : x = ⁅(a : G), u⁆ := by
        have e : (a : G) * (u * a * u⁻¹) = x := congrArg Subtype.val ha
        rw [← e, commutatorElement_def, hainv]
        simp [mul_assoc]
      rw [this]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    have h1 : 4 ∣ Nat.card H := h4 ▸ card_dvd_of_le hPH
    have h2 := H.card_mul_index
    have h3 := (P : Subgroup G).card_mul_index
    rw [hH] at h2
    rw [h4] at h3
    have := Nat.odd_iff.mp hPodd
    omega

/-- A Klein Sylow `2`-subgroup, from the order and the absence of elements of order four. -/
lemma sylow_klein {G : Type*} [Group G] [Finite G] (m : ℕ) (hm : Odd m)
    (hc : Nat.card G = 4 * m) (h : ∀ g : G, g ^ 4 = 1 → g ^ 2 = 1) (P : Sylow 2 G) :
    IsKleinFour (P : Subgroup G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : Nat.card (P : Subgroup G) = 4 := by
    rw [P.card_eq_multiplicity, hc, Nat.factorization_mul (by norm_num) hm.pos.ne']
    have h1 : (4 : ℕ).factorization 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow]
      simp
    have h2 : m.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp hm; omega)
    rw [add_apply, h1, h2]; norm_num
  have hsq : ∀ a : (P : Subgroup G), a ^ 2 = 1 := by
    intro a
    have : a ^ 4 = 1 := by rw [← h4]; exact pow_card_eq_one'
    have := h a (by simpa using congrArg Subtype.val this)
    exact Subtype.ext (by simpa using this)
  refine { card_four := h4, exponent_two := ?_ }
  have h1 : Monoid.exponent (P : Subgroup G) ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
  have : Nontrivial (P : Subgroup G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have h2 : Monoid.exponent (P : Subgroup G) ≠ 1 := fun h =>
    not_subsingleton (P : Subgroup G) (Monoid.exp_eq_one_iff.mp h)
  exact ((Nat.dvd_prime Nat.prime_two).mp h1).resolve_left h2

abbrev A5 := alternatingGroup (Fin 5)
abbrev A4 := alternatingGroup (Fin 4)

lemma card_A4 : Nat.card A4 = 12 := by
  rw [nat_card_alternatingGroup]; simp [Nat.factorial]

lemma card_A5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup]; simp [Nat.factorial]

lemma A4_klein (P : Sylow 2 A4) : IsKleinFour (P : Subgroup A4) := by
  refine sylow_klein 3 (by decide) (by rw [card_A4]) ?_ P
  decide +kernel

lemma A5_klein (P : Sylow 2 A5) : IsKleinFour (P : Subgroup A5) := by
  refine sylow_klein 15 (by decide) (by rw [card_A5]) ?_ P
  decide +kernel

lemma A4_no_index_two : ¬ ∃ H : Subgroup A4, H.index = 2 := by
  rintro ⟨H, hH⟩
  have key : ∀ g : A4, ∃ a b : A4, g = a ^ 2 * b ^ 2 := by decide +kernel
  have : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, b, rfl⟩ := key g
    exact mul_mem (sq_mem_of_index_two hH a) (sq_mem_of_index_two hH b)
  rw [this, index_top] at hH
  omega

lemma A5_no_index_two : ¬ ∃ H : Subgroup A5, H.index = 2 := by
  rintro ⟨H, hH⟩
  have hs : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
  rcases (normal_of_index_eq_two hH).eq_bot_or_eq_top with h | h
  · rw [h, index_bot, card_A5] at hH; omega
  · rw [h, index_top] at hH; omega

lemma A4_index (P : Sylow 2 A4) :
    (centralizer (P : Set A4)).relIndex (normalizer (P : Set A4)) = 3 := by
  have h4 : Nat.card (P : Subgroup A4) = 4 := (A4_klein P).card_four
  have hsq : ∀ g ∈ (P : Subgroup A4), g ^ 2 = 1 := by
    intro g hg
    have : IsKleinFour (P : Subgroup A4) := A4_klein P
    have := IsKleinFour.mul_self (⟨g, hg⟩ : (P : Subgroup A4))
    rw [pow_two]
    exact congrArg Subtype.val this
  have h2 : Nat.card {g : A4 // g ^ 2 = 1} = 4 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have mem : ∀ g : A4, g ∈ (P : Subgroup A4) ↔ g ^ 2 = 1 := by
    intro g
    refine ⟨hsq g, fun hg => ?_⟩
    have hinj : Function.Injective (fun a : (P : Subgroup A4) =>
        (⟨a.1, hsq a.1 a.2⟩ : {g : A4 // g ^ 2 = 1})) := fun a b h =>
      Subtype.ext (congrArg (fun z : {g : A4 // g ^ 2 = 1} => z.1) h)
    have hbij := (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, h4.trans h2.symm⟩
    obtain ⟨a, ha⟩ := hbij.2 ⟨g, hg⟩
    have : a.1 = g := congrArg Subtype.val ha
    exact this ▸ a.2
  have hn : (P : Subgroup A4).Normal := ⟨fun a ha g => by
    rw [mem] at ha ⊢
    rw [conj_pow, ha, mul_one, mul_inv_cancel]⟩
  have hN : normalizer (P : Set A4) = ⊤ := by
    change normalizer ((P : Subgroup A4) : Set A4) = ⊤
    exact normalizer_eq_top (H := (P : Subgroup A4))
  have hC : centralizer (P : Set A4) = (P : Subgroup A4) := by
    ext g
    rw [mem_centralizer_iff, mem]
    have key : ∀ g : A4, (∀ h : A4, h ^ 2 = 1 → h * g = g * h) ↔ g ^ 2 = 1 := by
      decide +kernel
    rw [← key g]
    exact forall_congr' fun h => imp_congr_left (mem h)
  rw [hN, hC, relIndex_top_right]
  have := (P : Subgroup A4).card_mul_index
  rw [h4, card_A4] at this
  omega

abbrev D6 := DihedralGroup 6

lemma D6_example :
    (∀ P : Sylow 2 D6, IsKleinFour (P : Subgroup D6)) ∧
    ∃ _ : (zpowers (DihedralGroup.r 2 : D6)).Normal,
      Odd (Nat.card (zpowers (DihedralGroup.r 2 : D6))) ∧
      Nonempty (D6 ⧸ zpowers (DihedralGroup.r 2 : D6) ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have hc : Nat.card D6 = 4 * 3 := by
    rw [DihedralGroup.nat_card]
  refine ⟨fun P => sylow_klein 3 (by decide) hc (by decide +kernel) P, ?_⟩
  set K := zpowers (DihedralGroup.r 2 : D6) with hK
  have ho : orderOf (DihedralGroup.r 2 : D6) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hmem : ∀ g : D6, g = 1 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.r 4 → g ∈ K := by
    rintro g (rfl | rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
    · have : (DihedralGroup.r 4 : D6) = DihedralGroup.r 2 ^ 2 := by decide
      rw [this]; exact pow_mem (mem_zpowers _) 2
  have hmem' : ∀ g ∈ K, g = 1 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.r 4 := by
    intro g hg
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
    have h0 : (0 : ℤ) ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
    have h1 : k % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
    rw [← zpow_mod_orderOf, ho]
    push_cast
    interval_cases h : k % 3
    · left; simp
    · right; left; simp
    · right; right; rw [zpow_ofNat]; decide
  have hn : K.Normal := ⟨fun a ha g => by
    apply hmem
    have key : ∀ a g : D6, a = 1 ∨ a = DihedralGroup.r 2 ∨ a = DihedralGroup.r 4 →
        g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = DihedralGroup.r 2 ∨ g * a * g⁻¹ = DihedralGroup.r 4 := by
      decide +kernel
    exact key a g (hmem' a ha)⟩
  have hcK : Nat.card K = 3 := by rw [hK, Nat.card_zpowers, ho]
  refine ⟨hn, by rw [hcK]; decide, ?_⟩
  have hq : Nat.card (D6 ⧸ K) = 4 := by
    have := K.card_eq_card_quotient_mul_card_subgroup
    rw [hcK, hc] at this
    exact (Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 3) this).symm
  have hsq : ∀ q : D6 ⧸ K, q ^ 2 = 1 := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply hmem
    have key : ∀ g : D6, g ^ 2 = 1 ∨ g ^ 2 = DihedralGroup.r 2 ∨ g ^ 2 = DihedralGroup.r 4 := by
      decide +kernel
    exact key g
  have : IsKleinFour (D6 ⧸ K) := by
    refine { card_four := hq, exponent_two := ?_ }
    have h1 : Monoid.exponent (D6 ⧸ K) ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
    have : Nontrivial (D6 ⧸ K) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have h2 : Monoid.exponent (D6 ⧸ K) ≠ 1 := fun h =>
      not_subsingleton (D6 ⧸ K) (Monoid.exp_eq_one_iff.mp h)
    exact ((Nat.dvd_prime Nat.prime_two).mp h1).resolve_left h2
  exact IsKleinFour.nonempty_mulEquiv

abbrev C26 := Multiplicative (ZMod 2 × ZMod 6)

lemma C26_example :
    (∀ P : Sylow 2 C26, IsKleinFour (P : Subgroup C26)) ∧
    ∃ K : Subgroup C26, K.Normal ∧ Odd (Nat.card K) ∧
      ∃ _ : K.Normal, Nonempty (C26 ⧸ K ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have hc : Nat.card C26 = 4 * 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hk : ∀ P : Sylow 2 C26, IsKleinFour (P : Subgroup C26) := fun P =>
    sylow_klein 3 (by decide) hc (by decide +kernel) P
  refine ⟨hk, ?_⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 C26) := inferInstance
  rcases klein_alternative P (hk P) with h | h
  · exact h
  · refine absurd ?_ h
    let g : C26 →* Multiplicative (ZMod 2) :=
      AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod 2) (ZMod 6))
    have hg : Function.Surjective g := fun a => ⟨Multiplicative.ofAdd (a.toAdd, 0), rfl⟩
    refine ⟨g.ker, ?_⟩
    rw [index_ker, MonoidHom.range_eq_top.mpr hg, card_top]
    simp

/-- x.grp.extensions.burnside-normal-complement.13.solution -/
theorem ex13 :
    (∀ (G : Type*) [Group G] [Finite G], (∀ P : Sylow 2 G, IsKleinFour (P : Subgroup G)) →
      Xor (∃ K : Subgroup G, K.Normal ∧ Odd (Nat.card K) ∧
          ∃ _ : K.Normal, Nonempty (G ⧸ K ≃* Multiplicative (ZMod 2 × ZMod 2)))
        (¬ ∃ H : Subgroup G, H.index = 2)) ∧
    ((∀ P : Sylow 2 D6, IsKleinFour (P : Subgroup D6)) ∧
      ∃ _ : (zpowers (DihedralGroup.r 2 : D6)).Normal,
        Odd (Nat.card (zpowers (DihedralGroup.r 2 : D6))) ∧
        Nonempty (D6 ⧸ zpowers (DihedralGroup.r 2 : D6) ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    ((∀ P : Sylow 2 C26, IsKleinFour (P : Subgroup C26)) ∧
      ∃ K : Subgroup C26, K.Normal ∧ Odd (Nat.card K) ∧
        ∃ _ : K.Normal, Nonempty (C26 ⧸ K ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    ((∀ P : Sylow 2 A4, IsKleinFour (P : Subgroup A4)) ∧ ¬ ∃ H : Subgroup A4, H.index = 2) ∧
    ((∀ P : Sylow 2 A5, IsKleinFour (P : Subgroup A5)) ∧ ¬ ∃ H : Subgroup A5, H.index = 2) ∧
    (∀ P : Sylow 2 A4,
      (centralizer (P : Set A4)).relIndex (normalizer (P : Set A4)) = 3) := by
  refine ⟨?_, D6_example, C26_example, ⟨A4_klein, A4_no_index_two⟩,
    ⟨A5_klein, A5_no_index_two⟩, A4_index⟩
  intro G _ _ hk
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  rcases klein_alternative P (hk P) with h | h
  · exact Or.inl ⟨h, not_not_intro (not_both h)⟩
  · exact Or.inr ⟨h, fun h' => h (not_both h')⟩

abbrev S3C3 := Equiv.Perm (Fin 3) × Multiplicative (ZMod 3)
def P9 : Subgroup S3C3 := (alternatingGroup (Fin 3)).prod ⊤

/-- x.grp.extensions.burnside-normal-complement.14.solution -/
theorem ex14 :
    ∃ P : Sylow 3 S3C3, (P : Subgroup S3C3) = P9 ∧ Nat.card P9 = 9 ∧ P9.index = 2 ∧
      IsMulCommutative P9 ∧ P9.Normal ∧ normalizer (P9 : Set S3C3) = ⊤ ∧
      ¬ (∀ n ∈ normalizer (P9 : Set S3C3), ∀ a ∈ P9, n * a = a * n) ∧
      ((MonoidHom.snd (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 3))).ker =
          (⊤ : Subgroup (Equiv.Perm (Fin 3))).prod ⊥ ∧
        (MonoidHom.snd (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 3))).ker.index = 3) ∧
      (¬ ∃ K : Subgroup S3C3, K.Normal ∧ Nat.card K = 2) ∧
      Nat.card (Sylow 2 S3C3) = 3 ∧
      closure {z : S3C3 | ∃ x ∈ P9, ∃ y ∈ P9, (∃ g : S3C3, y = g * x * g⁻¹) ∧ z = x⁻¹ * y} =
        (alternatingGroup (Fin 3)).prod ⊥ ∧
      (∀ [IsMulCommutative (P : Subgroup S3C3)],
        Nat.card (MonoidHom.transfer
          (Group.Abelianization.of : (P : Subgroup S3C3) →* _)).range = 3) := by
  have hG : Nat.card S3C3 = 18 := by
    rw [Nat.card_eq_fintype_card]; decide
  have mem : ∀ g : S3C3, g ∈ P9 ↔ Equiv.Perm.sign g.1 = 1 := fun g => by
    simp [P9, mem_prod, Equiv.Perm.mem_alternatingGroup]
  have hcard : Nat.card P9 = 9 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card]
    decide
  have hidx : P9.index = 2 := by
    have := P9.card_mul_index
    rw [hcard, hG] at this; omega
  have hn : P9.Normal := normal_of_index_eq_two hidx
  have hab : IsMulCommutative P9 :=
    sylow_comm_of_le_two (p := 3) (n := 2) (by rw [hcard]; norm_num) le_rfl
  have h3 : IsPGroup 3 P9 := IsPGroup.of_card (n := 2) (by rw [hcard]; norm_num)
  let P : Sylow 3 S3C3 := h3.toSylow (by rw [hidx]; norm_num)
  have hN : normalizer (P9 : Set S3C3) = ⊤ := normalizer_eq_top (H := P9)
  refine ⟨P, rfl, hcard, hidx, hab, hn, hN, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h (Equiv.swap 0 1, 1) (by rw [hN]; exact mem_top _) (finRotate 3, 1)
      ((mem _).mpr (by decide))
    revert this
    decide
  · ext g
    simp [mem_prod]
  · rw [index_ker, MonoidHom.range_eq_top.mpr Prod.snd_surjective, card_top]
    simp
  · rintro ⟨K, hK, hc⟩
    obtain ⟨⟨g, hg⟩, hg1, _⟩ := (Nat.card_eq_two_iff' (1 : K)).mp hc
    have hg1' : g ≠ 1 := fun h => hg1 (Subtype.ext h)
    have huniq : ∀ a ∈ K, a ≠ 1 → a = g := by
      intro a ha ha1
      obtain ⟨b, _, hb⟩ := (Nat.card_eq_two_iff' (1 : K)).mp hc
      have h1 := hb ⟨a, ha⟩ (fun h => ha1 (congrArg Subtype.val h))
      have h2 := hb ⟨g, hg⟩ hg1
      exact congrArg Subtype.val (h1.trans h2.symm)
    have hcent : ∀ h : S3C3, h * g * h⁻¹ = g := fun h =>
      huniq _ (hK.conj_mem g hg h) (fun e => hg1' (conj_eq_one_iff.mp e))
    have hg2 : g ^ 2 = 1 := by
      have := pow_card_eq_one' (G := K) (x := ⟨g, hg⟩)
      rw [hc] at this
      exact congrArg Subtype.val this
    have key : ∀ g : S3C3, g ^ 2 = 1 → (∀ h : S3C3, h * g * h⁻¹ = g) → g = 1 := by
      decide +kernel
    exact hg1' (key g hg2 hcent)
  · set s : S3C3 := (Equiv.swap 0 1, 1) with hs
    have hs2 : orderOf s = 2 := orderOf_eq_prime (by decide) (by decide)
    have hQ : IsPGroup 2 (zpowers s) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hs2]; norm_num)
    have hQi : (zpowers s).index = 9 := by
      have := (zpowers s).card_mul_index
      rw [Nat.card_zpowers, hs2, hG] at this; omega
    let Q : Sylow 2 S3C3 := hQ.toSylow (by rw [hQi]; norm_num)
    have hQn : normalizer (Q : Set S3C3) = centralizer {s} := by
      have hm : ∀ a : S3C3, a ∈ zpowers s ↔ a = 1 ∨ a = s := by
        intro a
        constructor
        · intro ha
          obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp ha
          rw [← zpow_mod_orderOf, hs2]
          rcases Int.emod_two_eq_zero_or_one k with h | h
          · left; simp [h]
          · right; simp [h]
        · rintro (rfl | rfl)
          · exact one_mem _
          · exact mem_zpowers _
      ext g
      rw [mem_centralizer_singleton_iff]
      constructor
      · intro hg
        change g ∈ normalizer ((zpowers s : Subgroup S3C3) : Set S3C3) at hg
        have := (mem_normalizer_iff.mp hg s).mp (mem_zpowers s)
        change g * s * g⁻¹ ∈ zpowers s at this
        rcases (hm _).mp this with h | h
        · have h' := conj_eq_one_iff.mp h
          rw [h', orderOf_one] at hs2; omega
        · exact mul_inv_eq_iff_eq_mul.mp h
      · intro hg
        have hg' : g * s * g⁻¹ = s := mul_inv_eq_iff_eq_mul.mpr hg
        change g ∈ normalizer ((zpowers s : Subgroup S3C3) : Set S3C3)
        rw [mem_normalizer_iff]
        intro a
        change a ∈ zpowers s ↔ g * a * g⁻¹ ∈ zpowers s
        rw [hm, hm, conj_eq_one_iff]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · right; rw [h, hg']
        · rintro (h | h)
          · exact Or.inl h
          · right
            have := h.trans hg'.symm
            exact mul_left_cancel (mul_right_cancel this)
    have hC : Nat.card (centralizer ({s} : Set S3C3)) = 6 := by
      have e : ∀ g : S3C3, g ∈ centralizer ({s} : Set S3C3) ↔ g * s = s * g := fun g => by
        rw [mem_centralizer_singleton_iff]; exact Iff.rfl
      rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
      decide +kernel
    rw [Q.card_eq_index_normalizer, hQn]
    have := (centralizer ({s} : Set S3C3)).card_mul_index
    rw [hC, hG] at this; omega
  · apply le_antisymm
    · rw [closure_le]
      rintro z ⟨x, hx, y, hy, ⟨g, rfl⟩, rfl⟩
      have key : ∀ x g : S3C3, Equiv.Perm.sign x.1 = 1 →
          Equiv.Perm.sign (x⁻¹ * (g * x * g⁻¹)).1 = 1 ∧ (x⁻¹ * (g * x * g⁻¹)).2 = 1 := by
        decide +kernel
      have := key x g ((mem x).mp hx)
      exact mem_prod.mpr ⟨Equiv.Perm.mem_alternatingGroup.mpr this.1, mem_bot.mpr this.2⟩
    · intro z hz
      apply Subgroup.subset_closure
      have key : ∀ z : S3C3, Equiv.Perm.sign z.1 = 1 → z.2 = 1 → ∃ x g : S3C3,
          Equiv.Perm.sign x.1 = 1 ∧ Equiv.Perm.sign (g * x * g⁻¹).1 = 1 ∧
          z = x⁻¹ * (g * x * g⁻¹) := by decide +kernel
      obtain ⟨h1, h2⟩ := mem_prod.mp hz
      obtain ⟨x, g, a, b, c⟩ := key z (Equiv.Perm.mem_alternatingGroup.mp h1) (mem_bot.mp h2)
      exact ⟨x, (mem x).mpr a, _, (mem _).mpr b, ⟨g, rfl⟩, c⟩
  · intro _
    set V := MonoidHom.transfer (Group.Abelianization.of : (P : Subgroup S3C3) →* _) with hV
    have hPi : (P : Subgroup S3C3).index = 2 := hidx
    have hsw : ∀ σ : Equiv.Perm (Fin 3), V (σ, 1) = 1 := by
      intro σ
      induction σ using Equiv.Perm.swap_induction_on with
      | one => exact map_one V
      | swap_mul f x y hxy ih =>
        have h2 : (V (Equiv.swap x y, 1)) ^ 2 = 1 := by
          rw [← map_pow]
          have : ((Equiv.swap x y, 1) : S3C3) ^ 2 = 1 := by
            rw [pow_two]; ext1 <;> simp
          rw [this, map_one]
        have h9 : (V (Equiv.swap x y, 1)) ^ 9 = 1 := by
          have hc : Nat.card (Group.Abelianization (P : Subgroup S3C3)) ∣ 9 := by
            have := card_quotient_dvd_card (commutator (P : Subgroup S3C3))
            have e : Nat.card (P : Subgroup S3C3) = 9 := hcard
            rw [e] at this
            exact this
          exact orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans hc)
        have h1 : V (Equiv.swap x y, 1) = 1 := by
          rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, pow_succ, pow_mul, h2, one_pow,
            one_mul] at h9
          exact h9
        have : ((Equiv.swap x y * f, 1) : S3C3) = (Equiv.swap x y, 1) * (f, 1) := by
          ext1 <;> simp
        rw [this, map_mul, h1, ih, one_mul]
    set c : S3C3 := (1, Multiplicative.ofAdd (1 : ZMod 3)) with hc
    have hcz : c ∈ center S3C3 := by
      rw [mem_center_iff]
      intro g
      ext1
      · simp [c]
      · exact mul_comm _ _
    have key : ∀ (k : ℕ) (g₀ : S3C3), g₀⁻¹ * c ^ k * g₀ ∈ (P : Subgroup S3C3) →
        g₀⁻¹ * c ^ k * g₀ = c ^ k := by
      intro k g₀ _
      rw [mem_center_iff.mp (pow_mem hcz k) g₀⁻¹, inv_mul_cancel_right]
    have hVc := MonoidHom.transfer_eq_pow (Group.Abelianization.of : (P : Subgroup S3C3) →* _) c key
    rw [← hV] at hVc
    have hVc3 : (V c) ^ 3 = 1 := by
      rw [← map_pow]
      have : c ^ 3 = 1 := by decide
      rw [this, map_one]
    have hVc1 : V c ≠ 1 := by
      intro h
      rw [hVc] at h
      have h' : (⟨c ^ (P : Subgroup S3C3).index, MonoidHom.transfer_eq_pow_aux c key⟩ :
          (P : Subgroup S3C3)) ∈ commutator (P : Subgroup S3C3) := by
        rw [← Group.Abelianization.ker_of]; exact h
      have hbot : commutator (P : Subgroup S3C3) = ⊥ := by
        rw [_root_.commutator_def, eq_bot_iff, commutator_le]
        intro a _ b _
        rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
        exact hab.is_comm.comm a b
      rw [hbot, mem_bot] at h'
      have := congrArg Subtype.val h'
      change c ^ (P : Subgroup S3C3).index = 1 at this
      rw [hPi] at this
      revert this
      decide
    have hrange : V.range = zpowers (V c) := by
      apply le_antisymm
      · rintro _ ⟨g, rfl⟩
        have e : g = (g.1, 1) * c ^ (Multiplicative.toAdd g.2).val := by
          have key : ∀ t : Multiplicative (ZMod 3),
              t = (Multiplicative.ofAdd (1 : ZMod 3)) ^ (Multiplicative.toAdd t).val := by decide
          ext1
          · simp [c]
          · simpa [c] using key g.2
        rw [e, map_mul, hsw, one_mul, map_pow]
        exact pow_mem (mem_zpowers _) _
      · rw [zpowers_le]
        exact ⟨c, rfl⟩
    rw [hrange, Nat.card_zpowers]
    exact orderOf_eq_prime hVc3 hVc1

/-- The subgroup of `A₅` with a listed set of elements. -/
def ofList (l : Finset A5) (h1 : (1 : A5) ∈ l) (hm : ∀ a ∈ l, ∀ b ∈ l, a * b ∈ l)
    (hi : ∀ a ∈ l, a⁻¹ ∈ l) : Subgroup A5 where
  carrier := {g | g ∈ l}
  one_mem' := h1
  mul_mem' ha hb := hm _ ha _ hb
  inv_mem' ha := hi _ ha

lemma card_ofList (l : Finset A5) (h1 hm hi) : Nat.card (ofList l h1 hm hi) = l.card :=
  Nat.subtype_card l (fun _ => Iff.rfl)

lemma mem_normalizer_ofList (l : Finset A5) (h1 hm hi) (g : A5) :
    g ∈ normalizer (ofList l h1 hm hi : Set A5) ↔ ∀ h ∈ l, g * h * g⁻¹ ∈ l := by
  constructor
  · intro hg h hh
    exact (mem_normalizer_iff.mp hg h).mp hh
  · intro H
    have : Finite ((ofList l h1 hm hi : Set A5)) := inferInstance
    exact mem_normalizer_fintype H

def pa : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def pb : A5 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def pc : A5 := ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def pt : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def pf : A5 := ⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def s12 : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def s13 : A5 := ⟨Equiv.swap 0 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def s23 : A5 := ⟨Equiv.swap 1 2 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
def s25 : A5 := ⟨Equiv.swap 1 4 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

def F2 : Finset A5 := {1, pa, pb, pc}
def F3 : Finset A5 := {1, pt, pt ^ 2}
def F5 : Finset A5 := {1, pf, pf ^ 2, pf ^ 3, pf ^ 4}

def V2 : Subgroup A5 := ofList F2 (by decide) (by decide +kernel) (by decide +kernel)
def V3 : Subgroup A5 := ofList F3 (by decide) (by decide +kernel) (by decide +kernel)
def V5 : Subgroup A5 := ofList F5 (by decide) (by decide +kernel) (by decide +kernel)

lemma V2_card : Nat.card V2 = 4 := by
  rw [V2, card_ofList]; decide +kernel
lemma V3_card : Nat.card V3 = 3 := by
  rw [V3, card_ofList]; decide +kernel
lemma V5_card : Nat.card V5 = 5 := by
  rw [V5, card_ofList]; decide +kernel

lemma mem_N2 (g : A5) : g ∈ normalizer (V2 : Set A5) ↔ (g : Equiv.Perm (Fin 5)) 4 = 4 := by
  rw [V2, mem_normalizer_ofList]
  revert g
  decide +kernel

lemma mem_N3 (g : A5) : g ∈ normalizer (V3 : Set A5) ↔
    g ∈ ({1, pt, pt ^ 2, s12, s13, s23} : Finset A5) := by
  rw [V3, mem_normalizer_ofList]
  revert g
  decide +kernel

def N5 : Finset A5 := F5 ∪ F5.image (fun x => x * s25)

lemma mem_N5 (g : A5) : g ∈ normalizer (V5 : Set A5) ↔ g ∈ N5 := by
  rw [V5, mem_normalizer_ofList]
  revert g
  decide +kernel

lemma N2_card : Nat.card (normalizer (V2 : Set A5)) = 12 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight mem_N2), Nat.card_eq_fintype_card]
  decide +kernel
lemma N3_card : Nat.card (normalizer (V3 : Set A5)) = 6 := by
  rw [Nat.subtype_card _ (fun g => (mem_N3 g).symm)]
  decide +kernel
lemma N5_card : Nat.card (normalizer (V5 : Set A5)) = 10 := by
  rw [Nat.subtype_card _ (fun g => (mem_N5 g).symm)]
  decide +kernel

lemma cent_V2 : centralizer (V2 : Set A5) = V2 := by
  ext g
  rw [mem_centralizer_iff]
  change (∀ h ∈ F2, h * g = g * h) ↔ g ∈ F2
  revert g
  decide +kernel
lemma cent_V3 : centralizer (V3 : Set A5) = V3 := by
  ext g
  rw [mem_centralizer_iff]
  change (∀ h ∈ F3, h * g = g * h) ↔ g ∈ F3
  revert g
  decide +kernel
lemma cent_V5 : centralizer (V5 : Set A5) = V5 := by
  ext g
  rw [mem_centralizer_iff]
  change (∀ h ∈ F5, h * g = g * h) ↔ g ∈ F5
  revert g
  decide +kernel

lemma sylow_of_card {p n m : ℕ} [Fact p.Prime] (V : Subgroup A5) (h : Nat.card V = p ^ n)
    (hm : p ^ n * m = 60) (hpm : ¬ p ∣ m) : ∃ P : Sylow p A5, (P : Subgroup A5) = V := by
  have hi : V.index = m := by
    have := V.card_mul_index
    rw [h, card_A5, ← hm] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) this
  exact ⟨(IsPGroup.of_card h).toSylow (hi ▸ hpm), rfl⟩

lemma relIndex_of_card {G : Type*} [Group G] [Finite G] {C N : Subgroup G} {c k : ℕ} (hle : C ≤ N)
    (hc : Nat.card C = c) (hn : Nat.card N = c * k) (h0 : 0 < c) : C.relIndex N = k := by
  have := (C.subgroupOf N).card_mul_index
  rw [Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv, hc, hn] at this
  exact Nat.eq_of_mul_eq_mul_left h0 this

lemma A4_copy : Nonempty (A4 ≃* normalizer (V2 : Set A5)) := by
  have e : Fin 4 ≃ {x : Fin 5 // x ≠ 4} :=
    (finSuccAboveEquiv (4 : Fin 5))
  let E : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 5) := Equiv.Perm.extendDomainHom e
  let F : A4 →* A5 := (E.comp (alternatingGroup (Fin 4)).subtype).codRestrict _ (fun σ => by
    rw [Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign ((σ : Equiv.Perm (Fin 4)).extendDomain e) = 1
    rw [Equiv.Perm.sign_extendDomain]
    exact Equiv.Perm.mem_alternatingGroup.mp σ.2)
  have Finj : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    exact Equiv.Perm.extendDomainHom_injective e (congrArg Subtype.val h)
  have hle : F.range ≤ normalizer (V2 : Set A5) := by
    rintro _ ⟨σ, rfl⟩
    rw [mem_N2]
    change ((σ : Equiv.Perm (Fin 4)).extendDomain e) 4 = 4
    exact Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp)
  have heq : F.range = normalizer (V2 : Set A5) := by
    apply eq_of_le_of_card_ge hle
    rw [N2_card, ← Nat.card_congr (MonoidHom.ofInjective Finj).toEquiv, card_A4]
  exact ⟨(MonoidHom.ofInjective Finj).trans (MulEquiv.subgroupCongr heq)⟩

lemma simple_not_central {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hna : ¬ ∀ a b : G, a * b = b * a) {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card G)
    (P : Sylow p G) : ¬ normalizer (P : Set G) ≤ centralizer (P : Set G) := by
  intro h
  have hc := MonoidHom.ker_transferSylow_isComplement' P h
  have hpP : p ∣ Nat.card (P : Subgroup G) := P.dvd_card_of_dvd_card hp
  have hn : (MonoidHom.transferSylow P h).ker.Normal := inferInstance
  rcases hn.eq_bot_or_eq_top with hk | hk
  · have htop : (P : Subgroup G) = ⊤ := by
      rw [hk] at hc
      exact isComplement'_bot_left.mp hc
    have hG : IsPGroup p G :=
      (P.isPGroup.of_equiv ((MulEquiv.subgroupCongr htop).trans topEquiv))
    have : Nontrivial (center G) := hG.center_nontrivial
    have hcn : (center G).Normal := inferInstance
    rcases hcn.eq_bot_or_eq_top with hz | hz
    · exact (nontrivial_iff_ne_bot _).mp this hz
    · apply hna
      intro a b
      exact (mem_center_iff.mp (hz ▸ mem_top b : b ∈ center G) a)
  · rw [hk] at hc
    have : (P : Subgroup G) = ⊥ := isComplement'_top_left.mp hc
    rw [this, card_bot] at hpP
    exact (Fact.out : p.Prime).not_dvd_one hpP

/-- x.grp.extensions.burnside-normal-complement.15.solution -/
theorem ex15 :
    ((∃ P : Sylow 2 A5, (P : Subgroup A5) = V2) ∧
      (∀ g : A5, g ∈ V2 ↔ g = 1 ∨ g = pa ∨ g = pb ∨ g = pc) ∧
      (∀ g : A5, g ∈ normalizer (V2 : Set A5) ↔ (g : Equiv.Perm (Fin 5)) 4 = 4) ∧
      Nonempty (A4 ≃* normalizer (V2 : Set A5)) ∧ Nat.card (normalizer (V2 : Set A5)) = 12 ∧
      centralizer (V2 : Set A5) = V2 ∧ Nat.card (Sylow 2 A5) = 5) ∧
    ((∃ P : Sylow 3 A5, (P : Subgroup A5) = V3) ∧ V3 = zpowers pt ∧
      (∀ g : A5, g ∈ normalizer (V3 : Set A5) ↔
        g ∈ ({1, pt, pt ^ 2, s12, s13, s23} : Finset A5)) ∧
      Nat.card (normalizer (V3 : Set A5)) = 6 ∧ centralizer (V3 : Set A5) = V3 ∧
      s12 * pt * s12⁻¹ = pt⁻¹ ∧ Nat.card (Sylow 3 A5) = 10) ∧
    ((∃ P : Sylow 5 A5, (P : Subgroup A5) = V5) ∧ V5 = zpowers pf ∧
      Nat.card (normalizer (V5 : Set A5)) = 10 ∧ s25 ∈ normalizer (V5 : Set A5) ∧
      s25 * pf * s25⁻¹ = pf⁻¹ ∧ centralizer (V5 : Set A5) = V5 ∧ Nat.card (Sylow 5 A5) = 6) ∧
    (IsMulCommutative V2 ∧ IsMulCommutative V3 ∧ IsMulCommutative V5 ∧
      ¬ normalizer (V2 : Set A5) ≤ centralizer (V2 : Set A5) ∧
      ¬ normalizer (V3 : Set A5) ≤ centralizer (V3 : Set A5) ∧
      ¬ normalizer (V5 : Set A5) ≤ centralizer (V5 : Set A5) ∧
      (centralizer (V2 : Set A5)).relIndex (normalizer (V2 : Set A5)) = 3 ∧
      (centralizer (V3 : Set A5)).relIndex (normalizer (V3 : Set A5)) = 2 ∧
      (centralizer (V5 : Set A5)).relIndex (normalizer (V5 : Set A5)) = 2 ∧
      (pt * pa * pt⁻¹ = pc ∧ pt * pc * pt⁻¹ = pb ∧ pt * pb * pt⁻¹ = pa) ∧
      (∀ g ∈ normalizer (V2 : Set A5), g ∉ V2 →
        (∃ x ∈ V2, g * x * g⁻¹ ≠ x) ∧ ∀ x ∈ V2, g ^ 3 * x * (g ^ 3)⁻¹ = x) ∧
      (∀ g ∈ normalizer (V3 : Set A5), g ∉ V3 → ∀ x ∈ V3, g * x * g⁻¹ = x⁻¹) ∧
      (∀ g ∈ normalizer (V5 : Set A5), g ∉ V5 → ∀ x ∈ V5, g * x * g⁻¹ = x⁻¹)) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G], (¬ ∀ a b : G, a * b = b * a) →
      ∀ (p : ℕ) [Fact p.Prime], p ∣ Nat.card G → ∀ P : Sylow p G,
        ¬ normalizer (P : Set G) ≤ centralizer (P : Set G) ∧
        (IsMulCommutative (P : Subgroup G) →
          centralizer (P : Set G) < normalizer (P : Set G))) ∧
    (Nat.minFac (Nat.card A5) = 2 ∧ Nat.card V2 = 2 ^ 2 ∧ Nat.Prime 3 ∧ 3 = 2 + 1 ∧
      12 ∣ Nat.card A5) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have s2 : ∃ P : Sylow 2 A5, (P : Subgroup A5) = V2 :=
    sylow_of_card (p := 2) (n := 2) (m := 15) V2 V2_card (by norm_num) (by norm_num)
  have s3 : ∃ P : Sylow 3 A5, (P : Subgroup A5) = V3 :=
    sylow_of_card (p := 3) (n := 1) (m := 20) V3 (by rw [V3_card, pow_one]) (by norm_num)
      (by norm_num)
  have s5 : ∃ P : Sylow 5 A5, (P : Subgroup A5) = V5 :=
    sylow_of_card (p := 5) (n := 1) (m := 12) V5 (by rw [V5_card, pow_one]) (by norm_num)
      (by norm_num)
  have count : ∀ (p : ℕ) [Fact p.Prime] (V : Subgroup A5) (n k : ℕ),
      (∃ P : Sylow p A5, (P : Subgroup A5) = V) → Nat.card (normalizer (V : Set A5)) = n →
      n * k = 60 → 0 < n → Nat.card (Sylow p A5) = k := by
    rintro p _ V n k ⟨P, rfl⟩ hn hk h0
    have e : Nat.card (normalizer (P : Set A5)) = n := hn
    rw [P.card_eq_index_normalizer]
    have := (normalizer (P : Set A5)).card_mul_index
    rw [e, card_A5, ← hk] at this
    exact Nat.eq_of_mul_eq_mul_left h0 this
  have z3 : V3 = zpowers pt := by
    apply le_antisymm
    · intro g hg
      change g ∈ F3 at hg
      simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact one_mem _
      · exact mem_zpowers _
      · exact pow_mem (mem_zpowers _) _
    · rw [zpowers_le]; change pt ∈ F3; decide +kernel
  have z5 : V5 = zpowers pf := by
    apply le_antisymm
    · intro g hg
      change g ∈ F5 at hg
      simp only [F5, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact mem_zpowers _
      all_goals exact pow_mem (mem_zpowers _) _
    · rw [zpowers_le]; change pf ∈ F5; decide +kernel
  have c2 : IsMulCommutative V2 := by
    have h : ∀ a ∈ F2, ∀ b ∈ F2, a * b = b * a := by decide +kernel
    exact ⟨⟨fun a b => Subtype.ext (h a a.2 b b.2)⟩⟩
  have c3 : IsMulCommutative V3 := by
    have h : ∀ a ∈ F3, ∀ b ∈ F3, a * b = b * a := by decide +kernel
    exact ⟨⟨fun a b => Subtype.ext (h a a.2 b b.2)⟩⟩
  have c5 : IsMulCommutative V5 := by
    have h : ∀ a ∈ F5, ∀ b ∈ F5, a * b = b * a := by decide +kernel
    exact ⟨⟨fun a b => Subtype.ext (h a a.2 b b.2)⟩⟩
  have r : ∀ (V : Subgroup A5) (c k : ℕ), centralizer (V : Set A5) = V → IsMulCommutative V →
      Nat.card V = c → Nat.card (normalizer (V : Set A5)) = c * k → 0 < c →
      (centralizer (V : Set A5)).relIndex (normalizer (V : Set A5)) = k := by
    intro V c k h _ hc hn h0
    rw [h]
    exact relIndex_of_card le_normalizer hc hn h0
  have r2 := r V2 4 3 cent_V2 c2 V2_card N2_card (by norm_num)
  have r3 := r V3 3 2 cent_V3 c3 V3_card N3_card (by norm_num)
  have r5 := r V5 5 2 cent_V5 c5 V5_card N5_card (by norm_num)
  have nle : ∀ (C N : Subgroup A5) (k : ℕ), C.relIndex N = k → k ≠ 1 → ¬ N ≤ C := by
    intro C N k h hk hle
    exact hk (h ▸ relIndex_eq_one.mpr hle)
  have i5 : s25 ∈ normalizer (V5 : Set A5) := by
    rw [mem_N5]; decide +kernel
  refine ⟨⟨s2, ?_, mem_N2, A4_copy, N2_card, cent_V2, count 2 V2 12 5 s2 N2_card rfl (by norm_num)⟩,
    ⟨s3, z3, mem_N3, N3_card, cent_V3, by decide +kernel,
      count 3 V3 6 10 s3 N3_card rfl (by norm_num)⟩,
    ⟨s5, z5, N5_card, i5, by decide +kernel, cent_V5,
      count 5 V5 10 6 s5 N5_card rfl (by norm_num)⟩,
    ⟨c2, c3, c5, nle _ _ 3 r2 (by norm_num), nle _ _ 2 r3 (by norm_num),
      nle _ _ 2 r5 (by norm_num), r2, r3, r5, by decide +kernel, ?_, ?_, ?_⟩,
    ?_, ?_, V2_card, Nat.prime_three, rfl, by rw [card_A5]; norm_num⟩
  · intro g
    change g ∈ F2 ↔ _
    simp [F2]
  · intro g hg hn
    rw [mem_N2] at hg
    change g ∉ F2 at hn
    change (∃ x ∈ F2, g * x * g⁻¹ ≠ x) ∧ ∀ x ∈ F2, g ^ 3 * x * (g ^ 3)⁻¹ = x
    have key : ∀ g : A5, (g : Equiv.Perm (Fin 5)) 4 = 4 → g ∉ F2 →
        (∃ x ∈ F2, g * x * g⁻¹ ≠ x) ∧ ∀ x ∈ F2, g ^ 3 * x * (g ^ 3)⁻¹ = x := by
      decide +kernel
    exact key g hg hn
  · intro g hg hn
    rw [mem_N3] at hg
    change g ∉ F3 at hn
    change ∀ x ∈ F3, g * x * g⁻¹ = x⁻¹
    have key : ∀ g ∈ ({1, pt, pt ^ 2, s12, s13, s23} : Finset A5), g ∉ F3 →
        ∀ x ∈ F3, g * x * g⁻¹ = x⁻¹ := by decide +kernel
    exact key g hg hn
  · intro g hg hn
    rw [mem_N5] at hg
    change g ∉ F5 at hn
    change ∀ x ∈ F5, g * x * g⁻¹ = x⁻¹
    have key : ∀ g ∈ N5, g ∉ F5 → ∀ x ∈ F5, g * x * g⁻¹ = x⁻¹ := by decide +kernel
    exact key g hg hn
  · intro G _ _ _ hna p _ hp P
    have h := simple_not_central hna hp P
    refine ⟨h, fun hab => lt_of_le_not_ge ?_ h⟩
    intro g hg
    change g ∈ normalizer ((P : Subgroup G) : Set G)
    rw [mem_normalizer_iff]
    have hg' := mem_centralizer_iff.mp hg
    intro x
    constructor
    · intro hx
      rw [← hg' x hx, mul_inv_cancel_right]; exact hx
    · intro hx
      have e := hg' _ hx
      rw [inv_mul_cancel_right] at e
      have : g * x * g⁻¹ = x := (mul_left_cancel e).symm
      rwa [this] at hx
  · rw [card_A5]
    norm_num

/-- x.grp.extensions.burnside-normal-complement.16.solution -/
theorem ex16 :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      IsMulCommutative (P : Subgroup G) →
      (P : Subgroup G) ⊓ commutator G =
        (P : Subgroup G) ⊓ ⁅normalizer (P : Set G), normalizer (P : Set G)⁆ ∧
      (commutator G).index.factorization p =
        (commutator (normalizer (P : Set G))).index.factorization p ∧
      (normalizer (P : Set G) ≤ centralizer (P : Set G) →
        (P : Subgroup G) ⊓ commutator G = ⊥)) ∧
    (⁅normalizer (V2 : Set A5), normalizer (V2 : Set A5)⁆ = V2 ∧ commutator A5 = ⊤) ∧
    ((∃ P : Sylow 2 A5, (P : Subgroup A5) = V2) ∧
      Nonempty (A4 ≃* normalizer (V2 : Set A5)) ∧
      V2 ⊓ commutator A5 = V2 ∧
      V2 ⊓ ⁅normalizer (V2 : Set A5), normalizer (V2 : Set A5)⁆ = V2) := by
  have main : ∀ (G : Type _) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      IsMulCommutative (P : Subgroup G) →
      (P : Subgroup G) ⊓ commutator G =
        (P : Subgroup G) ⊓ ⁅normalizer (P : Set G), normalizer (P : Set G)⁆ := by
    intro G _ _ p _ P hab
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      rw [inf_comm, commutator_inf_eq_focalSubgroup P, focalSubgroup_def, closure_le]
      rintro g ⟨hg, x, hx, u, rfl⟩
      have h1 : (u⁻¹)⁻¹ * x⁻¹ * u⁻¹ ∈ P := by
        have : x⁻¹ * ⁅x, u⁆ ∈ (P : Subgroup G) := mul_mem (inv_mem hx) hg
        have e : x⁻¹ * ⁅x, u⁆ = (u⁻¹)⁻¹ * x⁻¹ * u⁻¹ := by
          rw [commutatorElement_def]; group
        rwa [e] at this
      obtain ⟨n, hn, e⟩ := P.conj_eq_normalizer_conj_of_mem x⁻¹ u⁻¹ (inv_mem hx) h1
      have : ⁅x, u⁆ = ⁅x, n⁻¹⁆ := by
        rw [commutatorElement_def, commutatorElement_def]
        rw [inv_inv] at e
        rw [inv_inv, mul_assoc, mul_assoc, ← mul_assoc u, e, ← mul_assoc]
        simp only [mul_assoc]
      rw [this]
      exact commutator_mem_commutator (le_normalizer hx) (inv_mem hn)
    · exact inf_le_inf_left _ (commutator_mono le_top le_top)
  have val : ∀ (G : Type _) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      p ^ (commutator G).index.factorization p = (commutator G).relIndex (P : Subgroup G) := by
    intro G _ _ p _ P
    let f := QuotientGroup.mk' (commutator G)
    have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
    have h := (P.mapSurjective hf).card_eq_multiplicity
    change Nat.card ((P : Subgroup G).map f) = _ at h
    rw [← index_eq_card (commutator G)] at h
    rw [← h, ← relIndex_ker, QuotientGroup.ker_mk']
  suffices h : (∀ (G : Type _) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      IsMulCommutative (P : Subgroup G) →
      (P : Subgroup G) ⊓ commutator G =
        (P : Subgroup G) ⊓ ⁅normalizer (P : Set G), normalizer (P : Set G)⁆ ∧
      (commutator G).index.factorization p =
        (commutator (normalizer (P : Set G))).index.factorization p ∧
      (normalizer (P : Set G) ≤ centralizer (P : Set G) →
        (P : Subgroup G) ⊓ commutator G = ⊥)) ∧
      (⁅normalizer (V2 : Set A5), normalizer (V2 : Set A5)⁆ = V2 ∧ commutator A5 = ⊤) by
    refine ⟨h.1, h.2, sylow_of_card (p := 2) (n := 2) (m := 15) V2 V2_card (by norm_num)
      (by norm_num), A4_copy, ?_, ?_⟩
    · rw [h.2.2, inf_top_eq]
    · rw [h.2.1, inf_idem]
  refine ⟨fun G _ _ p _ P hab => ?_, ?_, ?_⟩
  · have h1 := main G p P hab
    refine ⟨h1, ?_, ?_⟩
    · apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
      change p ^ _ = p ^ _
      let N := normalizer (P : Set G)
      let Q : Sylow p N := P.subtype le_normalizer
      rw [val G p P, val N p Q]
      have hQ : (Q : Subgroup N).map N.subtype = (P : Subgroup G) :=
        map_subgroupOf_eq_of_le le_normalizer
      rw [← relIndex_map_map_of_injective (commutator N) (Q : Subgroup N)
        N.subtype_injective, hQ, map_subtype_commutator,
        ← inf_relIndex_right (commutator G),
        ← inf_relIndex_right ⁅N, N⁆, inf_comm, h1, inf_comm]
    · intro hN
      rw [h1, eq_bot_iff]
      rintro x ⟨hx, hxc⟩
      have hle : ⁅normalizer (P : Set G), normalizer (P : Set G)⁆ ≤
          (MonoidHom.transferSylow P hN).ker := by
        rw [← map_subtype_commutator]
        rintro _ ⟨y, hy, rfl⟩
        exact Group.Abelianization.commutator_le_ker
          ((MonoidHom.transferSylow P hN).comp (normalizer (P : Set G)).subtype) hy
      have hc := MonoidHom.ker_transferSylow_isComplement' P hN
      exact hc.disjoint.le_bot ⟨hle hxc, hx⟩
  · have key : ∀ a b : A5, (a : Equiv.Perm (Fin 5)) 4 = 4 → (b : Equiv.Perm (Fin 5)) 4 = 4 →
        ⁅a, b⁆ ∈ F2 := by decide +kernel
    have key2 : ∀ x ∈ F2, ∃ a b : A5, (a : Equiv.Perm (Fin 5)) 4 = 4 ∧
        (b : Equiv.Perm (Fin 5)) 4 = 4 ∧ x = ⁅a, b⁆ := by decide +kernel
    apply le_antisymm
    · rw [commutator_le]
      intro a ha b hb
      exact key a b ((mem_N2 a).mp ha) ((mem_N2 b).mp hb)
    · intro x hx
      obtain ⟨a, b, ha, hb, rfl⟩ := key2 x hx
      exact commutator_mem_commutator ((mem_N2 a).mpr ha) ((mem_N2 b).mpr hb)
  · have hs : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
    have hn : (commutator A5).Normal := inferInstance
    rcases hn.eq_bot_or_eq_top with h | h
    · have ne : ⁅pa, pt⁆ ≠ (1 : A5) := by decide +kernel
      have : ⁅pa, pt⁆ ∈ commutator A5 :=
        commutator_mem_commutator (mem_top pa) (mem_top pt)
      rw [h, mem_bot] at this
      exact absurd this ne
    · exact h

end Arche.Lessons.Sol.L5.B3
