import Mathlib

/-!
Witnesses of false claims about lifting from a quotient, characteristic subgroups and products
recognised from inside.
-/

namespace Arche.Lessons.Sol.L8.B41

open Subgroup

abbrev Q8 := QuaternionGroup 2
abbrev V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
abbrev m1 : Q8 := QuaternionGroup.a 2
abbrev qi : Q8 := QuaternionGroup.a 1
abbrev qj : Q8 := QuaternionGroup.xa 0
abbrev qk : Q8 := QuaternionGroup.xa 1

lemma q8_sq : ∀ x : Q8, x ≠ 1 → x = m1 ∨ x * x = m1 := by decide

lemma q8_mem (H : Subgroup Q8) (h : H ≠ ⊥) : m1 ∈ H := by
  obtain ⟨x, hx, hx1⟩ := H.bot_or_exists_ne_one.resolve_left h
  rcases q8_sq x hx1 with h | h
  · exact h ▸ hx
  · exact h ▸ H.mul_mem hx hx

lemma q8_meet (H K : Subgroup Q8) (hH : H ≠ ⊥) (hK : K ≠ ⊥) : H ⊓ K ≠ ⊥ := by
  intro h
  have : m1 ∈ H ⊓ K := ⟨q8_mem H hH, q8_mem K hK⟩
  rw [h, mem_bot] at this
  exact absurd this (by decide)

lemma q8_order_two : ∀ x : Q8, x * x = 1 → x ≠ 1 → x = m1 := by decide

lemma q8_no_v4 (g : V4 →* Q8) : ¬ Function.Injective g := by
  intro hg
  have key : ∀ v : V4, v * v = 1 → v ≠ 1 → g v = m1 := fun v h2 h1 =>
    q8_order_two _ (by rw [← map_mul, h2, map_one]) (fun h => h1 (hg (h.trans (map_one g).symm)))
  have h := hg ((key (.ofAdd 1, 1) (by decide) (by decide)).trans
    (key (1, .ofAdd 1) (by decide) (by decide)).symm)
  exact absurd h (by decide)

def qf : Q8 →* V4 where
  toFun x := match x with
    | .a i => (.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i), 1)
    | .xa i => (.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i), .ofAdd 1)
  map_one' := by decide
  map_mul' := by decide

lemma qf_surj : Function.Surjective qf := by
  unfold Function.Surjective; decide

lemma qf_ker : ∀ x : Q8, qf x = 1 ↔ x = 1 ∨ x = m1 := by decide

/-- tech.lift-from-a-quotient.false-a-subgroup-of-the-quotient-has-a-copy-upstairs.witness -/
theorem q8_no_copy_upstairs :
    ∃ (N : Subgroup Q8) (_ : N.Normal),
      (∀ x : Q8, x ∈ N ↔ x = 1 ∨ x = m1) ∧
      Nat.card (Q8 ⧸ N) = 4 ∧ (∀ x : Q8 ⧸ N, x * x = 1) ∧ Nonempty (Q8 ⧸ N ≃* V4) ∧
      (let A := zpowers (QuotientGroup.mk' N qi)
       let B := zpowers (QuotientGroup.mk' N qj)
       A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤ ∧ (∀ a ∈ A, ∀ b ∈ B, a * b = b * a) ∧
       A = (zpowers qi).map (QuotientGroup.mk' N) ∧ N ≤ zpowers qi ∧
       A.comap (QuotientGroup.mk' N) ⊓ B.comap (QuotientGroup.mk' N) = N ∧
       (A ⊔ B).comap (QuotientGroup.mk' N) = ⊤) ∧
      (∀ x : Q8, x * x = 1 → x ≠ 1 → x = m1) ∧
      {v : V4 | v * v = 1 ∧ v ≠ 1}.ncard = 3 ∧
      (∀ g : V4 →* Q8, ¬ Function.Injective g) ∧
      (∀ H : Subgroup Q8, H ≠ ⊥ → m1 ∈ H) ∧
      (∀ H K : Subgroup Q8, H ≠ ⊥ → K ≠ ⊥ → H ⊓ K ≠ ⊥) ∧
      (¬ ∃ H : Subgroup Q8, zpowers qi ⊓ H = ⊥ ∧ zpowers qi ⊔ H = ⊤) ∧
      ¬ (∀ (G : Type) [Group G] (M : Subgroup G) [M.Normal] (K : Type) [Group K],
          (∃ f : K →* G ⧸ M, Function.Injective f) → ∃ g : K →* G, Function.Injective g) := by
  refine ⟨qf.ker, inferInstance, fun x => qf_ker x, ?_⟩
  let e : Q8 ⧸ qf.ker ≃* V4 := QuotientGroup.quotientKerEquivOfSurjective qf qf_surj
  have he : ∀ x : Q8, e (QuotientGroup.mk' qf.ker x) = qf x := fun x => rfl
  have hcard : Nat.card (Q8 ⧸ qf.ker) = 4 := by
    rw [Nat.card_congr e.toEquiv]; simp [V4]
  have hsq : ∀ x : Q8 ⧸ qf.ker, x * x = 1 := by
    intro x
    apply e.injective
    rw [map_mul, map_one]
    exact (by decide : ∀ v : V4, v * v = 1) _
  have mem2 : ∀ a x : Q8 ⧸ qf.ker, x ∈ zpowers a → x = 1 ∨ x = a := by
    intro a x hx
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hx
    have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hsq a
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, h2, one_zpow]
    · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  have comm : ∀ a b : Q8 ⧸ qf.ker, a * b = b * a := by
    intro a b
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have hne : ∀ x : Q8, qf x ≠ 1 → QuotientGroup.mk' qf.ker x ≠ 1 := by
    intro x hx h
    apply hx
    rw [← he, h, map_one]
  have hAB : zpowers (QuotientGroup.mk' qf.ker qi) ⊓ zpowers (QuotientGroup.mk' qf.ker qj) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rcases mem2 _ _ h1 with h | h
    · exact h
    rcases mem2 _ _ h2 with h' | h'
    · exact h'
    have := congrArg e (h.symm.trans h')
    rw [he, he] at this
    exact absurd this (by decide)
  have hsup : zpowers (QuotientGroup.mk' qf.ker qi) ⊔ zpowers (QuotientGroup.mk' qf.ker qj) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have gen : ∀ v : V4, v = 1 ∨ v = qf qi ∨ v = qf qj ∨ v = qf qi * qf qj := by decide
    have hi : QuotientGroup.mk' qf.ker qi ∈ zpowers (QuotientGroup.mk' qf.ker qi) ⊔
        zpowers (QuotientGroup.mk' qf.ker qj) := Subgroup.mem_sup_left (mem_zpowers _)
    have hj : QuotientGroup.mk' qf.ker qj ∈ zpowers (QuotientGroup.mk' qf.ker qi) ⊔
        zpowers (QuotientGroup.mk' qf.ker qj) := Subgroup.mem_sup_right (mem_zpowers _)
    rcases gen (e x) with h | h | h | h
    · rw [e.map_eq_one_iff.1 h]; exact one_mem _
    · rw [← he] at h; rw [e.injective h]; exact hi
    · rw [← he] at h; rw [e.injective h]; exact hj
    · rw [← he, ← he, ← map_mul] at h; rw [e.injective h]; exact mul_mem hi hj
  have hNi : qf.ker ≤ zpowers qi := by
    intro x hx
    rcases (qf_ker x).1 hx with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers_iff.2 ⟨2, by decide⟩
  have himax : zpowers qi ≠ ⊥ := by
    rw [Ne, zpowers_eq_bot]; decide
  refine ⟨hcard, hsq, ⟨e⟩, ⟨?_, ?_, hAB, hsup, fun a _ b _ => comm a b, ?_, hNi, ?_, ?_⟩,
    q8_order_two, ?_, q8_no_v4, q8_mem, q8_meet, ?_, ?_⟩
  · rw [Ne, zpowers_eq_bot]; exact hne _ (by decide)
  · rw [Ne, zpowers_eq_bot]; exact hne _ (by decide)
  · exact (MonoidHom.map_zpowers _ _).symm
  · rw [← comap_inf, hAB, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  · rw [hsup, comap_top]
  · have : {v : V4 | v * v = 1 ∧ v ≠ 1} = (({1} : Finset V4)ᶜ : Set V4) := by
      ext v
      have : v * v = 1 := (by decide : ∀ v : V4, v * v = 1) v
      simp [this]
    rw [this, ← Finset.coe_compl, Set.ncard_coe_finset]; rfl
  · rintro ⟨H, h1, h2⟩
    have hH : H ≠ ⊥ := by
      rintro rfl
      rw [sup_bot_eq] at h2
      have : qj ∈ zpowers qi := h2 ▸ mem_top _
      obtain ⟨n, hn⟩ := mem_zpowers_iff.1 this
      have hc : Commute qj qi := hn ▸ (Commute.refl qi).zpow_left n
      exact absurd hc.eq (by decide)
    exact q8_meet _ _ himax hH h1
  · intro h
    obtain ⟨g, hg⟩ := h Q8 qf.ker V4 ⟨e.symm.toMonoidHom, e.symm.injective⟩
    exact q8_no_v4 g hg

lemma q8_normal (K : Subgroup Q8) : K.Normal := by
  refine ⟨fun k hk g => ?_⟩
  have key : ∀ g x : Q8, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := by decide
  rcases key g k with e | e <;> rw [e]
  · exact hk
  · exact inv_mem hk

abbrev C4 := Multiplicative (ZMod 4)

lemma mem_zpowers_involution {G : Type*} [Group G] (a x : G) (ha : a * a = 1) :
    x ∈ zpowers a ↔ x = 1 ∨ x = a := by
  constructor
  · intro hx
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hx
    have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact ha
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, h2, one_zpow]
    · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

/-- tech.lift-from-a-quotient.false-lift-an-element-of-the-same-order.witness -/
theorem c4_no_lift_of_order :
    (∃ (N : Subgroup C4) (_ : N.Normal) (a : C4),
      N = zpowers (a ^ 2) ∧ orderOf a = 4 ∧ orderOf (a : C4 ⧸ N) = 2 ∧
      (∀ x : C4, (x : C4 ⧸ N) = (a : C4 ⧸ N) ↔ x = a ∨ x = a ^ 3) ∧
      (∀ x : C4, (x : C4 ⧸ N) = (a : C4 ⧸ N) → orderOf x = 4) ∧
      ¬ ∃ x : C4, (x : C4 ⧸ N) = (a : C4 ⧸ N) ∧ orderOf x = 2) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 4 → ∀ (N : Subgroup G) [N.Normal] (g : G),
      (¬ ∃ x : G, (x : G ⧸ N) = g ∧ orderOf x = orderOf (g : G ⧸ N)) →
        Nat.card G = 4 ∧ Nat.card N = 2 ∧ IsCyclic G) ∧
    (∀ (N : Subgroup Q8) [N.Normal], (∀ x : Q8, x ∈ N ↔ x = 1 ∨ x = m1) →
      ∀ g ∈ ({qi, qj, qk} : Set Q8), orderOf (g : Q8 ⧸ N) = 2 ∧
        ∀ x : Q8, (x : Q8 ⧸ N) = g → orderOf x = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · let a : C4 := .ofAdd 1
    have ha : orderOf a = 4 := by
      rw [orderOf_ofAdd_eq_addOrderOf]; exact ZMod.addOrderOf_one 4
    have hmem : ∀ x : C4, x ∈ zpowers (a ^ 2) ↔ x = 1 ∨ x = a ^ 2 :=
      fun x => mem_zpowers_involution _ x (by decide)
    have hc : ∀ x : C4, (x : C4 ⧸ zpowers (a ^ 2)) = (a : C4 ⧸ zpowers (a ^ 2)) ↔
        x = a ∨ x = a ^ 3 := by
      intro x
      rw [QuotientGroup.eq, hmem]
      revert x; decide
    have h4 : ∀ x : C4, (x : C4 ⧸ zpowers (a ^ 2)) = (a : C4 ⧸ zpowers (a ^ 2)) → orderOf x = 4 := by
      intro x hx
      rcases (hc x).1 hx with rfl | rfl
      · exact ha
      · rw [orderOf_pow, ha]; decide
    refine ⟨zpowers (a ^ 2), inferInstance, a, rfl, ha, ?_, hc, h4, ?_⟩
    · apply orderOf_eq_prime
      · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact mem_zpowers _
      · rw [Ne, QuotientGroup.eq_one_iff, hmem]; decide
    · rintro ⟨x, hx, h2⟩
      rw [h4 x hx] at h2
      exact absurd h2 (by decide)
  · intro G _ _ hG N _ g hno
    have hbot : N ≠ ⊥ := by
      rintro rfl
      refine hno ⟨g, rfl, ?_⟩
      exact (orderOf_injective (QuotientGroup.quotientBot (G := G)).symm.toMonoidHom
        (MulEquiv.injective _) g).symm
    have htop : N ≠ ⊤ := by
      rintro rfl
      refine hno ⟨1, ?_, ?_⟩
      · rw [QuotientGroup.eq]; exact mem_top _
      · rw [orderOf_one, (QuotientGroup.eq_one_iff g).2 (mem_top _), orderOf_one]
    have h1 : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.2 hbot
    have h2 : Nat.card N * N.index = Nat.card G := N.card_mul_index
    have h3 : 1 < N.index := N.one_lt_index_of_ne_top htop
    have hN : Nat.card N = 2 ∧ Nat.card G = 4 := by
      have a1 : 2 * N.index ≤ Nat.card N * N.index := Nat.mul_le_mul_right _ h1
      have a2 : Nat.card N * 2 ≤ Nat.card N * N.index := Nat.mul_le_mul_left _ h3
      have : Nat.card N = 2 := by omega
      rw [this] at h2
      exact ⟨this, by omega⟩
    refine ⟨hN.2, hN.1, ?_⟩
    by_contra hcyc
    have hg1 : (g : G ⧸ N) ≠ 1 := by
      intro h
      refine hno ⟨1, ?_, ?_⟩
      · rw [h]; rfl
      · rw [h, orderOf_one, orderOf_one]
    have hdvd : orderOf g ∣ 2 ^ 2 := by
      have := orderOf_dvd_natCard g
      rwa [hN.2] at this
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    have hk2 : k ≠ 2 := by
      rintro rfl
      exact hcyc (isCyclic_of_orderOf_eq_card g (by rw [hk', hN.2]; rfl))
    have hgg : g ^ 2 = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.1
      rw [hk']
      exact pow_dvd_pow 2 (by omega : k ≤ 1) |>.trans (by norm_num)
    have hq : orderOf (g : G ⧸ N) = 2 :=
      orderOf_eq_prime (by rw [← QuotientGroup.mk_pow, hgg, QuotientGroup.mk_one]) hg1
    have hg2 : orderOf g = 2 :=
      orderOf_eq_prime hgg (fun h => hg1 (by rw [h, QuotientGroup.mk_one]))
    exact hno ⟨g, rfl, by rw [hg2, hq]⟩
  · intro N _ hN g hg
    have key : ∀ g : Q8, (g = qi ∨ g = qj ∨ g = qk) → (g ≠ 1 ∧ g ≠ m1) ∧
        (g * g = 1 ∨ g * g = m1) ∧
        ∀ x : Q8, (x⁻¹ * g = 1 ∨ x⁻¹ * g = m1) → x ^ 2 = m1 := by
      unfold qi qj qk; decide
    obtain ⟨k1, k2, k3⟩ := key g (by simpa using hg)
    constructor
    · apply orderOf_eq_prime
      · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hN, pow_two]; exact k2
      · rw [Ne, QuotientGroup.eq_one_iff, hN, not_or]; exact k1
    · intro x hx
      rw [QuotientGroup.eq, hN] at hx
      have h2 := k3 x hx
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, h2]; decide)
        (by rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, h2]; decide)

abbrev A4 := alternatingGroup (Fin 4)

def c123 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
  rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def d12 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
  rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

lemma card_A4 : Nat.card A4 = 12 := by
  have h := two_mul_nat_card_alternatingGroup (α := Fin 4)
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 4)] at h
  have : (Fintype.card (Fin 4)).factorial = 24 := by decide
  change 2 * Nat.card A4 = _ at h
  omega

lemma a4_no_six (K : Subgroup A4) : Nat.card K ≠ 6 := by
  intro h
  have hi : K.index = 2 := by
    have := K.card_mul_index
    rw [h, card_A4] at this
    omega
  have hsq : ∀ x : A4, x * x ∈ K := fun x => (mul_mem_iff_of_index_two hi).2 Iff.rfl
  have hsub : ((Finset.univ.image (fun x : A4 => x * x) : Finset A4) : Set A4) ⊆ (K : Set A4) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hsq x
  have h9 : (Finset.univ.image (fun x : A4 => x * x)).card = 9 := by decide
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, h9, ← Nat.card_coe_set_eq] at this
  change 9 ≤ Nat.card K at this
  omega

lemma index_two_of_card {G : Type*} [Group G] [Finite G] (K : Subgroup G)
    (h : Nat.card K * 2 = Nat.card G) : K.index = 2 := by
  have := K.card_mul_index
  rw [← h] at this
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this

lemma small_index_four (G : Type*) [Group G] [Finite G] (H : Subgroup G) (hH : H.index = 4)
    (hG : Nat.card G ≤ 12) (hA : ¬ Nonempty (G ≃* A4)) :
    ∃ K : Subgroup G, K.index = 2 ∧ H ≤ K := by
  have hc := H.card_mul_index
  rw [hH] at hc
  have hpos : 0 < Nat.card H := Nat.card_pos
  have h123 : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by omega
  rcases h123 with h | h | h
  · have hbot : H = ⊥ := H.eq_bot_of_card_eq h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [← hc, h]; decide)
    refine ⟨zpowers x, index_two_of_card _ ?_, hbot ▸ bot_le⟩
    rw [Nat.card_zpowers, hx]; omega
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨K, hK, hle⟩ := Sylow.exists_subgroup_card_pow_succ (G := G) (p := 2) (n := 1)
      (by rw [← hc, h]; decide) (H := H) (by rw [h]; rfl)
    refine ⟨K, index_two_of_card _ ?_, hle⟩
    rw [hK, ← hc, h]; rfl
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h12 : Nat.card G = 12 := by omega
    have hfac : 3 ^ (Nat.card G).factorization 3 = 3 := by
      have : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12:ℕ) = 3 * 4 from rfl, Nat.factorization_mul (by decide) (by decide),
          add_apply, Nat.prime_three.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by decide)]
      rw [h12, this, pow_one]
    obtain ⟨P, hPH⟩ : ∃ P : Sylow 3 G, (P : Subgroup G) = H :=
      ⟨Sylow.ofCard H (by rw [h, hfac]), Sylow.coe_ofCard H _⟩
    have hnorm : H.Normal := by
      by_contra hn
      apply hA
      subst hPH
      have hn4 : Nat.card (Sylow 3 G) = 4 := by
        have hd : Nat.card (Sylow 3 G) ∣ 4 := by
          have := P.card_dvd_index
          rwa [hH] at this
        have hmod := card_sylow_modEq_one 3 G
        have hne : Nat.card (Sylow 3 G) ≠ 1 := by
          intro h1
          have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.1 h1).1
          exact hn (Sylow.normal_of_subsingleton P)
        have hle := Nat.le_of_dvd (by decide) hd
        have hpos' : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
        unfold Nat.ModEq at hmod
        interval_cases hk : Nat.card (Sylow 3 G) <;> omega
      let f : G →* Equiv.Perm (Sylow 3 G) := MulAction.toPermHom G (Sylow 3 G)
      have hker : f.ker ≤ (P : Subgroup G) := by
        intro g hg
        have hg' : g • P = P := by
          rw [MonoidHom.mem_ker] at hg
          exact Equiv.congr_fun hg P
        rw [Sylow.smul_eq_iff_mem_normalizer] at hg'
        have hNi : (normalizer ((P : Subgroup G) : Set G)).index = 4 := by
          rw [← hn4]; exact P.card_eq_index_normalizer.symm
        have hNc : Nat.card (normalizer ((P : Subgroup G) : Set G)) = 3 := by
          have := (normalizer ((P : Subgroup G) : Set G)).card_mul_index
          rw [hNi, h12] at this
          omega
        have heq : (P : Subgroup G) = normalizer ((P : Subgroup G) : Set G) :=
          eq_of_le_of_card_ge le_normalizer (by rw [hNc, h])
        rw [heq]
        exact hg'
      have hinj : Function.Injective f := by
        rw [← MonoidHom.ker_eq_bot_iff]
        have hd : Nat.card f.ker ∣ 3 := by
          have := card_dvd_of_le hker
          rwa [h] at this
        rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h3
        · exact f.ker.eq_bot_of_card_eq h1
        · have : f.ker = (P : Subgroup G) := eq_of_le_of_card_ge hker (by rw [h, h3])
          exact absurd (this ▸ (inferInstance : f.ker.Normal)) hn
      have : Finite (Sylow 3 G) := inferInstance
      let σ : Sylow 3 G ≃ Fin 4 := Finite.equivFinOfCardEq hn4
      let f' : G →* Equiv.Perm (Fin 4) := (σ.permCongrHom).toMonoidHom.comp f
      have hf' : Function.Injective f' := σ.permCongrHom.injective.comp hinj
      let e1 := MonoidHom.ofInjective hf'
      have hr : f'.range.index = 2 := by
        have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
          rw [Nat.card_perm, Nat.card_eq_fintype_card]; rfl
        have := f'.range.card_mul_index
        rw [← Nat.card_congr e1.toEquiv, h12, h24] at this
        omega
      have hra : f'.range = alternatingGroup (Fin 4) := Equiv.Perm.eq_alternatingGroup_of_index_eq_two hr
      exact ⟨e1.trans (MulEquiv.subgroupCongr hra)⟩
    have h4 : Nat.card (G ⧸ H) = 4 := hH
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ H) 2 (by rw [h4]; decide)
    refine ⟨(zpowers x).comap (QuotientGroup.mk' H), ?_, ?_⟩
    · rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective H)]
      apply index_two_of_card
      rw [Nat.card_zpowers, hx, h4]
    · intro y hy
      rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).2 hy]
      exact one_mem _

/-- tech.lift-from-a-quotient.false-lift-over-a-subgroup-that-is-not-normal.witness -/
theorem a4_no_index_two_over :
    ((zpowers c123).index = 4 ∧ (¬ ∃ K : Subgroup A4, K.index = 2 ∧ zpowers c123 ≤ K) ∧
      (∀ K : Subgroup A4, Nat.card K ≠ 6) ∧ ¬ (zpowers c123).Normal ∧
      d12 * c123 * d12⁻¹ ∉ zpowers c123 ∧ (zpowers c123).normalCore = ⊥ ∧
      Nonempty (A4 ⧸ (zpowers c123).normalCore ≃* A4)) ∧
    (¬ ∀ (G : Type) [Group G] (H : Subgroup G), H.index = 4 → ∃ K : Subgroup G, K.index = 2 ∧ H ≤ K) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H.index = 4 → Nat.card G ≤ 12 →
      ¬ Nonempty (G ≃* A4) → ∃ K : Subgroup G, K.index = 2 ∧ H ≤ K) := by
  have ho : orderOf c123 = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hH : Nat.card (zpowers c123) = 3 := by rw [Nat.card_zpowers, ho]
  have hidx : (zpowers c123).index = 4 := by
    have := (zpowers c123).card_mul_index
    rw [hH, card_A4] at this
    omega
  have hno : ¬ ∃ K : Subgroup A4, K.index = 2 ∧ zpowers c123 ≤ K := by
    rintro ⟨K, hK, _⟩
    have := K.card_mul_index
    rw [hK, card_A4] at this
    exact a4_no_six K (by omega)
  have hconj : d12 * c123 * d12⁻¹ ∉ zpowers c123 := by
    rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, ho]
    decide
  have hnn : ¬ (zpowers c123).Normal := fun h => hconj (h.conj_mem _ (mem_zpowers _) _)
  have hcore : (zpowers c123).normalCore = ⊥ := by
    have hd : Nat.card (zpowers c123).normalCore ∣ 3 := hH ▸ card_dvd_of_le (normalCore_le _)
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h3
    · exact eq_bot_of_card_eq _ h1
    · have : (zpowers c123).normalCore = zpowers c123 :=
        eq_of_le_of_card_ge (normalCore_le _) (by rw [hH, h3])
      exact absurd (this ▸ normalCore_normal (zpowers c123)) hnn
  refine ⟨⟨hidx, hno, a4_no_six, hnn, hconj, hcore, ?_⟩, ?_, ?_⟩
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq hcore).trans QuotientGroup.quotientBot⟩
  · intro h
    exact hno (h A4 _ hidx)
  · intro G _ _ H h1 h2 h3
    exact small_index_four G H h1 h2 h3

abbrev D4 := DihedralGroup 4
abbrev D6 := DihedralGroup 6
open DihedralGroup (r sr)

def par (n : ℕ) (h : 2 ∣ n) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | .r i => .ofAdd (ZMod.castHom h (ZMod 2) i)
    | .sr i => .ofAdd (ZMod.castHom h (ZMod 2) i)
  map_one' := by
    change Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) 0) = 1
    rw [map_zero]; rfl
  map_mul' x y := by
    have neg : ∀ a b : ZMod 2, a - b = b + a := by decide
    have neg' : ∀ a b : ZMod 2, a - b = a + b := by decide
    rcases x with i | i <;> rcases y with j | j
    · change Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) (i + j)) = _
      rw [map_add]; rfl
    · change Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) (j - i)) = _
      rw [map_sub, neg]; rfl
    · change Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) (i + j)) = _
      rw [map_add]; rfl
    · change Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) (j - i)) = _
      rw [map_sub, neg]; rfl

lemma par6_iff : ∀ x : D6, par 6 (dvd_mul_right 2 3) x = 1 ↔
    x = 1 ∨ x = r 2 ∨ x = r 4 ∨ x = sr 0 ∨ x = sr 4 ∨ x = sr 2 := by decide

def act3 : D6 →* Equiv.Perm (Fin 3) where
  toFun x := match x with
    | .r i => Equiv.subRight (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) i : Fin 3)
    | .sr i => Equiv.subLeft (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) i : Fin 3)
  map_one' := by decide
  map_mul' := by decide

lemma par6_act3 : ∀ x : D6, par 6 (dvd_mul_right 2 3) x = 1 → act3 x = 1 → x = 1 := by decide

lemma sylow_small {N : Type*} [Group N] [Finite N] (hN : Nat.card N ≤ 5) {p : ℕ} [Fact p.Prime]
    (P : Sylow p N) : (P : Subgroup N) = ⊥ ∨ (P : Subgroup N) = ⊤ := by
  have hp : p.Prime := Fact.out
  have hc := P.card_eq_multiplicity
  by_cases hd : p ∣ Nat.card N
  · right
    apply eq_top_of_card_eq
    have hpos : 0 < Nat.card N := Nat.card_pos
    have hle := Nat.le_of_dvd hpos hd
    have h2 := hp.two_le
    have key : Nat.card N = p ∨ (p = 2 ∧ Nat.card N = 4) := by
      obtain ⟨k, hk⟩ := hd
      have hk2 : k ≤ 2 := by
        by_contra h
        have : 2 * 3 ≤ p * k := Nat.mul_le_mul h2 (by omega)
        omega
      interval_cases k
      · omega
      · left; omega
      · right; omega
    rcases key with h | ⟨rfl, h⟩
    · rw [hc, h, hp.factorization_self, pow_one]
    · rw [hc, h, show (4 : ℕ) = 2 ^ 2 from rfl, Nat.Prime.factorization_pow Nat.prime_two,
        Finsupp.single_eq_same]
  · left
    apply eq_bot_of_card_eq
    rw [hc, Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]

lemma proper_card {G : Type*} [Group G] [Finite G] (N : Subgroup G) (h : N ≠ ⊤) :
    Nat.card N * N.index = Nat.card G ∧ 2 ≤ N.index ∧ Nat.card N * 2 ≤ Nat.card G := by
  have h1 := N.card_mul_index
  have h2 : 1 < N.index := N.one_lt_index_of_ne_top h
  have h3 : Nat.card N * 2 ≤ Nat.card N * N.index := Nat.mul_le_mul_left _ h2
  exact ⟨h1, h2, by omega⟩

lemma not_normal_of_conj {G : Type*} [Group G] {H : Subgroup G} (g x : G) (hx : x ∈ H)
    (h : g * x * g⁻¹ ∉ H) : ¬ H.Normal := fun n => h (n.conj_mem x hx g)

lemma sylow_of_card {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (H : Subgroup G)
    (m : ℕ) (hm : ¬ p ∣ m) (hm0 : m ≠ 0) (hH : Nat.card H = p) (hG : Nat.card G = p * m) :
    ∃ Q : Sylow p G, (Q : Subgroup G) = H := by
  have hp : p.Prime := Fact.out
  have hf : (p * m).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hm0, add_apply, hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hm]
  exact ⟨Sylow.ofCard H (by rw [hH, hG, hf, pow_one]), Sylow.coe_ofCard H _⟩

/-- tech.pass-through-a-characteristic-subgroup.false-a-chosen-subgroup-will-do.witness -/
theorem chosen_sylow_not_normal :
    (∃ (N : Subgroup D6) (_ : N.Normal) (P : Sylow 2 N),
      (∀ x : D6, x ∈ N ↔ x = 1 ∨ x = r 2 ∨ x = r 4 ∨ x = sr 0 ∨ x = sr 4 ∨ x = sr 2) ∧
      Nat.card D6 = 12 ∧ N.index = 2 ∧ Nonempty (N ≃* Equiv.Perm (Fin 3)) ∧
      (∀ x : N, x ∈ (P : Subgroup N) ↔ x = 1 ∨ (x : D6) = sr 0) ∧
      r 1 * sr 0 * (r 1)⁻¹ = (sr 4 : D6) ∧ (r 2 * sr 0 : D6) = sr 4 ∧
      ¬ ((P : Subgroup N).map N.subtype).Normal ∧
      ∃ P' : Sylow 2 N, ∀ x : N, x ∈ (P' : Subgroup N) ↔ x = 1 ∨ (x : D6) = sr 4) ∧
    (∃ P : Sylow 3 A4, (P : Subgroup A4) = zpowers c123 ∧
      ¬ ((P : Subgroup A4).map A4.subtype).Normal) ∧
    (∃ P : Sylow 2 (Equiv.Perm (Fin 3)), (P : Subgroup (Equiv.Perm (Fin 3))) = zpowers (Equiv.swap (0 : Fin 3) 1) ∧
      ¬ (P : Subgroup (Equiv.Perm (Fin 3))).Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → ∀ (N : Subgroup G) [N.Normal],
      N ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p N), ((P : Subgroup N).map N.subtype).Normal) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (P : Sylow 2 N),
      ((P : Subgroup N).map N.subtype).Normal) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N : Subgroup D6 := (par 6 (dvd_mul_right 2 3)).ker
  have hmemN : ∀ x : D6, x ∈ N ↔ x = 1 ∨ x = r 2 ∨ x = r 4 ∨ x = sr 0 ∨ x = sr 4 ∨ x = sr 2 := by
    intro x
    exact par6_iff x
  have hsurj : Function.Surjective (par 6 (dvd_mul_right 2 3)) := by
    unfold Function.Surjective; decide
  have h12 : Nat.card D6 = 12 := by rw [DihedralGroup.nat_card]
  have hidx : N.index = 2 := by
    rw [index_ker, MonoidHom.range_eq_top.2 hsurj, card_top]; simp
  have hN6 : Nat.card N = 6 := by
    have := N.card_mul_index
    rw [hidx, h12] at this
    omega
  let f : N →* Equiv.Perm (Fin 3) := act3.comp N.subtype
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x, hx⟩ h
    exact Subtype.ext (par6_act3 x hx h)
  have hfbij : Function.Bijective f := by
    have : Fintype N := Fintype.ofFinite N
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, ?_⟩
    rw [← Nat.card_eq_fintype_card, hN6]; rfl
  have mk : ∀ (t : D6) (ht : t ∈ N), t * t = 1 → t ≠ 1 →
      ∃ P : Sylow 2 N, ∀ x : N, x ∈ (P : Subgroup N) ↔ x = 1 ∨ (x : D6) = t := by
    intro t ht h2 h1
    let u : N := ⟨t, ht⟩
    have huu : u * u = 1 := Subtype.ext h2
    have hu : orderOf u = 2 := orderOf_eq_prime (by rw [pow_two]; exact huu)
      (fun h => h1 (congrArg Subtype.val h))
    obtain ⟨Q, hQ⟩ := sylow_of_card (p := 2) (zpowers u) 3 (by decide) (by decide)
      (by rw [Nat.card_zpowers, hu]) hN6
    refine ⟨Q, fun x => ?_⟩
    rw [hQ, mem_zpowers_involution u x huu, Subtype.ext_iff (a1 := x) (a2 := u)]
  have hsr0 : (sr 0 : D6) ∈ N := (hmemN _).2 (by decide)
  have hsr4 : (sr 4 : D6) ∈ N := (hmemN _).2 (by decide)
  obtain ⟨P, hP⟩ := mk (sr 0) hsr0 (by decide) (by decide)
  have hPn : ¬ ((P : Subgroup N).map N.subtype).Normal := by
    refine not_normal_of_conj (r 1) (sr 0) ⟨⟨sr 0, hsr0⟩, (hP _).2 (Or.inr rfl), rfl⟩ ?_
    rintro ⟨y, hy, hy'⟩
    rcases (hP y).1 hy with rfl | h
    · change (1 : D6) = _ at hy'
      exact absurd hy' (by decide)
    · change (y : D6) = _ at hy'
      rw [h] at hy'
      exact absurd hy' (by decide)
  have wit : ∃ (N : Subgroup D6) (_ : N.Normal) (P : Sylow 2 N),
      (∀ x : D6, x ∈ N ↔ x = 1 ∨ x = r 2 ∨ x = r 4 ∨ x = sr 0 ∨ x = sr 4 ∨ x = sr 2) ∧
      Nat.card D6 = 12 ∧ N.index = 2 ∧ Nonempty (N ≃* Equiv.Perm (Fin 3)) ∧
      (∀ x : N, x ∈ (P : Subgroup N) ↔ x = 1 ∨ (x : D6) = sr 0) ∧
      r 1 * sr 0 * (r 1)⁻¹ = (sr 4 : D6) ∧ (r 2 * sr 0 : D6) = sr 4 ∧
      ¬ ((P : Subgroup N).map N.subtype).Normal ∧
      ∃ P' : Sylow 2 N, ∀ x : N, x ∈ (P' : Subgroup N) ↔ x = 1 ∨ (x : D6) = sr 4 :=
    ⟨N, inferInstance, P, hmemN, h12, hidx, ⟨MulEquiv.ofBijective f hfbij⟩, hP, by decide,
      by decide, hPn, mk (sr 4) hsr4 (by decide) (by decide)⟩
  refine ⟨wit, ?_, ?_, ?_, ?_⟩
  · have ho : orderOf c123 = 3 := orderOf_eq_prime (by decide) (by decide)
    obtain ⟨Q, hQ⟩ := sylow_of_card (p := 3) (zpowers c123) 4 (by decide) (by decide)
      (by rw [Nat.card_zpowers, ho]) card_A4
    refine ⟨Q, hQ, ?_⟩
    rw [hQ]
    refine not_normal_of_conj (Equiv.swap 0 3) (Equiv.swap 0 1 * Equiv.swap 1 2)
      ⟨c123, mem_zpowers _, rfl⟩ ?_
    rintro ⟨y, hy, hy'⟩
    have ho' : orderOf c123 = 3 := ho
    rw [SetLike.mem_coe, ← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, ho'] at hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_range] at hn
    interval_cases n <;> exact absurd hy' (by decide)
  · have h2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 2 * 3 := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card]; rfl
    obtain ⟨Q, hQ⟩ := sylow_of_card (p := 2) (zpowers (Equiv.swap (0 : Fin 3) 1)) 3 (by decide)
      (by decide) (by rw [Nat.card_zpowers, h2]) h6
    refine ⟨Q, hQ, ?_⟩
    rw [hQ]
    refine not_normal_of_conj (Equiv.swap 1 2) (Equiv.swap 0 1) (mem_zpowers _) ?_
    rw [mem_zpowers_involution _ _ (by decide)]
    decide
  · intro G _ _ hG N _ hN p _ P
    have h5 : Nat.card N ≤ 5 := by
      have := (proper_card N hN).2.2
      omega
    rcases sylow_small h5 P with h | h
    · rw [h, Subgroup.map_bot]; infer_instance
    · rw [h, ← MonoidHom.range_eq_map, range_subtype]; infer_instance
  · intro h
    obtain ⟨N, _, P, _, _, _, _, _, _, _, hn, _⟩ := wit
    exact hn (h D6 N P)

lemma normal_of_top {G : Type*} [Group G] {N K : Subgroup G} (hN : N = ⊤) (hK : K ≤ N)
    (hn : (K.subgroupOf N).Normal) : K.Normal := by
  subst hN
  refine ⟨fun k hk g => ?_⟩
  exact hn.conj_mem ⟨k, mem_top _⟩ hk ⟨g, mem_top _⟩

lemma normal_of_prime {G : Type*} [Group G] [Finite G] {N K : Subgroup G} [N.Normal] (hK : K ≤ N)
    (h : Nat.card N = 1 ∨ (Nat.card N).Prime) : K.Normal := by
  have hd := card_dvd_of_le hK
  have : Nat.card K = 1 ∨ Nat.card K = Nat.card N := by
    rcases h with h | h
    · rw [h] at hd; exact Or.inl (Nat.dvd_one.1 hd)
    · exact (Nat.dvd_prime h).1 hd
  rcases this with h1 | h1
  · rw [eq_bot_of_card_eq K h1]; infer_instance
  · rw [eq_of_le_of_card_ge hK h1.ge]; infer_instance

lemma order_eight {G : Type*} [Group G] [Finite G] (h8 : Nat.card G = 8) (N : Subgroup G)
    [hchar : N.Characteristic] (hN : Nat.card N = 4) (K : Subgroup G) (hKN : K ≤ N)
    (hK : Nat.card K = 2) : K.Normal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨k, hkK⟩, hk1, huniv⟩ := (Nat.card_eq_two_iff' (1 : K)).1 hK
  have hk1' : k ≠ 1 := fun h => hk1 (Subtype.ext h)
  have hKmem : ∀ y ∈ K, y = 1 ∨ y = k := by
    intro y hy
    by_cases h : y = 1
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val (huniv ⟨y, hy⟩ (fun h' => h (congrArg Subtype.val h'))))
  have hkk : k * k = 1 := by
    rcases hKmem _ (K.mul_mem hkK hkK) with h | h
    · exact h
    · exact absurd (mul_eq_left.1 h) hk1'
  have hcentral : ∀ g : G, g * k * g⁻¹ = k := by
    intro g
    by_contra hg
    have hkN : k ∈ N := hKN hkK
    have hNn : N.Normal := inferInstance
    have habN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
      have : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hN
      intro a ha b hb
      exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : N) ⟨b, hb⟩)
    obtain ⟨k', hk'⟩ : ∃ k', k' = g * k * g⁻¹ := ⟨_, rfl⟩
    have hk'N : k' ∈ N := hk' ▸ hNn.conj_mem k hkN g
    have hgN : g ∉ N := fun h => hg (by rw [habN g h k hkN]; group)
    have hNi : N.index = 2 := by
      have := N.card_mul_index
      rw [hN, h8] at this
      omega
    have hg2 : g * g ∈ N := (mul_mem_iff_of_index_two hNi).2 Iff.rfl
    have hk'k' : k' * k' = 1 := by
      rw [hk', show g * k * g⁻¹ * (g * k * g⁻¹) = g * (k * k) * g⁻¹ by group, hkk]; group
    have hkk' : k * k' = k' * k := habN _ hkN _ hk'N
    have hgk' : g * k' * g⁻¹ = k := by
      rw [hk', show g * (g * k * g⁻¹) * g⁻¹ = (g * g) * k * (g * g)⁻¹ by group,
        habN _ hg2 k hkN]
      group
    have hz1 : k * k' ≠ 1 := by
      intro h
      apply hg
      rw [← hk']
      calc k' = (k * k) * k' := by rw [hkk, one_mul]
        _ = k := by rw [mul_assoc, h, mul_one]
    have hzk : k * k' ≠ k := fun h => by
      have : k' = 1 := mul_eq_left.1 h
      apply hk1'
      rw [this] at hgk'
      simpa using hgk'.symm
    have hzN : k * k' ∈ N := N.mul_mem hkN hk'N
    have hzz : (k * k') * (k * k') = 1 := by
      calc (k * k') * (k * k') = k * (k' * k) * k' := by group
        _ = (k * k) * (k' * k') := by rw [← hkk']; group
        _ = 1 := by rw [hkk, hk'k', mul_one]
    obtain ⟨x, hxN, hxx, hxk⟩ : ∃ x, x ∉ N ∧ x * x = 1 ∧ x * k * x⁻¹ = k' := by
      by_cases h1 : g * g = 1
      · exact ⟨g, hgN, h1, hk'.symm⟩
      have hcomm : g * (g * g) * g⁻¹ = g * g := by group
      have hNeq : ∀ y ∈ N, y = 1 ∨ y = k ∨ y = k' ∨ y = k * k' := by
        intro y hy
        classical
        have : Fintype N := Fintype.ofFinite N
        let S : Finset G := {1, k, k', k * k'}
        have hk'1 : k' ≠ 1 := fun h => by
          apply hk1'; rw [h] at hgk'; simpa using hgk'.symm
        have hk'k : k' ≠ k := fun h => hg (hk' ▸ h)
        have hzk' : k * k' ≠ k' := fun h => hk1' (mul_eq_right.1 h)
        have hS : S.card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using Ne.symm hzk'
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨Ne.symm hk'k, Ne.symm hzk⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨Ne.symm hk1', Ne.symm hk'1, Ne.symm hz1⟩
        have hsub : (S : Set G) ⊆ (N : Set G) := by
          intro s hs
          simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hs
          rcases hs with rfl | rfl | rfl | rfl
          exacts [N.one_mem, hkN, hk'N, hzN]
        have : (S : Set G) = (N : Set G) := by
          refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
          rw [Set.ncard_coe_finset, hS, ← Nat.card_coe_set_eq]
          exact hN.le
        have : y ∈ (S : Set G) := this ▸ hy
        simpa [S] using this
      have hgz : g * g = k * k' := by
        rcases hNeq _ hg2 with h | h | h | h
        · exact absurd h h1
        · rw [h] at hcomm
          exact absurd hcomm hg
        · rw [h] at hcomm
          exact absurd (hcomm.symm.trans hgk') (fun e => hg (hk'.symm.trans e))
        · exact h
      refine ⟨g * k, fun h => hgN ?_, ?_, ?_⟩
      · exact (N.mul_mem_cancel_right hkN).1 h
      · calc (g * k) * (g * k) = (g * k * g⁻¹) * (g * g) * k := by group
          _ = k' * (k * k') * k := by rw [← hk', hgz]
          _ = (k' * k) * (k' * k) := by group
          _ = 1 := by rw [← hkk', hzz]
      · rw [hk']; group
    have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hxx
    obtain ⟨a, ha⟩ : ∃ a, a = x * k := ⟨_, rfl⟩
    have haa : a * a = k * k' := by
      rw [ha, show x * k * (x * k) = (x * k * x⁻¹) * k by rw [hxi]; group, hxk, ← hkk']
    have ha4 : orderOf a = 4 := by
      refine orderOf_eq_prime_pow (p := 2) (n := 1) (by rw [pow_one, pow_two, haa]; exact hz1) ?_
      rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, pow_two, pow_two, haa, hzz]
    have hxax : x * a * x⁻¹ = a⁻¹ := by
      rw [ha, mul_inv_rev, inv_eq_of_mul_eq_one_right hkk, hxi,
        show x * (x * k) * x = (x * x) * (k * x) by group, hxx, one_mul]
    have hane : a⁻¹ ≠ a := by
      intro h
      apply hz1
      rw [← haa]
      nth_rewrite 1 [← h]
      group
    have hxA : x ∉ zpowers a := by
      intro h
      obtain ⟨n, hn⟩ := mem_zpowers_iff.1 h
      apply hane
      have hc : Commute x a := hn ▸ (Commute.refl a).zpow_left n
      rw [← hxax, hc.eq]; group
    have hAi : (zpowers a).index = 2 := by
      have := (zpowers a).card_mul_index
      rw [Nat.card_zpowers, ha4, h8] at this
      omega
    have hout : ∀ y, y ∉ zpowers a → a * y = y * a⁻¹ := by
      intro y hy
      have hb : x⁻¹ * y ∈ zpowers a := by
        rw [mul_mem_iff_of_index_two hAi, inv_mem_iff]
        exact iff_of_false hxA hy
      obtain ⟨n, hn⟩ := mem_zpowers_iff.1 hb
      have hy' : y = x * a ^ n := by rw [hn]; group
      have h1 : a * x = x * a⁻¹ := by
        have : x * a⁻¹ * x⁻¹ = a := by
          have := congrArg Inv.inv hxax
          simpa [mul_assoc] using this
        calc a * x = (x * a⁻¹ * x⁻¹) * x := by rw [this]
          _ = x * a⁻¹ := by group
      rw [hy', ← mul_assoc, h1, mul_assoc, mul_assoc,
        ((Commute.refl a).inv_left.zpow_right n).eq]
    have hin : ∀ y ∈ zpowers a, a * y = y * a := by
      intro y hy
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hy
      exact ((Commute.refl a).zpow_right n).eq
    classical
    let φ : G → G := fun y => if y ∈ zpowers a then y else y * a
    have hφ1 : ∀ y ∈ zpowers a, φ y = y := fun y hy => ite_eq_left hy
    have hφ2 : ∀ y, y ∉ zpowers a → φ y = y * a := fun y hy => ite_eq_right hy
    have haA : a ∈ zpowers a := mem_zpowers a
    have hmul : ∀ y z, φ (y * z) = φ y * φ z := by
      intro y z
      have hyz := mul_mem_iff_of_index_two hAi (a := y) (b := z)
      by_cases hy : y ∈ zpowers a <;> by_cases hz : z ∈ zpowers a
      · rw [hφ1 _ (hyz.2 (iff_of_true hy hz)), hφ1 _ hy, hφ1 _ hz]
      · rw [hφ2 _ (fun h => hz ((hyz.1 h).1 hy)), hφ1 _ hy, hφ2 _ hz, mul_assoc]
      · rw [hφ2 _ (fun h => hy ((hyz.1 h).2 hz)), hφ2 _ hy, hφ1 _ hz, mul_assoc, ← hin z hz,
          mul_assoc]
      · rw [hφ1 _ (hyz.2 (iff_of_false hy hz)), hφ2 _ hy, hφ2 _ hz, mul_assoc y a, ← mul_assoc a z,
          hout z hz]
        group
    have hinj : Function.Injective φ := by
      apply (injective_iff_map_eq_one (MonoidHom.mk' φ hmul)).2
      intro y hy
      change φ y = 1 at hy
      by_cases h : y ∈ zpowers a
      · rwa [hφ1 _ h] at hy
      · rw [hφ2 _ h] at hy
        exact absurd (by rw [eq_inv_of_mul_eq_one_left hy]; exact inv_mem haA) h
    let α : G ≃* G := MulEquiv.ofBijective (MonoidHom.mk' φ hmul)
      ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
    have hαk : φ k ∈ N := by
      have h := characteristic_iff_le_comap.1 hchar α hkN
      exact h
    have hka : k = x * a := by rw [ha, ← mul_assoc, hxx, one_mul]
    have hkA : k ∉ zpowers a := by
      intro h
      apply hxA
      have : x = a * k⁻¹ := by rw [ha]; group
      rw [this]
      exact mul_mem haA (inv_mem h)
    rw [hφ2 _ hkA] at hαk
    have : k * a = x * (k * k') := by rw [← haa, ← mul_assoc, ← hka]
    rw [this] at hαk
    exact hxN ((N.mul_mem_cancel_right hzN).1 hαk)
  refine ⟨fun y hy g => ?_⟩
  rcases hKmem y hy with rfl | rfl
  · simp
  · rw [hcentral g]; exact hkK

lemma char_no_witness (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 12) (N K : Subgroup G)
    [hchar : N.Characteristic] (hK : K ≤ N) (hn : (K.subgroupOf N).Normal) : K.Normal := by
  by_cases hN : N = ⊤
  · exact normal_of_top hN hK hn
  obtain ⟨h1, h2, h3⟩ := proper_card N hN
  have h5 : Nat.card N ≤ 5 := by omega
  have hpos : 0 < Nat.card N := Nat.card_pos
  have hcases : Nat.card N = 1 ∨ (Nat.card N).Prime ∨ Nat.card N = 4 := by
    have : ∀ m ≤ 5, 0 < m → m = 1 ∨ m.Prime ∨ m = 4 := by decide
    exact this _ h5 hpos
  rcases hcases with h | h | h4
  · exact normal_of_prime hK (Or.inl h)
  · exact normal_of_prime hK (Or.inr h)
  have h8 : Nat.card G = 8 := by
    rw [h4] at h1 h3
    omega
  have hd := card_dvd_of_le hK
  rw [h4] at hd
  have hle := Nat.le_of_dvd (by decide) hd
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have : Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 4 := by
    have : ∀ m ≤ 4, 0 < m → m ∣ 4 → m = 1 ∨ m = 2 ∨ m = 4 := by decide
    exact this _ hle hKpos hd
  rcases this with h | h | h
  · rw [eq_bot_of_card_eq K h]; infer_instance
  · exact order_eight h8 N h4 K hK h
  · rw [eq_of_le_of_card_ge hK (by rw [h, h4])]; infer_instance

/-- the automorphism of D4 with r to r and s to rs -/
def swapV : D4 ≃* D4 where
  toFun x := match x with
    | .r i => .r i
    | .sr i => .sr (i - 1)
  invFun x := match x with
    | .r i => .r i
    | .sr i => .sr (i + 1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

lemma d4_characteristic (H : Subgroup D4) : H.Characteristic ↔
    H = ⊥ ∨ H = center D4 ∨ H = zpowers (r 1) ∨ H = ⊤ := by
  have rot : ∀ x : D4, x ∈ zpowers (r 1 : D4) ↔ ∃ i, x = r i := by
    intro x
    constructor
    · intro hx
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hx
      exact ⟨n, DihedralGroup.r_one_zpow n⟩
    · rintro ⟨i, rfl⟩
      refine mem_zpowers_iff.2 ⟨i.val, ?_⟩
      rw [zpow_natCast, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
  have hcen : center D4 = zpowers (r 2 : D4) := by
    ext x
    rw [mem_center_iff, mem_zpowers_involution _ _ (by decide)]
    revert x; decide
  constructor
  · intro hc
    have fix : ∀ φ : D4 ≃* D4, ∀ x ∈ H, φ x ∈ H := fun φ x hx =>
      characteristic_iff_le_comap.1 hc φ hx
    by_cases hs : ∃ i, (sr i : D4) ∈ H
    · right; right; right
      obtain ⟨i, hi⟩ := hs
      have hr1 : (r 1 : D4) ∈ H := by
        have := H.mul_mem (fix swapV _ hi) hi
        have e : ∀ i : ZMod 4, swapV (sr i) * sr i = r 1 := by decide
        rwa [e] at this
      rw [eq_top_iff]
      intro x _
      have hrot : ∀ j, (r j : D4) ∈ H := fun j =>
        (zpowers_le.2 hr1) ((rot _).2 ⟨j, rfl⟩)
      rcases x with j | j
      · exact hrot j
      · have := H.mul_mem hi (hrot (j - i))
        rwa [DihedralGroup.sr_mul_r, add_sub_cancel] at this
    · have hrot : ∀ x ∈ H, ∃ i, x = r i := by
        rintro (i | i) hx
        · exact ⟨i, rfl⟩
        · exact absurd ⟨i, hx⟩ hs
      by_cases h1 : (r 1 : D4) ∈ H
      · right; right; left
        refine le_antisymm (fun x hx => (rot x).2 (hrot x hx)) (zpowers_le.2 h1)
      have h3 : (r 3 : D4) ∉ H := fun h => by
        have := H.mul_mem (H.mul_mem h h) h
        exact h1 ((show (r 3 * r 3 * r 3 : D4) = r 1 by decide) ▸ this)
      have hsmall : ∀ x ∈ H, x = 1 ∨ x = r 2 := by
        intro x hx
        obtain ⟨i, rfl⟩ := hrot x hx
        have : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
        rcases this i with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hx h1
        · exact Or.inr rfl
        · exact absurd hx h3
      by_cases h2 : (r 2 : D4) ∈ H
      · right; left
        rw [hcen]
        refine le_antisymm (fun x hx => ?_) (zpowers_le.2 h2)
        rw [mem_zpowers_involution _ _ (by decide)]
        exact hsmall x hx
      · left
        rw [eq_bot_iff]
        intro x hx
        rcases hsmall x hx with rfl | rfl
        · exact one_mem _
        · exact absurd hx h2
  · rintro (rfl | rfl | rfl | rfl)
    · infer_instance
    · infer_instance
    · rw [characteristic_iff_le_comap]
      intro φ
      rw [zpowers_le, mem_comap, rot]
      have key : ∀ y : D4, y ^ 2 ≠ 1 → ∃ i, y = r i := by decide
      refine key _ (fun h => ?_)
      have h' : (r 1 : D4) ^ 2 = 1 := φ.injective (by rw [map_one, map_pow]; exact h)
      exact absurd h' (by decide)
    · infer_instance

abbrev sq1 : Subgroup A4 where
  carrier := {x | x * x = 1}
  one_mem' := one_mul 1
  mul_mem' {a b} ha hb := by
    have key : ∀ a b : A4, a * a = 1 → b * b = 1 → (a * b) * (a * b) = 1 := by decide
    exact key a b ha hb
  inv_mem' {a} ha := by
    have h : a * a = 1 := ha
    change a⁻¹ * a⁻¹ = 1
    rw [← mul_inv_rev, h, inv_one]

/-- tech.pass-through-a-characteristic-subgroup.false-normal-in-the-middle-will-do.witness -/
theorem normal_in_normal_not_normal :
    (∃ (N : Subgroup D4) (K : Subgroup N) (_ : N.Normal) (_ : K.Normal),
      (∀ x : D4, x ∈ N ↔ x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) ∧ N.index = 2 ∧
      (∀ a b : N, a * b = b * a) ∧ (∀ x : N, x ∈ K ↔ x = 1 ∨ (x : D4) = sr 0) ∧
      r 1 * sr 0 * (r 1)⁻¹ = (sr 2 : D4) ∧ (sr 0 * (r 1)⁻¹ : D4) = r 1 * sr 0 ∧
      (∀ x : D4, x ∈ N → r 1 * x * (r 1)⁻¹ = if x = sr 0 then sr 2 else if x = sr 2 then sr 0 else x) ∧
      ¬ (K.map N.subtype).Normal) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal] (K : Subgroup N) [K.Normal],
      (K.map N.subtype).Normal) ∧
    (∃ (V : Subgroup A4) (K : Subgroup V) (_ : V.Characteristic) (_ : K.Normal),
      (∀ x : A4, x ∈ V ↔ x * x = 1) ∧ Nat.card V = 4 ∧ (∀ a b : V, a * b = b * a) ∧
      Nat.card A4 = 12 ∧ K.map V.subtype = zpowers d12 ∧ ¬ (K.map V.subtype).Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → ∀ (N K : Subgroup G)
      [N.Characteristic], K ≤ N → (K.subgroupOf N).Normal → K.Normal) ∧
    (∀ x : D4, swapV (r 1) = r 1 ∧ swapV (sr 0) = r 1 * sr 0 ∧
      (swapV x ∈ ({sr 1, sr 3, 1, r 2} : Set D4) ↔ x ∈ ({1, r 2, sr 0, sr 2} : Set D4)) ∧
      (swapV x ∈ ({1, r 2, sr 0, sr 2} : Set D4) ↔ x ∈ ({sr 1, sr 3, 1, r 2} : Set D4))) ∧
    (∀ H : Subgroup D4, H.Characteristic ↔ H = ⊥ ∨ H = center D4 ∨ H = zpowers (r 1) ∨ H = ⊤) ∧
    center D4 = zpowers (r 2) ∧
    (∀ H : Subgroup D4, H ≤ zpowers (r 1) → H.Normal) ∧
    (∀ (N K : Subgroup (Equiv.Perm (Fin 3))) [N.Normal], K ≤ N → (K.subgroupOf N).Normal → K.Normal) ∧
    (∀ (N K : Subgroup (DihedralGroup 5)) [N.Normal], K ≤ N → (K.subgroupOf N).Normal → K.Normal) ∧
    (∀ K : Subgroup Q8, K.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ (N K : Subgroup G)
      [N.Normal], K ≤ N → (K.subgroupOf N).Normal → K.Normal) := by
  let N : Subgroup D4 := (par 4 (dvd_mul_right 2 2)).ker
  have hmemN : ∀ x : D4, x ∈ N ↔ x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2 := by
    intro x
    change par 4 _ x = 1 ↔ _
    revert x; decide
  have hsurj : Function.Surjective (par 4 (dvd_mul_right 2 2)) := by
    unfold Function.Surjective; decide
  have hidx : N.index = 2 := by
    rw [index_ker, MonoidHom.range_eq_top.2 hsurj, card_top]; simp
  have hab : ∀ a b : N, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have key : ∀ a b : D4, par 4 (dvd_mul_right 2 2) a = 1 → par 4 (dvd_mul_right 2 2) b = 1 → a * b = b * a := by
      decide
    exact Subtype.ext (key a b ha hb)
  have hs : (sr 0 : D4) ∈ N := (hmemN _).2 (by decide)
  let u : N := ⟨sr 0, hs⟩
  let K : Subgroup N := zpowers u
  have hKmem : ∀ x : N, x ∈ K ↔ x = 1 ∨ (x : D4) = sr 0 := by
    intro x
    rw [mem_zpowers_involution u x (Subtype.ext (show (sr 0 * sr 0 : D4) = 1 by decide)),
      Subtype.ext_iff (a1 := x) (a2 := u)]
  have hKn : K.Normal := ⟨fun k hk g => by rw [hab g k, mul_inv_cancel_right]; exact hk⟩
  have hnn : ¬ (K.map N.subtype).Normal := by
    refine not_normal_of_conj (r 1) (sr 0) ⟨u, mem_zpowers _, rfl⟩ ?_
    rintro ⟨y, hy, hy'⟩
    rcases (hKmem y).1 hy with rfl | h
    · change (1 : D4) = _ at hy'
      exact absurd hy' (by decide)
    · change (y : D4) = _ at hy'
      rw [h] at hy'
      exact absurd hy' (by decide)
  have hconj : ∀ x : D4, x ∈ N → r 1 * x * (r 1)⁻¹ =
      if x = sr 0 then sr 2 else if x = sr 2 then sr 0 else x := by
    intro x hx
    rcases (hmemN x).1 hx with rfl | rfl | rfl | rfl <;> decide
  have V4part : ∃ (V : Subgroup A4) (K : Subgroup V) (_ : V.Characteristic) (_ : K.Normal),
      (∀ x : A4, x ∈ V ↔ x * x = 1) ∧ Nat.card V = 4 ∧ (∀ a b : V, a * b = b * a) ∧
      Nat.card A4 = 12 ∧ K.map V.subtype = zpowers d12 ∧ ¬ (K.map V.subtype).Normal := by
    have hchar : sq1.Characteristic := by
      rw [characteristic_iff_le_comap]
      intro φ x hx
      change φ x * φ x = 1
      rw [← map_mul, show x * x = 1 from hx, map_one]
    have hab' : ∀ a b : sq1, a * b = b * a := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      have key : ∀ a b : A4, a * a = 1 → b * b = 1 → a * b = b * a := by decide
      exact Subtype.ext (key a b ha hb)
    have hd : d12 * d12 = 1 := by decide
    let v : sq1 := ⟨d12, hd⟩
    let L : Subgroup sq1 := zpowers v
    have hL : L.Normal := ⟨fun k hk g => by rw [hab' g k, mul_inv_cancel_right]; exact hk⟩
    have hmap : L.map sq1.subtype = zpowers d12 := MonoidHom.map_zpowers _ _
    have h4 : Nat.card sq1 = 4 := by
      classical
      have e : (sq1 : Set A4) =
          ((Finset.univ.filter (fun x : A4 => x * x = 1) : Finset A4) : Set A4) := by
        ext x
        rw [Finset.coe_filter]
        simp [sq1]
      have h : (sq1 : Set A4).ncard = 4 := by rw [e, Set.ncard_coe_finset]; decide
      rw [← Nat.card_coe_set_eq] at h
      exact h
    refine ⟨sq1, L, hchar, hL, fun x => Iff.rfl, h4, hab', card_A4, hmap, ?_⟩
    rw [hmap]
    refine not_normal_of_conj c123 d12 (mem_zpowers _) ?_
    rw [mem_zpowers_involution _ _ hd]
    decide
  refine ⟨⟨N, K, inferInstance, hKn, hmemN, hidx, hab, hKmem, by decide, by decide, hconj, hnn⟩,
    ?_, V4part, ?_, ?_, d4_characteristic, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := hKn
    exact hnn (h D4 N K)
  · intro G _ _ hG N K _ hK hn
    exact char_no_witness G hG N K hK hn
  · intro x
    refine ⟨by decide, by decide, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  · ext x
    rw [mem_center_iff, mem_zpowers_involution _ _ (by decide)]
    revert x; decide
  · intro H hH
    refine ⟨fun h hh g => ?_⟩
    have key : ∀ (g : D4) (i : ZMod 4), g * r i * g⁻¹ = r i ∨ g * r i * g⁻¹ = (r i)⁻¹ := by decide
    obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (hH hh)
    rw [DihedralGroup.r_one_zpow] at hn
    rcases key g n with e | e <;> rw [← hn, e]
    · rwa [hn]
    · exact inv_mem (hn ▸ hh)
  · intro N K _ hK hn
    by_cases hN : N = ⊤
    · exact normal_of_top hN hK hn
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card]; rfl
    have h3 := (proper_card N hN).2.2
    rw [h6] at h3
    have hpos : 0 < Nat.card N := Nat.card_pos
    have : ∀ m ≤ 3, 0 < m → m = 1 ∨ m.Prime := by decide
    exact normal_of_prime hK (this _ (by omega) hpos)
  · intro N K _ hK hn
    by_cases hN : N = ⊤
    · exact normal_of_top hN hK hn
    have h10 : Nat.card (DihedralGroup 5) = 10 := by rw [DihedralGroup.nat_card]
    have h3 := (proper_card N hN).2.2
    rw [h10] at h3
    have hpos : 0 < Nat.card N := Nat.card_pos
    have hd : Nat.card N ∣ 10 := h10 ▸ card_subgroup_dvd_card N
    have : ∀ m ≤ 5, 0 < m → m ∣ 10 → m = 1 ∨ m.Prime := by decide
    exact normal_of_prime hK (this _ (by omega) hpos hd)
  · refine ⟨q8_normal, ?_⟩
    intro G _ _ hG N K _ hK hn
    by_cases hN : N = ⊤
    · exact normal_of_top hN hK hn
    have h3 := (proper_card N hN).2.2
    have hpos : 0 < Nat.card N := Nat.card_pos
    have : ∀ m ≤ 3, 0 < m → m = 1 ∨ m.Prime := by decide
    exact normal_of_prime hK (this _ (by omega) hpos)

abbrev S3 := Equiv.Perm (Fin 3)
abbrev S4 := Equiv.Perm (Fin 4)

lemma normalizer_le_of_char {G : Type*} [Group G] (H : Subgroup G) (K : Subgroup H)
    [hK : K.Characteristic] : normalizer (H : Set G) ≤ normalizer (K.map H.subtype : Set G) := by
  intro g hg
  have step : ∀ g ∈ normalizer (H : Set G), ∀ x ∈ K.map H.subtype, g * x * g⁻¹ ∈ K.map H.subtype := by
    rintro g hg x ⟨y, hy, rfl⟩
    have hmem : ∀ z : H, g * z * g⁻¹ ∈ H := fun z => (mem_normalizer_iff.1 hg z).1 z.2
    have hmem' : ∀ z : H, g⁻¹ * z * g ∈ H := fun z => by
      have := (mem_normalizer_iff.1 (inv_mem hg) z).1 z.2
      rwa [inv_inv] at this
    let φ : H ≃* H :=
      { toFun := fun z => ⟨_, hmem z⟩
        invFun := fun z => ⟨_, hmem' z⟩
        left_inv := fun z => Subtype.ext (by simp [mul_assoc])
        right_inv := fun z => Subtype.ext (by simp [mul_assoc])
        map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
    exact ⟨φ y, characteristic_iff_le_comap.1 hK φ hy, rfl⟩
  rw [mem_normalizer_iff]
  intro x
  refine ⟨step g hg x, fun h => ?_⟩
  have := step g⁻¹ (inv_mem hg) _ h
  rwa [show g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x by group] at this

/-- tech.pass-through-a-characteristic-subgroup.false-the-middle-group-need-not-be-normal.witness -/
theorem characteristic_in_subgroup_not_normal :
    (∃ H : Subgroup S3, H = zpowers (Equiv.swap 0 1) ∧ (⊤ : Subgroup H).Characteristic ∧
      (⊤ : Subgroup H).map H.subtype = H ∧ ¬ H.Normal ∧ normalizer (H : Set S3) = H ∧
      (H.subgroupOf (normalizer (H : Set S3))).Characteristic ∧
      (∃ P : Sylow 2 S3, (P : Subgroup S3) = H)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ H : Subgroup G, H.Normal) ∧
    (Nat.card S3 = 6 ∧ ∃ a b : S3, a * b ≠ b * a) ∧
    (∃ (P : Subgroup S4), P = zpowers (Equiv.swap 0 1 * Equiv.swap 1 2) ∧ Nat.card P = 3 ∧
      normalizer (P : Set S4) = MulAction.stabilizer S4 (3 : Fin 4) ∧
      Nonempty (normalizer (P : Set S4) ≃* S3) ∧
      (∀ Q : Subgroup (normalizer (P : Set S4)), Nat.card Q = 3 →
        Q = P.subgroupOf (normalizer (P : Set S4))) ∧
      (P.subgroupOf (normalizer (P : Set S4))).Characteristic ∧ ¬ P.Normal ∧
      ⊥ < P ∧ P < normalizer (P : Set S4)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G), g ∉ normalizer (H : Set G) →
      H.map (MulAut.conj g).toMonoidHom ≠ H) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (K : Subgroup H) [K.Characteristic],
      normalizer (H : Set G) ≤ normalizer (K.map H.subtype : Set G)) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G) (K : Subgroup H) [K.Characteristic],
      (K.map H.subtype).Normal) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : Subgroup S3 := zpowers (Equiv.swap 0 1)
  have hH : ∀ x : S3, x ∈ H ↔ x = 1 ∨ x = Equiv.swap 0 1 := fun x =>
    mem_zpowers_involution _ x (by decide)
  have h6 : Nat.card S3 = 6 := by rw [Nat.card_perm, Nat.card_eq_fintype_card]; rfl
  have hnn : ¬ H.Normal := by
    refine not_normal_of_conj (Equiv.swap 1 2) (Equiv.swap 0 1) (mem_zpowers _) ?_
    rw [hH]; decide
  have htop : (⊤ : Subgroup H).map H.subtype = H := by
    rw [← MonoidHom.range_eq_map, range_subtype]
  have hnorm : normalizer (H : Set S3) = H := by
    refine le_antisymm (fun g hg => ?_) le_normalizer
    have := (mem_normalizer_iff.1 hg (Equiv.swap 0 1)).1 (mem_zpowers _)
    rw [hH] at this
    rw [hH]
    have key : ∀ g : S3, (g * Equiv.swap 0 1 * g⁻¹ = 1 ∨ g * Equiv.swap 0 1 * g⁻¹ = Equiv.swap 0 1) →
        g = 1 ∨ g = Equiv.swap 0 1 := by decide
    exact key g this
  have hsub : H.subgroupOf (normalizer (H : Set S3)) = ⊤ := by
    rw [subgroupOf_eq_top, hnorm]
  have ho : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
  have syl := sylow_of_card (p := 2) H 3 (by decide) (by decide)
    (by change Nat.card (zpowers _) = 2; rw [Nat.card_zpowers, ho]) h6
  have part1 : ∃ H : Subgroup S3, H = zpowers (Equiv.swap 0 1) ∧ (⊤ : Subgroup H).Characteristic ∧
      (⊤ : Subgroup H).map H.subtype = H ∧ ¬ H.Normal ∧ normalizer (H : Set S3) = H ∧
      (H.subgroupOf (normalizer (H : Set S3))).Characteristic ∧
      (∃ P : Sylow 2 S3, (P : Subgroup S3) = H) :=
    ⟨H, rfl, inferInstance, htop, hnn, hnorm, hsub ▸ inferInstance, syl⟩
  let c : S4 := Equiv.swap 0 1 * Equiv.swap 1 2
  let P : Subgroup S4 := zpowers c
  have hc : orderOf c = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hP : ∀ x : S4, x ∈ P ↔ x = 1 ∨ x = c ∨ x = c * c := by
    intro x
    change x ∈ zpowers c ↔ _
    rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, hc]
    revert x; decide
  have hPc : Nat.card P = 3 := by
    change Nat.card (zpowers c) = 3
    rw [Nat.card_zpowers, hc]
  have hN : normalizer (P : Set S4) = MulAction.stabilizer S4 (3 : Fin 4) := by
    ext g
    rw [mem_normalizer_iff, MulAction.mem_stabilizer_iff]
    simp only [hP]
    revert g
    unfold c
    decide
  have hcopy : Nonempty (normalizer (P : Set S4) ≃* S3) := by
    let f : S3 →* S4 := Equiv.Perm.extendDomainHom (finSuccAboveEquiv (3 : Fin 4))
    have hf : Function.Injective f := Equiv.Perm.extendDomainHom_injective _
    have hr : f.range = MulAction.stabilizer S4 (3 : Fin 4) := by
      ext g
      rw [MonoidHom.mem_range, MulAction.mem_stabilizer_iff]
      revert g; unfold f; decide
    exact ⟨(MulEquiv.subgroupCongr (hN.trans hr.symm)).trans (MonoidHom.ofInjective hf).symm⟩
  have hPle : P ≤ normalizer (P : Set S4) := le_normalizer
  have hPsub : Nat.card (P.subgroupOf (normalizer (P : Set S4))) = 3 := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hPle).toEquiv, hPc]
  have huniq : ∀ Q : Subgroup (normalizer (P : Set S4)), Nat.card Q = 3 →
      Q = P.subgroupOf (normalizer (P : Set S4)) := by
    intro Q hQ
    refine eq_of_le_of_card_ge (fun x hx => ?_) (by rw [hPsub, hQ])
    have h3 : (⟨x, hx⟩ : Q) ^ 3 = 1 := hQ ▸ pow_card_eq_one'
    have h3' : (x : S4) ^ 3 = 1 := congrArg (fun y : Q => ((y : normalizer (P : Set S4)) : S4)) h3
    have hx3 : (x : S4) 3 = 3 := by
      have h : (x : S4) ∈ MulAction.stabilizer S4 (3 : Fin 4) := hN ▸ x.2
      exact h
    rw [mem_subgroupOf, hP]
    have key : ∀ g : S4, g 3 = 3 → g ^ 3 = 1 → g = 1 ∨ g = c ∨ g = c * c := by
      unfold c; decide
    exact key _ hx3 h3'
  have hchar : (P.subgroupOf (normalizer (P : Set S4))).Characteristic := by
    rw [characteristic_iff_comap_eq]
    intro φ
    apply huniq
    rw [comap_equiv_eq_map_symm', card_map_of_injective φ.symm.injective, hPsub]
  have hPnn : ¬ P.Normal := by
    refine not_normal_of_conj (Equiv.swap 0 3) c (mem_zpowers _) ?_
    rw [hP]; unfold c; decide
  have part4 : ∃ (P : Subgroup S4), P = zpowers (Equiv.swap 0 1 * Equiv.swap 1 2) ∧ Nat.card P = 3 ∧
      normalizer (P : Set S4) = MulAction.stabilizer S4 (3 : Fin 4) ∧
      Nonempty (normalizer (P : Set S4) ≃* S3) ∧
      (∀ Q : Subgroup (normalizer (P : Set S4)), Nat.card Q = 3 →
        Q = P.subgroupOf (normalizer (P : Set S4))) ∧
      (P.subgroupOf (normalizer (P : Set S4))).Characteristic ∧ ¬ P.Normal ∧
      ⊥ < P ∧ P < normalizer (P : Set S4) := by
    refine ⟨P, rfl, hPc, hN, hcopy, huniq, hchar, hPnn, ?_, ?_⟩
    · rw [bot_lt_iff_ne_bot]
      intro h
      rw [h, card_bot] at hPc
      exact absurd hPc (by decide)
    · refine lt_of_le_of_ne hPle (fun h => ?_)
      have hs : Equiv.swap (0 : Fin 4) 1 ∈ normalizer (P : Set S4) := by
        rw [hN, MulAction.mem_stabilizer_iff]; decide
      rw [← h, hP] at hs
      revert hs; unfold c; decide
  refine ⟨part1, ?_, ⟨h6, Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩, part4, ?_,
    fun G _ H K _ => normalizer_le_of_char H K, ?_⟩
  · intro G _ _ hG K
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hab : ∀ a b : G, a * b = b * a := by
      have : ∀ m < 6, 0 < m → m = 1 ∨ m.Prime ∨ m = 4 := by decide
      rcases this _ hG hpos with h | h | h
      · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
        intro a b; exact Subsingleton.elim _ _
      · have : Fact (Nat.card G).Prime := ⟨h⟩
        have : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
        intro a b
        exact IsCyclic.commGroup.mul_comm a b
      · have : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h
        intro a b; exact mul_comm' a b
    exact ⟨fun k hk g => by rw [hab g k, mul_inv_cancel_right]; exact hk⟩
  · intro G _ H g hg h
    apply hg
    rw [mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      have : (MulAut.conj g).toMonoidHom x ∈ H.map (MulAut.conj g).toMonoidHom :=
        mem_map_of_mem _ hx
      rwa [h] at this
    · intro hx
      rw [← h] at hx
      obtain ⟨y, hy, e⟩ := hx
      have : y = x := (MulAut.conj g).injective e
      exact this ▸ hy
  · intro h
    have := h S3 H ⊤
    rw [htop] at this
    exact hnn this

abbrev ZZ := Multiplicative ℤ × Multiplicative ℤ

/-- tech.recognise-a-product-from-inside.false-a-copy-of-the-quotient-is-a-complement.witness -/
theorem even_axis_not_complement :
    (∃ (N H : Subgroup ZZ) (_ : N.Normal),
      (∀ p : ZZ, p ∈ N ↔ p.2 = 1) ∧
      (∀ p : ZZ, p ∈ H ↔ p.1 = 1 ∧ Even p.2.toAdd) ∧ H.Normal ∧ N ⊓ H = ⊥ ∧
      Nonempty (ZZ ⧸ N ≃* Multiplicative ℤ) ∧ Nonempty (H ≃* Multiplicative ℤ) ∧
      Nonempty (H ≃* ZZ ⧸ N) ∧
      (∀ p : ZZ, p ∈ N ⊔ H ↔ Even p.2.toAdd) ∧ N ⊔ H ≠ ⊤ ∧ (H.map (QuotientGroup.mk' N)).index = 2 ∧
      ∃ H' : Subgroup ZZ, (∀ p : ZZ, p ∈ H' ↔ p.1 = 1) ∧ N ⊓ H' = ⊥ ∧ N ⊔ H' = ⊤) ∧
    (¬ ∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal], N ⊓ H = ⊥ →
      Nonempty (H ≃* G ⧸ N) → N ⊔ H = ⊤) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N H : Subgroup G) [N.Normal], N ⊓ H = ⊥ →
      Nonempty (H ≃* G ⧸ N) → N ⊔ H = ⊤) := by
  let sndh : ZZ →* Multiplicative ℤ := MonoidHom.snd _ _
  let N : Subgroup ZZ := sndh.ker
  let g : Multiplicative ℤ →* ZZ :=
    (MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ)).comp (powMonoidHom 2)
  let H : Subgroup ZZ := g.range
  have hmemN : ∀ p : ZZ, p ∈ N ↔ p.2 = 1 := fun p => Iff.rfl
  have hmemH : ∀ p : ZZ, p ∈ H ↔ p.1 = 1 ∧ Even p.2.toAdd := by
    intro p
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨rfl, x.toAdd, ?_⟩
      change (x ^ 2).toAdd = _
      rw [toAdd_pow, two_nsmul]
    · rintro ⟨h1, m, hm⟩
      refine ⟨.ofAdd m, Prod.ext h1.symm ?_⟩
      change Multiplicative.ofAdd m ^ 2 = p.2
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, two_nsmul, toAdd_ofAdd, hm]
  have hmeet : N ⊓ H = ⊥ := by
    rw [eq_bot_iff]
    rintro p ⟨h1, h2⟩
    exact Prod.ext ((hmemH p).1 h2).1 h1
  have hs : Function.Surjective sndh := fun y => ⟨(1, y), rfl⟩
  let e1 : ZZ ⧸ N ≃* Multiplicative ℤ := QuotientGroup.quotientKerEquivOfSurjective sndh hs
  have hg : Function.Injective g := by
    intro a b h
    have h' : a ^ 2 = b ^ 2 := congrArg Prod.snd h
    apply Multiplicative.toAdd.injective
    have := congrArg Multiplicative.toAdd h'
    rw [toAdd_pow, toAdd_pow, two_nsmul, two_nsmul] at this
    omega
  let e2 : H ≃* Multiplicative ℤ := (MonoidHom.ofInjective hg).symm
  have hsup : ∀ p : ZZ, p ∈ N ⊔ H ↔ Even p.2.toAdd := by
    intro p
    rw [mem_sup]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      have : (a * b).2 = b.2 := by rw [Prod.snd_mul, (hmemN a).1 ha, one_mul]
      rw [this]
      exact ((hmemH b).1 hb).2
    · intro hp
      refine ⟨(p.1, 1), rfl, (1, p.2), (hmemH _).2 ⟨rfl, hp⟩, ?_⟩
      exact Prod.ext (mul_one _) (one_mul _)
  have hne : N ⊔ H ≠ ⊤ := by
    intro h
    have : ((1, Multiplicative.ofAdd 1) : ZZ) ∈ N ⊔ H := h ▸ mem_top _
    rw [hsup] at this
    exact Int.not_even_one this
  have hidx : (H.map (QuotientGroup.mk' N)).index = 2 := by
    have h1 := index_map H (QuotientGroup.mk' N)
    rw [QuotientGroup.ker_mk', MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective N),
      index_top, mul_one, sup_comm] at h1
    rw [h1, index_eq_two_iff]
    refine ⟨((1, Multiplicative.ofAdd 1) : ZZ), fun b => ?_⟩
    have : (b * ((1, Multiplicative.ofAdd 1) : ZZ)).2.toAdd = b.2.toAdd + 1 := rfl
    rw [hsup, hsup, this, Int.even_add_one]
    by_cases h : Even b.2.toAdd <;> simp [h, xor_def]
  let H' : Subgroup ZZ := (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).ker
  have hH' : N ⊓ H' = ⊥ ∧ N ⊔ H' = ⊤ := by
    constructor
    · rw [eq_bot_iff]
      rintro p ⟨h1, h2⟩
      exact Prod.ext h2 h1
    · rw [eq_top_iff]
      intro p _
      rw [mem_sup]
      exact ⟨(p.1, 1), rfl, (1, p.2), rfl, Prod.ext (mul_one _) (one_mul _)⟩
  have wit : ∃ (N H : Subgroup ZZ) (_ : N.Normal),
      (∀ p : ZZ, p ∈ N ↔ p.2 = 1) ∧
      (∀ p : ZZ, p ∈ H ↔ p.1 = 1 ∧ Even p.2.toAdd) ∧ H.Normal ∧ N ⊓ H = ⊥ ∧
      Nonempty (ZZ ⧸ N ≃* Multiplicative ℤ) ∧ Nonempty (H ≃* Multiplicative ℤ) ∧
      Nonempty (H ≃* ZZ ⧸ N) ∧
      (∀ p : ZZ, p ∈ N ⊔ H ↔ Even p.2.toAdd) ∧ N ⊔ H ≠ ⊤ ∧ (H.map (QuotientGroup.mk' N)).index = 2 ∧
      ∃ H' : Subgroup ZZ, (∀ p : ZZ, p ∈ H' ↔ p.1 = 1) ∧ N ⊓ H' = ⊥ ∧ N ⊔ H' = ⊤ :=
    ⟨N, H, inferInstance, hmemN, hmemH, inferInstance, hmeet, ⟨e1⟩, ⟨e2⟩, ⟨e2.trans e1.symm⟩,
      hsup, hne, hidx, H', fun p => Iff.rfl, hH'⟩
  refine ⟨wit, fun h => hne (h ZZ N H hmeet ⟨e2.trans e1.symm⟩), ?_⟩
  intro G _ _ N H _ hmeet ⟨e⟩
  apply eq_top_of_card_eq
  have h1 : Nat.card H = N.index := Nat.card_congr e.toEquiv
  have hmul : Nat.card (N ⊔ H : Subgroup G) = Nat.card N * Nat.card H := by
    have h2 := QuotientGroup.quotientInfEquivProdNormalQuotient H N
    have h3 : N.subgroupOf H = ⊥ := by
      rw [subgroupOf_eq_bot, disjoint_iff, hmeet]
    have h4 : Nat.card (H ⧸ N.subgroupOf H) = Nat.card H := by
      rw [h3]; exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
    have h5 := (N.subgroupOf (H ⊔ N)).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : N ≤ H ⊔ N)).toEquiv] at h5
    have h6 : (N.subgroupOf (H ⊔ N)).index = Nat.card H := by
      rw [← h4]; exact (Nat.card_congr h2.toEquiv).symm
    rw [sup_comm, ← h5, h6]
  rw [hmul, h1, N.card_mul_index]

lemma no_semidirect {G A B : Type*} [Group G] [Group A] [Group B] [Nontrivial A] [Nontrivial B]
    (z : G) (hz : z ≠ 1) (hmem : ∀ H : Subgroup G, H ≠ ⊥ → z ∈ H) (φ : B →* MulAut A) :
    ¬ Nonempty (G ≃* A ⋊[φ] B) := by
  rintro ⟨e⟩
  let f : A →* G := e.symm.toMonoidHom.comp SemidirectProduct.inl
  let g : B →* G := e.symm.toMonoidHom.comp SemidirectProduct.inr
  have mem : ∀ H : Subgroup G, (∃ x ∈ H, x ≠ 1) → z ∈ H := fun H ⟨x, hx, h1⟩ =>
    hmem H (fun hb => h1 (by rwa [hb, mem_bot] at hx))
  obtain ⟨n, hn⟩ : z ∈ f.range := by
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    exact mem _ ⟨f a, ⟨a, rfl⟩, fun h => ha ((e.symm.injective.comp SemidirectProduct.inl_injective)
      (h.trans (map_one f).symm))⟩
  obtain ⟨q, hq⟩ : z ∈ g.range := by
    obtain ⟨b, hb⟩ := exists_ne (1 : B)
    exact mem _ ⟨g b, ⟨b, rfl⟩, fun h => hb ((e.symm.injective.comp SemidirectProduct.inr_injective)
      (h.trans (map_one g).symm))⟩
  have h : (SemidirectProduct.inl n : A ⋊[φ] B) = SemidirectProduct.inr q :=
    e.symm.injective (hn.trans hq.symm)
  have hq1 : q = 1 := by
    have := congrArg SemidirectProduct.right h
    rw [SemidirectProduct.right_inl, SemidirectProduct.right_inr] at this
    exact this.symm
  exact hz (by rw [← hq, hq1, map_one])

/-- tech.recognise-a-product-from-inside.false-every-normal-subgroup-has-a-complement.witness -/
theorem no_complement.{u} :
    (∃ (N : Subgroup C4) (_ : N.Normal) (c : C4), orderOf c = 4 ∧ N = zpowers (c ^ 2) ∧
      (∀ x : C4, orderOf x = 2 ↔ x = c ^ 2) ∧ (∀ H : Subgroup C4, Nat.card H = 2 → H = N) ∧
      (¬ ∃ H : Subgroup C4, N ⊓ H = ⊥ ∧ N ⊔ H = ⊤) ∧
      (∀ x : C4, (x : C4 ⧸ N) = c → orderOf x = 4 ∧ N ≤ zpowers x) ∧
      (∀ φ : C4 ⧸ N →* MulAut N, ¬ Nonempty (C4 ≃* N ⋊[φ] (C4 ⧸ N)))) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 3 → ∀ (N : Subgroup G),
      ∃ H : Subgroup G, N ⊓ H = ⊥ ∧ N ⊔ H = ⊤) ∧
    ((∀ H : Subgroup Q8, H.Normal) ∧
      (∀ n ∈ ({1, 2, 4, 8} : Set ℕ), ∃ H : Subgroup Q8, Nat.card H = n) ∧
      (∀ H : Subgroup Q8, H ≠ ⊥ → m1 ∈ H) ∧
      (∀ N : Subgroup Q8, N ≠ ⊥ → N ≠ ⊤ → ¬ ∃ H : Subgroup Q8, N ⊓ H = ⊥ ∧ N ⊔ H = ⊤) ∧
      m1 ∈ zpowers qi ∧ Nat.card (zpowers m1) = 2 ∧
      (∀ (N : Subgroup Q8) [N.Normal], N ≠ ⊥ → N ≠ ⊤ → ∀ φ : Q8 ⧸ N →* MulAut N,
        ¬ Nonempty (Q8 ≃* N ⋊[φ] (Q8 ⧸ N)))) ∧
    ((∀ f : MulAut (Multiplicative (ZMod 2)), ∀ x, f x = x) ∧
      (∀ f : MulAut C4, (∀ x, f x = x) ∨ (∀ x, f x = x⁻¹)) ∧
      {x : DihedralGroup 4 | x * x = 1 ∧ x ≠ 1}.ncard = 5 ∧
      (∀ x : Q8, x * x = 1 → x ≠ 1 → x = m1) ∧ (∃ a b : Q8, a * b ≠ b * a) ∧
      (∀ (N : Subgroup Q8) [N.Normal], (∀ x : Q8, x ∈ N ↔ x = 1 ∨ x = m1) →
        (∀ x : Q8, x * x ∈ N) ∧ Nonempty (Q8 ⧸ N ≃* V4))) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
      ∃ H : Subgroup G, N ⊓ H = ⊥ ∧ N ⊔ H = ⊤) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal],
      ∃ φ : G ⧸ N →* MulAut N, Nonempty (G ≃* N ⋊[φ] (G ⧸ N))) := by
  have nontriv : ∀ {G : Type} [Group G] (N : Subgroup G) [N.Normal], N ≠ ⊥ → N ≠ ⊤ →
      Nontrivial N ∧ Nontrivial (G ⧸ N) := by
    intro G _ N _ h1 h2
    refine ⟨N.nontrivial_iff_ne_bot.2 h1, ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∉ N := by
      by_contra h
      exact h2 (eq_top_iff.2 (fun x _ => not_not.1 (not_exists.1 h x)))
    exact ⟨(x : G ⧸ N), 1, fun h => hx ((QuotientGroup.eq_one_iff x).1 h)⟩
  let c : C4 := .ofAdd 1
  let N : Subgroup C4 := zpowers (c ^ 2)
  have hc : orderOf c = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf]; exact ZMod.addOrderOf_one 4
  have hmem : ∀ x : C4, x ∈ N ↔ x = 1 ∨ x = c ^ 2 :=
    fun x => mem_zpowers_involution _ x (by decide)
  have hsqN : ∀ x : C4, x * x ∈ N := by
    intro x; rw [hmem]; revert x; decide
  have hc2 : ∀ x : C4, orderOf x = 2 ↔ x = c ^ 2 := by
    intro x
    rw [orderOf_eq_prime_iff]
    revert x; decide
  have hNne : N ≠ ⊥ := by
    rw [Ne, zpowers_eq_bot]; decide
  have hNtop : N ≠ ⊤ := by
    intro h
    have : c ∈ N := h ▸ mem_top _
    rw [hmem] at this
    exact absurd this (by decide)
  have hC4mem : ∀ H : Subgroup C4, H ≠ ⊥ → c ^ 2 ∈ H := by
    intro H hH
    obtain ⟨x, hx, hx1⟩ := H.bot_or_exists_ne_one.resolve_left hH
    have key : ∀ x : C4, x ≠ 1 → x = c ^ 2 ∨ x * x = c ^ 2 := by decide
    rcases key x hx1 with h | h
    · exact h ▸ hx
    · exact h ▸ H.mul_mem hx hx
  have hNo : orderOf (c ^ 2) = 2 := (hc2 _).2 rfl
  have huniq : ∀ H : Subgroup C4, Nat.card H = 2 → H = N := by
    intro H hH
    have : H ≠ ⊥ := by
      rintro rfl
      rw [card_bot] at hH
      exact absurd hH (by decide)
    exact (eq_of_le_of_card_ge (zpowers_le.2 (hC4mem H this)) (by rw [Nat.card_zpowers, hNo, hH])).symm
  have hnocomp : ¬ ∃ H : Subgroup C4, N ⊓ H = ⊥ ∧ N ⊔ H = ⊤ := by
    rintro ⟨H, h1, h2⟩
    by_cases hH : H = ⊥
    · rw [hH, sup_bot_eq] at h2; exact hNtop h2
    have : c ^ 2 ∈ N ⊓ H := ⟨mem_zpowers _, hC4mem H hH⟩
    rw [h1, mem_bot] at this
    exact absurd this (by decide)
  have hsemi : ∀ φ : C4 ⧸ N →* MulAut N, ¬ Nonempty (C4 ≃* N ⋊[φ] (C4 ⧸ N)) := by
    intro φ
    have := (nontriv N hNne hNtop).1
    have := (nontriv N hNne hNtop).2
    exact no_semidirect (c ^ 2) (by decide) hC4mem φ
  have hcoset : ∀ x : C4, (x : C4 ⧸ N) = c → orderOf x = 4 ∧ N ≤ zpowers x := by
    intro x hx
    rw [QuotientGroup.eq, hmem] at hx
    have key : ∀ x : C4, (x⁻¹ * c = 1 ∨ x⁻¹ * c = c ^ 2) → x = c ∨ x = c ^ 3 := by decide
    have h4 : orderOf x = 4 := by
      rcases key x hx with rfl | rfl
      · exact hc
      · rw [orderOf_pow, hc]; decide
    refine ⟨h4, zpowers_le.2 (mem_zpowers_iff.2 ⟨2, ?_⟩)⟩
    rw [zpow_two]
    revert hx; revert x h4
    intro x _ hx
    rcases key x hx with rfl | rfl <;> decide
  have hsmall : ∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 3 → ∀ (N : Subgroup G),
      ∃ H : Subgroup G, N ⊓ H = ⊥ ∧ N ⊔ H = ⊤ := by
    intro G _ _ hG M
    by_cases hM : M = ⊤
    · exact ⟨⊥, inf_bot_eq _, by rw [hM]; exact sup_bot_eq _⟩
    have h := (proper_card M hM).2.2
    have hpos : 0 < Nat.card M := Nat.card_pos
    have : M = ⊥ := eq_bot_of_card_eq _ (by omega)
    exact ⟨⊤, by rw [this]; exact bot_inf_eq _, sup_top_eq _⟩
  have hQmem := q8_mem
  have hQcomp : ∀ N : Subgroup Q8, N ≠ ⊥ → N ≠ ⊤ → ¬ ∃ H : Subgroup Q8, N ⊓ H = ⊥ ∧ N ⊔ H = ⊤ := by
    rintro M h1 h2 ⟨H, h3, h4⟩
    by_cases hH : H = ⊥
    · rw [hH, sup_bot_eq] at h4; exact h2 h4
    exact q8_meet M H h1 hH h3
  have hQsemi : ∀ (N : Subgroup Q8) [N.Normal], N ≠ ⊥ → N ≠ ⊤ → ∀ φ : Q8 ⧸ N →* MulAut N,
      ¬ Nonempty (Q8 ≃* N ⋊[φ] (Q8 ⧸ N)) := by
    intro M _ h1 h2 φ
    have := (nontriv M h1 h2).1
    have := (nontriv M h1 h2).2
    exact no_semidirect m1 (by decide) q8_mem φ
  have hm1 : orderOf m1 = 2 := orderOf_eq_prime (by decide) (by decide)
  have horders : ∀ n ∈ ({1, 2, 4, 8} : Set ℕ), ∃ H : Subgroup Q8, Nat.card H = n := by
    intro n hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨⊥, card_bot⟩
    · exact ⟨zpowers m1, by rw [Nat.card_zpowers, hm1]⟩
    · exact ⟨zpowers qi, by rw [Nat.card_zpowers, QuaternionGroup.orderOf_a_one]⟩
    · exact ⟨⊤, by rw [card_top, Nat.card_eq_fintype_card, QuaternionGroup.card]⟩
  refine ⟨⟨N, inferInstance, c, hc, rfl, hc2, huniq, hnocomp, hcoset, hsemi⟩, hsmall,
    ⟨q8_normal, horders, q8_mem, hQcomp, mem_zpowers_iff.2 ⟨2, by decide⟩,
      by rw [Nat.card_zpowers, hm1], hQsemi⟩,
    ⟨?_, ?_, ?_, q8_order_two, ⟨qi, qj, by decide⟩, ?_⟩, ?_, ?_⟩
  · intro f x
    have key : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = .ofAdd 1 := by decide
    by_cases h : x = 1
    · rw [h, map_one]
    · have h' : f x ≠ 1 := fun e => h (f.injective (e.trans (map_one f).symm))
      rw [key _ h', key _ h]
  · intro f
    have gen : ∀ x : C4, x = c ^ x.toAdd.val := by decide
    have hf : ∀ x : C4, f x = f c ^ x.toAdd.val := by
      intro x
      conv_lhs => rw [gen x]
      rw [map_pow]
    have h4 : orderOf (f c) = 4 := by rw [MulEquiv.orderOf_eq, hc]
    have key : ∀ y : C4, y ^ 2 ≠ 1 → y = c ∨ y = c⁻¹ := by decide
    rcases key (f c) (fun h => by
      have := orderOf_dvd_of_pow_eq_one h
      rw [h4] at this
      exact absurd this (by decide)) with h | h
    · left; intro x; rw [hf, h]; exact (gen x).symm
    · right; intro x; rw [hf, h, inv_pow, ← gen]
  · have : {x : DihedralGroup 4 | x * x = 1 ∧ x ≠ 1} =
        ((Finset.univ.filter (fun x : DihedralGroup 4 => x * x = 1 ∧ x ≠ 1) : Finset _) : Set _) := by
      ext x; simp
    rw [this, Set.ncard_coe_finset]; decide
  · intro M _ hM
    have : M = qf.ker := by
      ext x; rw [hM]; exact (qf_ker x).symm
    subst this
    refine ⟨fun x => ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective qf qf_surj⟩⟩
    have key : ∀ x : Q8, x * x = 1 ∨ x * x = m1 := by decide
    rw [hM]; exact key x
  · intro h
    exact hnocomp (h C4 N)
  · intro h
    obtain ⟨φ, he⟩ := h C4 N
    exact hsemi φ he

end Arche.Lessons.Sol.L8.B41
