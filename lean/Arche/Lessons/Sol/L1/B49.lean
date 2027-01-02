import Mathlib
import Arche.Lessons.Foundations.GeneratorsAndTotient

/-! Certificates for worked solutions in `foundations` (batch B49). -/

namespace Arche.Lessons.Sol.L1.B49

open Subgroup Equiv
open scoped Nat

/-! ### exponents 18 -/

/-- In a non-abelian group of order `2p`, `p` an odd prime, `(ab)³ = a³b³` forces `ab = ba`. -/
lemma cube_law_two_p {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    (hG : Nat.card G = 2 * p) (a b : G) (h : (a * b) ^ 3 = a ^ 3 * b ^ 3) : a * b = b * a := by
  haveI := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p ⟨2, by rw [hG, mul_comm]⟩
  set A := zpowers x with hA
  have hAc : Nat.card A = p := by rw [hA, Nat.card_zpowers, hx]
  have hind : A.index = 2 := by
    have := A.card_mul_index
    rw [hAc, hG, mul_comm 2] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hmem : ∀ y z : G, y * z ∈ A ↔ (y ∈ A ↔ z ∈ A) := fun y z => mul_mem_iff_of_index_two hind
  have hodd1 : ∀ y ∈ A, y ^ 2 = 1 → y = 1 := by
    intro y hy h2
    have h1 : orderOf (⟨y, hy⟩ : A) ∣ p := hAc ▸ orderOf_dvd_natCard _
    rw [orderOf_mk] at h1
    have h3 : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    have h4 : orderOf y ∣ 1 := by
      have := Nat.dvd_gcd h3 h1
      rwa [(Nat.coprime_two_left.mpr hodd).gcd_eq_one] at this
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h4)
  by_cases hnc : ∀ u v : G, u * v = v * u
  · exact hnc a b
  have hout : ∀ y, y ∉ A → y ^ 2 = 1 := by
    intro y hy
    have hy2 : y ^ 2 ∈ A := by rw [pow_two, hmem]
    have hdvd : orderOf y ∣ 2 * p := hG ▸ orderOf_dvd_natCard y
    by_contra h2
    have hpd : p ∣ orderOf y := by
      by_contra hpd
      have : orderOf y ∣ 2 :=
        (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)).dvd_of_dvd_mul_right hdvd
      exact h2 (orderOf_dvd_iff_pow_eq_one.mp this)
    have h2d : 2 ∣ orderOf y := by
      by_contra h2d
      have : orderOf y ∣ p := (Nat.Coprime.symm
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2d)).dvd_of_dvd_mul_left hdvd
      have hyp : y ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp this
      obtain ⟨k, hk⟩ := hodd
      have : y = ((y ^ 2) ^ (k + 1)) := by
        rw [← pow_mul, show 2 * (k + 1) = p + 1 by omega, pow_succ, hyp, one_mul]
      exact hy (this ▸ pow_mem hy2 _)
    have : orderOf y = 2 * p := Nat.dvd_antisymm hdvd
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr hodd) h2d hpd)
    have htop : zpowers y = ⊤ := by
      apply eq_top_of_card_eq
      rw [Nat.card_zpowers, this, hG]
    apply hnc
    intro u v
    have hu : u ∈ zpowers y := htop ▸ mem_top u
    have hv : v ∈ zpowers y := htop ▸ mem_top v
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    exact zpow_mul_comm y i j
  have hsq : ∀ y, y ∉ A → y ^ 3 = y := fun y hy => by rw [pow_succ, hout y hy, one_mul]
  have hcomm : ∀ u ∈ A, ∀ v ∈ A, u * v = v * u := by
    intro u hu v hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    exact zpow_mul_comm x i j
  by_cases ha : a ∈ A
  · by_cases hb : b ∈ A
    · exact hcomm a ha b hb
    have hab : a * b ∉ A := by rw [hmem]; tauto
    rw [hsq _ hab, hsq _ hb] at h
    have : a ^ 2 = 1 := by
      have h1 : a = a ^ 3 := mul_right_cancel h
      rw [pow_succ] at h1
      exact mul_right_cancel (h1.symm.trans (one_mul a).symm)
    rw [hodd1 a ha this, one_mul, mul_one]
  · by_cases hb : b ∈ A
    · have hab : a * b ∉ A := by rw [hmem]; tauto
      rw [hsq _ hab, hsq _ ha] at h
      have : b ^ 2 = 1 := by
        have h1 : b = b ^ 3 := mul_left_cancel h
        rw [pow_succ] at h1
        exact mul_right_cancel (h1.symm.trans (one_mul b).symm)
      rw [hodd1 b hb this, one_mul, mul_one]
    · have hab : a * b ∈ A := by rw [hmem]; tauto
      rw [hsq _ ha, hsq _ hb] at h
      have h2 : (a * b) ^ 2 = 1 := by
        rw [pow_succ] at h
        exact mul_right_cancel (h.trans (one_mul (a * b)).symm)
      have h1 := hodd1 _ hab h2
      have : b * a = 1 := mul_eq_one_comm.mp h1
      rw [h1, this]

/-- In a group of order 8 the cube law for a pair forces the pair to commute. -/
lemma cube_law_eight {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 8) (a b : G)
    (h : (a * b) ^ 3 = a ^ 3 * b ^ 3) : a * b = b * a := by
  by_cases hnc : ∀ u v : G, u * v = v * u
  · exact hnc a b
  haveI := Fact.mk Nat.prime_two
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 3) hG
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hZnt := hp.center_nontrivial
  have hZ1 : 1 < Nat.card (center G) := Finite.one_lt_card_iff_nontrivial.mpr hZnt
  have hZd : Nat.card (center G) ∣ 2 ^ 3 := by
    have := card_subgroup_dvd_card (center G); rwa [hG] at this
  obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hZd
  have hmul := (center G).card_mul_index
  rw [hG] at hmul
  have hncyc : ¬ IsCyclic (G ⧸ center G) := by
    intro hc
    apply hnc
    letI := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (center G))
      (by rw [QuotientGroup.ker_mk'])
    exact fun u v => mul_comm u v
  have hidx : (center G).index = Nat.card (G ⧸ center G) := rfl
  have hk1 : k = 1 := by
    have h0 : k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hk; omega
    have h3 : k ≠ 3 := by
      intro h3; subst h3
      have htop : center G = ⊤ := eq_top_of_card_eq _ (by rw [hk, hG]; rfl)
      apply hnc
      intro u v
      have hv : v ∈ center G := htop ▸ mem_top v
      exact (mem_center_iff.mp hv u)
    have h2 : k ≠ 2 := by
      intro h2; subst h2
      rw [hk] at hmul
      have : Nat.card (G ⧸ center G) = 2 := by rw [← hidx]; omega
      exact hncyc (isCyclic_of_prime_card this)
    omega
  subst hk1
  have hq : Nat.card (G ⧸ center G) = 4 := by rw [← hidx]; rw [hk] at hmul; omega
  have hsqc : ∀ u : G, u ^ 2 ∈ center G := by
    intro u
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    have hd : orderOf (u : G ⧸ center G) ∣ 2 ^ 2 := by
      have := orderOf_dvd_natCard (u : G ⧸ center G); rwa [hq] at this
    obtain ⟨j, hj2, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have : j ≠ 2 := by
      intro hj'; subst hj'
      exact hncyc (isCyclic_of_orderOf_eq_card (u : G ⧸ center G) (by rw [hj, hq]; rfl))
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hj]
    have : j ≤ 1 := by omega
    exact pow_dvd_pow 2 this
  have hcs : ∀ u v : G, u ^ 2 * v = v * u ^ 2 := fun u v => (mem_center_iff.mp (hsqc u) v).symm
  -- (ab)^3 = a^3 b^3 gives (ba)^2 = a^2 b^2
  have h1 : (b * a) ^ 2 = a ^ 2 * b ^ 2 := by
    have e1 : (a * b) ^ 3 = a * (b * a) ^ 2 * b := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have e2 : a ^ 3 * b ^ 3 = a * (a ^ 2 * b ^ 2) * b := by
      rw [pow_succ' a 2, pow_succ b 2]; simp only [mul_assoc]
    rw [e1, e2] at h
    exact mul_left_cancel (mul_right_cancel h)
  have h2 : (b * a) * (b * a) = a * (a * b ^ 2) := by
    rw [← pow_two, h1, pow_two a, mul_assoc]
  have h3 : a * b ^ 2 = b * (b * a) := by rw [← hcs b a, pow_two, mul_assoc]
  rw [h3, mul_assoc] at h2
  -- b (a (b a)) = a (b (b a))
  have h4 : b * a * (b * a) = a * b * (b * a) := by rw [mul_assoc a b, ← h2, mul_assoc]
  exact (mul_right_cancel h4).symm

lemma cube_law_lt_twelve {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 12) (a b : G)
    (h : (a * b) ^ 3 = a ^ 3 * b ^ 3) : a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hc : ∀ q : ℕ, q.Prime → Nat.card G = q → a * b = b * a := by
    intro q hq hGq
    haveI := Fact.mk hq
    haveI := isCyclic_of_prime_card hGq
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have hsq : ∀ q : ℕ, q.Prime → Nat.card G = q ^ 2 → a * b = b * a := by
    intro q hq hGq
    haveI := Fact.mk hq
    exact (IsPGroup.commGroupOfCardEqPrimeSq (p := q) hGq).mul_comm a b
  obtain ⟨n, hn⟩ : ∃ n, Nat.card G = n := ⟨_, rfl⟩
  rw [hn] at hG hpos
  interval_cases n
  · haveI : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hn).1
    exact Subsingleton.elim _ _
  · exact hc 2 Nat.prime_two hn
  · exact hc 3 Nat.prime_three hn
  · exact hsq 2 Nat.prime_two hn
  · exact hc 5 Nat.prime_five hn
  · exact cube_law_two_p 3 Nat.prime_three (by decide) hn a b h
  · exact hc 7 (by norm_num) hn
  · exact cube_law_eight hn a b h
  · exact hsq 3 Nat.prime_three hn
  · exact cube_law_two_p 5 Nat.prime_five (by decide) hn a b h
  · exact hc 11 (by norm_num) hn

/-- x.grp.foundations.exponents.18.solution -/
theorem exponents18 :
    (∀ a b : Perm (Fin 3), a * b ≠ b * a → (a * b) ^ 3 ≠ a ^ 3 * b ^ 3) ∧
    (∃ a b : alternatingGroup (Fin 4), (a : Perm (Fin 4)) = c[1, 2, 3] ∧
      (b : Perm (Fin 4)) = c[0, 1, 3] ∧ ((a * b : alternatingGroup (Fin 4)) : Perm (Fin 4)) = c[0, 2, 3]
      ∧ ((b * a : alternatingGroup (Fin 4)) : Perm (Fin 4)) = c[0, 1, 2] ∧ a * b ≠ b * a ∧
      orderOf a = 3 ∧ orderOf b = 3 ∧ orderOf (a * b) = 3 ∧
      (a * b) ^ 3 = 1 ∧ a ^ 3 * b ^ 3 = 1) ∧
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 →
      ∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3 → a * b = b * a) := by
  refine ⟨by decide, ?_, ?_, fun G _ _ hG a b h => cube_law_lt_twelve hG a b h⟩
  · have o : ∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x ≠ 1 → orderOf x = 3 :=
      fun x h1 h2 => orderOf_eq_prime h1 h2
    refine ⟨⟨c[1, 2, 3], by rw [Perm.mem_alternatingGroup]; decide⟩,
      ⟨c[0, 1, 3], by rw [Perm.mem_alternatingGroup]; decide⟩, rfl, rfl, by decide, by decide,
      by decide, o _ (by decide) (by decide), o _ (by decide) (by decide),
      o _ (by decide) (by decide), by decide, by decide⟩
  · rw [Nat.card_eq_fintype_card]; decide

/-! ### first consequences 07 -/

/-- x.grp.foundations.first-consequences.07.solution -/
theorem firstConsequences07 :
    (∀ (S : Type*) [Semigroup S] (e : S), (∀ x, e * x = x) → ∀ a b c : S, a * b = e → b * c = e →
      ((b * a) * e = (b * a) * (b * c)) ∧ ((b * a) * (b * c) = b * (a * b) * c) ∧
      (b * (a * b) * c = b * (e * c)) ∧ (b * (e * c) = b * c) ∧ (b * c = e) ∧
      (b * a = e → a * e = a * (b * a) ∧ a * (b * a) = (a * b) * a ∧ (a * b) * a = e * a
        ∧ e * a = a)) ∧
    (∃ (op : Fin 2 → Fin 2 → Fin 2) (p q : Fin 2), p ≠ q ∧ (∀ x y, op x y = y) ∧
      (∀ x y z, op (op x y) z = op x (op y z)) ∧ (∀ x, op p x = x) ∧ (∀ x, op x p = p) ∧
      op q p = p ∧ op p p = p ∧ op p q ≠ op (op p q) p ∧
      ¬ ∃ e : Fin 2, ∀ x, op e x = x ∧ op x e = x) := by
  constructor
  · intro S _ e he a b c hab hbc
    refine ⟨by rw [hbc], by simp only [mul_assoc], by rw [hab, mul_assoc], by rw [he], hbc, ?_⟩
    intro hba
    exact ⟨by rw [hba], (mul_assoc _ _ _).symm, by rw [hab], he a⟩
  · exact ⟨fun _ y => y, 0, 1, by decide, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
      fun _ => rfl, rfl, rfl, by decide, by decide⟩

/-! ### first consequences 13 -/

def IsGrp {S : Type*} (op : S → S → S) : Prop :=
  ∃ e, (∀ x, op e x = x ∧ op x e = x) ∧ ∀ x, ∃ y, op x y = e ∧ op y x = e

/-- x.grp.foundations.first-consequences.13.solution -/
theorem firstConsequences13 :
    (∃ op : Fin 2 → Fin 2 → Fin 2, (∀ x y, op x y = x) ∧
      (∀ x y z, op (op x y) z = op x (op y z)) ∧
      (∀ a, Set.range (fun s => op s a) = Set.univ) ∧
      Set.range (fun s => op 0 s) = {0} ∧ ({0} : Set (Fin 2)) ≠ Set.univ ∧ ¬ IsGrp op) ∧
    (∀ (G : Type*) [Group G] (a : G), Set.range (fun s => a * s) = Set.univ) ∧
    (∀ (S : Type*) [Semigroup S] [Nonempty S], (∀ a : S, Set.range (fun s => s * a) = Set.univ) →
      (∃ a0 : S, Set.range (fun s => a0 * s) = Set.univ) → IsGrp (fun x y : S => x * y)) ∧
    ((∀ x y z : ZMod 2, x * y * z = x * (y * z)) ∧
      Set.range (fun s : ZMod 2 => 1 * s) = Set.univ ∧
      Set.range (fun s : ZMod 2 => s * 1) = Set.univ ∧
      ¬ IsGrp (fun x y : ZMod 2 => x * y)) ∧
    (∀ (M : Type*) [Monoid M], Set.range (fun s : M => 1 * s) = Set.univ ∧
      Set.range (fun s : M => s * 1) = Set.univ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x _ => x, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro a
      exact Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
    · ext y
      simp [eq_comm]
    · intro h
      have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
      simp at this
    · rintro ⟨e, he, -⟩
      have h0 : e = 0 := (he 0).1
      have h1 : e = 1 := (he 1).1
      exact absurd (h0.symm.trans h1) (by decide)
  · intro G _ a
    exact Set.eq_univ_of_forall fun y => ⟨a⁻¹ * y, by simp⟩
  · intro S _ _ hS ⟨a0, ha0⟩
    have solve : ∀ a b : S, ∃ y, y * a = b := fun a b => by
      have : b ∈ Set.range (fun s => s * a) := hS a ▸ Set.mem_univ _
      exact this
    obtain ⟨e, he⟩ := solve a0 a0
    have left : ∀ b, e * b = b := by
      intro b
      have : b ∈ Set.range (fun s => a0 * s) := ha0 ▸ Set.mem_univ _
      obtain ⟨x, rfl⟩ := this
      show e * (a0 * x) = a0 * x
      rw [← mul_assoc, he]
    have inv : ∀ b : S, ∃ y, y * b = e := fun b => solve b e
    have right_inv : ∀ b y : S, y * b = e → b * y = e := by
      intro b y hy
      obtain ⟨z, hz⟩ := inv y
      calc b * y = e * (b * y) := (left _).symm
        _ = z * y * (b * y) := by rw [hz]
        _ = z * ((y * b) * y) := by simp only [mul_assoc]
        _ = e := by rw [hy, left, hz]
    refine ⟨e, fun x => ⟨left x, ?_⟩, fun x => ?_⟩
    · obtain ⟨y, hy⟩ := inv x
      show x * e = x
      rw [← hy, ← mul_assoc, right_inv x y hy, left]
    · obtain ⟨y, hy⟩ := inv x
      exact ⟨y, right_inv x y hy, hy⟩
  · refine ⟨fun x y z => mul_assoc x y z, ?_, ?_, ?_⟩
    · exact Set.eq_univ_of_forall fun y => ⟨y, one_mul y⟩
    · exact Set.eq_univ_of_forall fun y => ⟨y, mul_one y⟩
    · rintro ⟨e, he, hi⟩
      have e1 : e = 1 := by
        have := (he 1).1
        simpa using this
      obtain ⟨y, hy, -⟩ := hi 0
      simp only [zero_mul] at hy
      rw [e1] at hy
      exact zero_ne_one hy
  · intro M _
    exact ⟨Set.eq_univ_of_forall fun y => ⟨y, one_mul y⟩,
      Set.eq_univ_of_forall fun y => ⟨y, mul_one y⟩⟩

/-! ### first consequences 14 -/

lemma idem_power {M : Type*} [Monoid M] [Finite M] (a : M) :
    ∃ i k : ℕ, 1 ≤ i ∧ 1 ≤ k ∧ (∀ r, i ≤ r → a ^ r = a ^ (r + k)) ∧
      a ^ (i * k) * a ^ (i * k) = a ^ (i * k) := by
  obtain ⟨m, n, hmn, h⟩ : ∃ m n : ℕ, m < n ∧ a ^ (m + 1) = a ^ (n + 1) := by
    obtain ⟨m, n, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ (n + 1))
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨m, n, hl, h⟩
    · exact ⟨n, m, hl, h.symm⟩
  obtain ⟨k, hk, rfl⟩ : ∃ k, 1 ≤ k ∧ n = m + k := ⟨n - m, by omega, by omega⟩
  have step : ∀ r, m + 1 ≤ r → a ^ r = a ^ (r + k) := by
    intro r hr
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [pow_add, h, ← pow_add]
    congr 1
    omega
  have many : ∀ t r, m + 1 ≤ r → a ^ r = a ^ (r + t * k) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro r hr
      rw [ih r hr, step (r + t * k) (by omega)]
      congr 1
      ring
  refine ⟨m + 1, k, by omega, hk, step, ?_⟩
  rw [← pow_add]
  exact (many (m + 1) ((m + 1) * k) (Nat.le_mul_of_pos_right _ hk)).symm

lemma idem_key (S : Type*) [Semigroup S] [Finite S] (a : S) : ∃ i k : ℕ, 1 ≤ i ∧ 1 ≤ k ∧
    (∀ r, i ≤ r → (a : WithOne S) ^ r = (a : WithOne S) ^ (r + k)) ∧
    ∃ x : S, (x : WithOne S) = (a : WithOne S) ^ (i * k) ∧ x * x = x := by
  haveI : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  obtain ⟨i, k, hi, hk, h1, h2⟩ := idem_power (a : WithOne S)
  have pos : ∀ n, 1 ≤ n → ∃ x : S, (x : WithOne S) = (a : WithOne S) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨a, (pow_one _).symm⟩
    | succ n _ ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨x * a, by rw [pow_succ, ← hx, WithOne.coe_mul]⟩
  obtain ⟨x, hx⟩ := pos (i * k) (Nat.mul_pos hi hk)
  refine ⟨i, k, hi, hk, h1, x, hx, ?_⟩
  rw [← hx, ← WithOne.coe_mul] at h2
  exact WithOne.coe_inj.mp h2

lemma idem_exists (S : Type*) [Semigroup S] [Finite S] [Nonempty S] : ∃ x : S, x * x = x := by
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨_, _, _, _, _, x, _, hx⟩ := idem_key S a
  exact ⟨x, hx⟩

/-- x.grp.foundations.first-consequences.14.solution -/
theorem firstConsequences14 :
    (∀ (S : Type*) [Semigroup S] [Finite S] (a : S), ∃ i k : ℕ, 1 ≤ i ∧ 1 ≤ k ∧
      (∀ r, i ≤ r → (a : WithOne S) ^ r = (a : WithOne S) ^ (r + k)) ∧
      ∃ x : S, (x : WithOne S) = (a : WithOne S) ^ (i * k) ∧ x * x = x) ∧
    (∀ (S : Type*) [Semigroup S] [Finite S] [Nonempty S], ∃ x : S, x * x = x) ∧
    (Infinite ℕ+ ∧ ∀ n : ℕ+, n + n ≠ n) ∧
    (∀ (S : Type*) [Semigroup S] [Finite S] [Nonempty S], (∀ a b c : S, a * b = a * c → b = c) →
      (∀ a b c : S, b * a = c * a → b = c) → IsGrp (fun x y : S => x * y)) ∧
    (∃ op : Fin 2 → Fin 2 → Fin 2, (∀ x y, op x y = y) ∧ (∀ x y z, op (op x y) z = op x (op y z)) ∧
      (∀ a b c, op a b = op a c → b = c) ∧ op 0 0 = 0 ∧ (¬ ∃ e, ∀ x, op e x = x ∧ op x e = x)) ∧
    (∃ op : Fin 2 → Fin 2 → Fin 2, (∀ x y, op x y = x) ∧ (∀ x y z, op (op x y) z = op x (op y z)) ∧
      (∀ a b c, op b a = op c a → b = c) ∧ ¬ IsGrp op) := by
  refine ⟨fun S _ _ a => idem_key S a, fun S _ _ _ => idem_exists S, ⟨inferInstance, ?_⟩, ?_, ?_, ?_⟩
  · intro n h
    have := congrArg PNat.val h
    rw [PNat.add_coe] at this
    have := n.pos
    omega
  · intro S _ _ _ lc rc
    obtain ⟨e, he⟩ := idem_exists S
    have hl : ∀ x, e * x = x := fun x => lc e _ _ (by rw [← mul_assoc, he])
    have hr : ∀ x, x * e = x := fun x => rc e _ _ (by rw [mul_assoc, he])
    refine ⟨e, fun x => ⟨hl x, hr x⟩, fun x => ?_⟩
    have inj : Function.Injective (fun y => x * y) := fun _ _ h => lc x _ _ h
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective inj e
    refine ⟨y, hy, rc y _ _ ?_⟩
    have hy' : x * y = e := hy
    show y * x * y = e * y
    rw [mul_assoc, hy', hr, hl]
  · exact ⟨fun _ y => y, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ h => h, rfl, by decide⟩
  · refine ⟨fun x _ => x, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ h => h, ?_⟩
    rintro ⟨e, he, -⟩
    have h0 : e = 0 := (he 0).1
    have h1 : e = 1 := (he 1).1
    exact absurd (h0.symm.trans h1) (by decide)

/-! ### generated subgroup 04 -/

/-- x.grp.foundations.generated-subgroup.04.solution -/
theorem generatedSubgroup04 :
    (∃ S T : Set (Perm (Fin 3)), S = {swap 0 1} ∧ T = {swap 0 2} ∧
      Nat.card (Set.image2 (· * ·) (closure S : Set (Perm (Fin 3))) (closure T)) = 4 ∧
      Nat.card (closure (S ∪ T)) = 6 ∧
      (closure (S ∪ T) : Set (Perm (Fin 3))) ≠
        Set.image2 (· * ·) (closure S : Set (Perm (Fin 3))) (closure T)) ∧
    (({2, 3} ∩ {1} : Set ℤ) = ∅ ∧ AddSubgroup.closure (({2, 3} ∩ {1} : Set ℤ)) = ⊥ ∧
      AddSubgroup.closure ({2, 3} : Set ℤ) = ⊤ ∧ AddSubgroup.closure ({1} : Set ℤ) = ⊤ ∧
      AddSubgroup.closure (({2, 3} ∩ {1} : Set ℤ)) ≠
        AddSubgroup.closure ({2, 3} : Set ℤ) ⊓ AddSubgroup.closure ({1} : Set ℤ)) ∧
    (∀ (G : Type*) [Group G] (S T : Set G), closure (S ∩ T) ≤ closure S ⊓ closure T) ∧
    (AddSubgroup.closure ({1} : Set (ZMod 6)) = AddSubgroup.closure ({2, 3} : Set (ZMod 6)) ∧
      Nat.card ({1} : Set (ZMod 6)) = 1 ∧ Nat.card ({2, 3} : Set (ZMod 6)) = 2) ∧
    (∀ (G : Type*) [Group G] (S T : Set G), closure (S ∪ T) = closure S ⊔ closure T) ∧
    (∃ A C : GL (Fin 2) ℝ, (A : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] ∧
      (C : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, -1] ∧ orderOf A = 4 ∧ orderOf C = 3 ∧
      (Subgroup.closure ({A, C} : Set (GL (Fin 2) ℝ)) : Set (GL (Fin 2) ℝ)).Infinite) := by
  refine ⟨?_, ?_, fun G _ S T => ?_, ?_, fun G _ S T => closure_union S T, ?_⟩
  · refine ⟨_, _, rfl, rfl, ?_⟩
    have two : ∀ t : Perm (Fin 3), t * t = 1 → (closure {t} : Set (Perm (Fin 3))) = {1, t} := by
      intro t ht
      have inv : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht
      ext g
      constructor
      · intro hg
        induction hg using closure_induction with
        | mem x hx => exact Or.inr hx
        | one => exact Or.inl rfl
        | mul x y _ _ hx hy =>
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [ht]
        | inv x _ hx => rcases hx with rfl | rfl <;> simp [inv]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact subset_closure rfl
    have hprod : Set.image2 (· * ·) (closure {swap (0 : Fin 3) 1} : Set (Perm (Fin 3)))
        (closure {swap (0 : Fin 3) 2}) =
        {1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} := by
      rw [two _ (swap_mul_self _ _), two _ (swap_mul_self _ _)]
      simp only [Set.image2_insert_left, Set.image2_singleton_left, Set.image_insert_eq,
        Set.image_singleton, one_mul, mul_one]
      ext g
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have htop : closure ({swap (0 : Fin 3) 1} ∪ {swap 0 2} : Set (Perm (Fin 3))) = ⊤ := by
      rw [eq_top_iff, ← Perm.closure_isSwap, closure_le]
      intro g hg
      have h1 : swap (0 : Fin 3) 1 ∈ closure ({swap (0 : Fin 3) 1} ∪ {swap 0 2} :
          Set (Perm (Fin 3))) := subset_closure (Or.inl rfl)
      have h2 : swap (0 : Fin 3) 2 ∈ closure ({swap (0 : Fin 3) 1} ∪ {swap 0 2} :
          Set (Perm (Fin 3))) := subset_closure (Or.inr rfl)
      have : ∀ g : Perm (Fin 3), (∃ x y : Fin 3, x ≠ y ∧ g = swap x y) →
          g = swap 0 1 ∨ g = swap 0 2 ∨ g = swap 0 1 * swap 0 2 * swap 0 1 := by decide
      rcases this g hg with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact mul_mem (mul_mem h1 h2) h1
    have c4 : Nat.card ({1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} : Set (Perm (Fin 3))) = 4 := by
      rw [Nat.card_eq_fintype_card]; decide
    have c6 : Nat.card (closure ({swap (0 : Fin 3) 1} ∪ {swap 0 2} : Set (Perm (Fin 3)))) = 6 := by
      rw [htop, card_top, Nat.card_eq_fintype_card]; decide
    refine ⟨by rw [hprod]; exact c4, c6, ?_⟩
    rw [htop, hprod]
    intro h
    have : swap (0 : Fin 3) 2 * swap 0 1 ∈
        ({1, swap 0 1, swap 0 2, swap 0 1 * swap 0 2} : Set (Perm (Fin 3))) :=
      h ▸ mem_top _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this
    decide
  · have h0 : ({2, 3} ∩ {1} : Set ℤ) = ∅ := by
      ext x; simp
    have h1 : AddSubgroup.closure ({1} : Set ℤ) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact AddSubgroup.mem_closure_singleton.mpr ⟨x, by simp⟩
    have h23 : AddSubgroup.closure ({2, 3} : Set ℤ) = ⊤ := by
      rw [eq_top_iff, ← h1, AddSubgroup.closure_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      have : (3 : ℤ) - 2 ∈ AddSubgroup.closure ({2, 3} : Set ℤ) :=
        sub_mem (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))
      rw [hx]; exact this
    refine ⟨h0, by rw [h0, AddSubgroup.closure_empty], h23, h1, ?_⟩
    rw [h0, AddSubgroup.closure_empty, h23, h1, inf_idem]
    exact bot_ne_top
  · exact le_inf (closure_mono Set.inter_subset_left) (closure_mono Set.inter_subset_right)
  · have h1 : AddSubgroup.closure ({1} : Set (ZMod 6)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
      exact AddSubgroup.mem_closure_singleton.mpr ⟨n, by simp⟩
    have h23 : AddSubgroup.closure ({2, 3} : Set (ZMod 6)) = ⊤ := by
      rw [eq_top_iff, ← h1, AddSubgroup.closure_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      have : (3 : ZMod 6) - 2 ∈ AddSubgroup.closure ({2, 3} : Set (ZMod 6)) :=
        sub_mem (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))
      rw [hx]; exact this
    refine ⟨by rw [h1, h23], ?_, ?_⟩ <;> rw [Nat.card_eq_fintype_card] <;> decide
  · have mk : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = 1 →
        ∃ A : GL (Fin 2) ℝ, (A : Matrix (Fin 2) (Fin 2) ℝ) = M := fun M h =>
      ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [h]; exact one_ne_zero), rfl⟩
    obtain ⟨A, hA⟩ := mk !![0, -1; 1, 0] (by norm_num [Matrix.det_fin_two])
    obtain ⟨C, hC⟩ := mk !![0, 1; -1, -1] (by norm_num [Matrix.det_fin_two])
    have A2 : A ^ 2 ≠ 1 := by
      intro h
      have := congrArg (fun U : GL (Fin 2) ℝ => (U : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
      simp [hA, pow_two, Matrix.mul_apply, Fin.sum_univ_two] at this
      norm_num at this
    have A4 : A ^ 4 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hA]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    have C1 : C ≠ 1 := by
      intro h
      have := congrArg (fun U : GL (Fin 2) ℝ => (U : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
      simp [hC] at this
    have C3 : C ^ 3 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hC]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨A, C, hA, hC, orderOf_eq_prime_pow (p := 2) (n := 1) A2 A4,
      orderOf_eq_prime C3 C1, ?_⟩
    have hAC : ((A * C : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := by
      rw [Units.val_mul, hA, hC]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hpow : ∀ n : ℕ, (((A * C) ^ n : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
        = !![1, (n : ℝ); 0, 1] := by
      intro n
      induction n with
      | zero => simp [Matrix.one_fin_two]
      | succ n ih =>
        rw [pow_succ, Units.val_mul, ih, hAC]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have inj : Function.Injective (fun n : ℕ => (A * C) ^ n) := by
      intro m n h
      have := congrArg (fun U : GL (Fin 2) ℝ => (U : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
      simpa [hpow] using this
    refine Set.infinite_of_injective_forall_mem inj fun n => ?_
    exact pow_mem (mul_mem (subset_closure (Or.inl rfl)) (subset_closure (Or.inr rfl))) n

/-! ### generated subgroup 17 -/

section Dihedral
variable {G : Type*} [Group G]

/-- Two elements of order 2 generate a copy of the dihedral group of parameter `|ab|`. -/
lemma two_involutions (a b : G) (ha : orderOf a = 2) (hb : orderOf b = 2) :
    let c := a * b;
    (∀ k : ℤ, a * c ^ k = c ^ (-k) * a) ∧
    (∀ i j : ℤ, c ^ i * a ≠ c ^ j) ∧
    (closure ({a, b} : Set G) : Set G) =
      {g | ∃ k : ℤ, g = c ^ k} ∪ {g | ∃ k : ℤ, g = c ^ k * a} ∧
    Nonempty (DihedralGroup (orderOf c) ≃* closure ({a, b} : Set G)) := by
  intro c
  have a2 : a * a = 1 := by rw [← pow_two, ← ha]; exact pow_orderOf_eq_one a
  have b2 : b * b = 1 := by rw [← pow_two, ← hb]; exact pow_orderOf_eq_one b
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have a1 : a ≠ 1 := fun h => by rw [h, orderOf_one] at ha; omega
  have b1 : b ≠ 1 := fun h => by rw [h, orderOf_one] at hb; omega
  have ci : c⁻¹ = b * a := by simp [c, ai, bi]
  have conj : a * c * a⁻¹ = c⁻¹ := by
    rw [ci, ai]; simp only [c]; rw [← mul_assoc a a b, a2, one_mul]
  have rel : ∀ k : ℤ, a * c ^ k = c ^ (-k) * a := by
    intro k
    have := conj_zpow (a := a) (b := c) (i := k)
    rw [conj, inv_zpow'] at this
    rw [this, inv_mul_cancel_right]
  have rel' : ∀ k : ℤ, c ^ k * a = a * c ^ (-k) := fun k => by rw [rel, neg_neg]
  have disj : ∀ i j : ℤ, c ^ i * a ≠ c ^ j := by
    intro i j h
    have h1 : a = c ^ (j - i) := by
      rw [sub_eq_neg_add, zpow_add, ← h, zpow_neg, inv_mul_cancel_left]
    have h2 : a * c * a⁻¹ = c := by
      have : Commute a c := by rw [h1]; exact Commute.zpow_self c _
      rw [this.eq, mul_inv_cancel_right]
    have h3 : c * c = 1 := by
      have : c = c⁻¹ := h2.symm.trans conj
      nth_rw 2 [this]; exact mul_inv_cancel c
    have h4 : ∀ k : ℤ, c ^ k = 1 ∨ c ^ k = c := by
      intro k
      have hz : c ^ (2 : ℤ) = 1 := by rw [zpow_two, h3]
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; rw [zpow_mul, hz, one_zpow]
      · right; rw [zpow_add, zpow_mul, hz, one_zpow, one_mul, zpow_one]
    rcases h4 (j - i) with h5 | h5
    · exact a1 (h1.trans h5)
    · have : a = a * b := h1.trans h5
      exact b1 (left_eq_mul.mp this)
  have set_eq : (closure ({a, b} : Set G) : Set G) =
      {g | ∃ k : ℤ, g = c ^ k} ∪ {g | ∃ k : ℤ, g = c ^ k * a} := by
    have m4 : ∀ i j : ℤ, (c ^ i * a) * (c ^ j * a) = c ^ (i - j) := by
      intro i j
      rw [mul_assoc, ← mul_assoc a, rel, mul_assoc (c ^ (-j)), a2, mul_one, ← zpow_add,
        sub_eq_add_neg]
    have m3 : ∀ i j : ℤ, (c ^ i * a) * c ^ j = c ^ (i - j) * a := by
      intro i j
      rw [mul_assoc, rel, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
    have ha' : a ∈ closure ({a, b} : Set G) := subset_closure (Or.inl rfl)
    have hc : c ∈ closure ({a, b} : Set G) := mul_mem ha' (subset_closure (Or.inr rfl))
    apply Set.Subset.antisymm
    · intro g hg
      induction hg using closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact Or.inr ⟨0, by simp⟩
        · rw [Set.mem_singleton_iff] at hx
          refine Or.inr ⟨-1, ?_⟩
          rw [hx, zpow_neg_one, ci, mul_assoc, a2, mul_one]
      | one => exact Or.inl ⟨0, by simp⟩
      | mul x y _ _ hx hy =>
        rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inl ⟨i + j, (zpow_add _ _ _).symm⟩
        · exact Or.inr ⟨i + j, by rw [← mul_assoc, ← zpow_add]⟩
        · exact Or.inr ⟨i - j, m3 i j⟩
        · exact Or.inl ⟨i - j, m4 i j⟩
      | inv x _ hx =>
        rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact Or.inl ⟨-i, (zpow_neg _ _).symm⟩
        · exact Or.inr ⟨i, by rw [mul_inv_rev, ai, ← zpow_neg, ← rel']⟩
    · rintro g (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact zpow_mem hc _
      · exact mul_mem (zpow_mem hc _) ha'
  refine ⟨rel, disj, set_eq, ?_⟩
  have hz : (zmultiplesHom (Additive G) (Additive.ofMul c)) (orderOf c : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, pow_orderOf_eq_one, ofMul_one]
  let f : ZMod (orderOf c) →+ Additive G := ZMod.lift (orderOf c) ⟨_, hz⟩
  let e : ZMod (orderOf c) → G := fun i => (f i).toMul
  have e_int : ∀ k : ℤ, e (k : ZMod (orderOf c)) = c ^ k := by
    intro k
    simp only [e, f, ZMod.lift_coe, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul]
  have e_add : ∀ i j, e (i + j) = e i * e j := fun i j => by simp only [e, map_add, toMul_add]
  have e_zero : e 0 = 1 := by simp only [e, map_zero, toMul_zero]
  have e_inj : ∀ i j, e i = e j → i = j := by
    intro i j h
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    rw [e_int, e_int, zpow_eq_zpow_iff_modEq] at h
    exact (ZMod.intCast_eq_intCast_iff m n _).mpr h
  have ea : ∀ i, a * e i = e (-i) * a := by
    intro i
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
    rw [← Int.cast_neg, e_int, e_int, rel]
  let F : DihedralGroup (orderOf c) → G := fun x =>
    match x with
    | .r i => e i
    | .sr i => a * e i
  have Fmul : ∀ x y, F (x * y) = F x * F y := by
    rintro (i | i) (j | j)
    · simp only [DihedralGroup.r_mul_r, F, e_add]
    · simp only [DihedralGroup.r_mul_sr, F]
      rw [← mul_assoc, ← neg_neg i, ← ea, mul_assoc, ← e_add, neg_neg, neg_add_eq_sub]
    · simp only [DihedralGroup.sr_mul_r, F, e_add, mul_assoc]
    · simp only [DihedralGroup.sr_mul_sr, F]
      rw [ea i, mul_assoc, ← mul_assoc a a, a2, one_mul, ← e_add, neg_add_eq_sub]
  have Fmem : ∀ x, F x ∈ closure ({a, b} : Set G) := by
    intro x
    rw [← SetLike.mem_coe, set_eq]
    rcases x with i | i <;> obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
    · exact Or.inl ⟨m, e_int m⟩
    · refine Or.inr ⟨-m, ?_⟩
      show a * e m = c ^ (-m) * a
      rw [e_int, rel]
  let Φ : DihedralGroup (orderOf c) →* closure ({a, b} : Set G) :=
    MonoidHom.mk' (fun x => ⟨F x, Fmem x⟩) (fun x y => Subtype.ext (Fmul x y))
  have no : ∀ i j, a * e i ≠ e j := by
    intro i j h
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    rw [e_int, e_int, rel] at h
    exact disj _ _ h
  refine ⟨MulEquiv.ofBijective Φ ⟨?_, ?_⟩⟩
  · intro x y h
    have h' : F x = F y := congrArg Subtype.val h
    rcases x with i | i <;> rcases y with j | j
    · rw [e_inj i j h']
    · exact absurd h'.symm (no _ _)
    · exact absurd h' (no _ _)
    · rw [e_inj i j (mul_left_cancel h')]
  · rintro ⟨g, hg⟩
    rw [← SetLike.mem_coe, set_eq] at hg
    rcases hg with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨.r k, Subtype.ext (e_int k)⟩
    · refine ⟨.sr ((-k : ℤ) : ZMod (orderOf c)), Subtype.ext ?_⟩
      show a * e ((-k : ℤ) : ZMod (orderOf c)) = c ^ k * a
      rw [e_int, rel, neg_neg]

lemma two_involutions_card (a b : G) (ha : orderOf a = 2) (hb : orderOf b = 2) :
    Nat.card (closure ({a, b} : Set G)) = 2 * orderOf (a * b) := by
  obtain ⟨-, -, -, ⟨f⟩⟩ := two_involutions a b ha hb
  rw [← Nat.card_congr f.toEquiv, DihedralGroup.nat_card]

end Dihedral

set_option maxHeartbeats 2000000 in
/-- x.grp.foundations.generated-subgroup.17.solution -/
theorem generatedSubgroup17 :
    (∃ a b : Perm (Fin 3), a = swap 0 1 ∧ b = swap 1 2 ∧ orderOf a = 2 ∧ orderOf b = 2 ∧
      a * b = c[0, 1, 2] ∧ orderOf (a * b) = 3 ∧ Nat.card (closure ({a, b} : Set _)) = 6 ∧
      closure ({a, b} : Set (Perm (Fin 3))) = ⊤) ∧
    (∃ a b : Perm (Fin 4), a = swap 0 1 ∧ b = swap 2 3 ∧ orderOf a = 2 ∧ orderOf b = 2 ∧
      Commute a b ∧ orderOf (a * b) = 2 ∧ Nat.card (closure ({a, b} : Set _)) = 4 ∧
      (closure ({a, b} : Set _) : Set (Perm (Fin 4))) = {1, a, b, a * b}) ∧
    (∃ a b c : Perm (Fin 4), a = swap 0 1 * swap 2 3 ∧ b = swap 0 2 ∧ orderOf a = 2 ∧
      orderOf b = 2 ∧ c = a * b ∧ c = c[0, 3, 2, 1] ∧ orderOf c = 4 ∧
      Nat.card (closure ({a, b} : Set _)) = 8 ∧
      (closure ({a, b} : Set _) : Set (Perm (Fin 4))) =
        {1, c, c ^ 2, c ^ 3, a, c * a, c ^ 2 * a, c ^ 3 * a} ∧
      c ^ 2 = swap 0 2 * swap 1 3 ∧ c ^ 3 = c[0, 1, 2, 3] ∧ c * a = swap 1 3 ∧
      c ^ 2 * a = swap 0 3 * swap 1 2 ∧ c ^ 3 * a = swap 0 2 ∧
      [1, c, c ^ 2, c ^ 3, a, c * a, c ^ 2 * a, c ^ 3 * a].Nodup) ∧
    (∃ a b : Perm ℝ, (∀ x, a x = -x) ∧ (∀ x, b x = 1 - x) ∧ orderOf a = 2 ∧ orderOf b = 2 ∧
      (∀ x, (a * b) x = x - 1) ∧ (∀ x, (b * a) x = x + 1) ∧ orderOf (a * b) = 0 ∧
      Infinite (closure ({a, b} : Set (Perm ℝ)))) ∧
    (∀ (G : Type*) [Group G] (a b : G), orderOf a = 2 → orderOf b = 2 →
      (0 < orderOf (a * b) → Nat.card (closure ({a, b} : Set G)) = 2 * orderOf (a * b)) ∧
      (orderOf (a * b) = 0 → Infinite (closure ({a, b} : Set G))) ∧
      (∀ k : ℤ, a * (a * b) ^ k = (a * b) ^ (-k) * a) ∧
      (∀ i j : ℤ, (a * b) ^ i * a ≠ (a * b) ^ j) ∧
      (closure ({a, b} : Set G) : Set G) =
        {g | ∃ k : ℤ, g = (a * b) ^ k} ∪ {g | ∃ k : ℤ, g = (a * b) ^ k * a} ∧
      Nonempty (DihedralGroup (orderOf (a * b)) ≃* closure ({a, b} : Set G)) ∧
      (orderOf (a * b) = 1 → a = b)) ∧
    IsKleinFour (DihedralGroup 2) ∧ Nat.card (DihedralGroup 1) = 2 := by
  have gen : ∀ (G : Type _) [Group G] (a b : G), orderOf a = 2 → orderOf b = 2 →
      orderOf (a * b) = 0 → Infinite (closure ({a, b} : Set G)) := by
    intro G _ a b ha hb h0
    obtain ⟨-, -, -, ⟨f⟩⟩ := two_involutions a b ha hb
    rw [h0] at f
    haveI : Infinite (DihedralGroup 0) :=
      Infinite.of_injective (fun i : ℤ => DihedralGroup.r (n := 0) i)
        (fun _ _ h => DihedralGroup.r.inj h)
    exact Infinite.of_injective f f.injective
  have o2 : ∀ {n : ℕ} (x : Perm (Fin n)), x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 :=
    fun x h1 h2 => orderOf_eq_prime h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, inferInstance, DihedralGroup.nat_card⟩
  · have ha := o2 (swap (0 : Fin 3) 1) (by decide) (by decide)
    have hb := o2 (swap (1 : Fin 3) 2) (by decide) (by decide)
    have hab : orderOf (swap (0 : Fin 3) 1 * swap 1 2) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    have hc := two_involutions_card _ _ ha hb
    rw [hab] at hc
    refine ⟨_, _, rfl, rfl, ha, hb, by decide, hab, hc, ?_⟩
    apply eq_top_of_card_eq
    rw [hc, Nat.card_eq_fintype_card]; decide
  · have ha := o2 (swap (0 : Fin 4) 1) (by decide) (by decide)
    have hb := o2 (swap (2 : Fin 4) 3) (by decide) (by decide)
    have hab : orderOf (swap (0 : Fin 4) 1 * swap 2 3) = 2 := o2 _ (by decide) (by decide)
    have hc := two_involutions_card _ _ ha hb
    rw [hab] at hc
    have comm : Commute (swap (0 : Fin 4) 1) (swap 2 3) := by
      unfold Commute SemiconjBy; decide
    refine ⟨_, _, rfl, rfl, ha, hb, comm, hab, hc, ?_⟩
    symm
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · have h1 : swap (0 : Fin 4) 1 ∈ closure ({swap 0 1, swap 2 3} : Set (Perm (Fin 4))) :=
        subset_closure (Or.inl rfl)
      have h2 : swap (2 : Fin 4) 3 ∈ closure ({swap 0 1, swap 2 3} : Set (Perm (Fin 4))) :=
        subset_closure (Or.inr rfl)
      rintro g (rfl | rfl | rfl | hg)
      · exact one_mem _
      · exact h1
      · exact h2
      · rw [Set.mem_singleton_iff.mp hg]
        exact mul_mem h1 h2
    · have e4 : Set.ncard ({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Set (Perm (Fin 4))) = 4 := by
        rw [Set.ncard_eq_toFinset_card']; decide
      rw [e4, ← Nat.card_coe_set_eq]
      exact hc.le
  · have ha := o2 (swap (0 : Fin 4) 1 * swap 2 3) (by decide) (by decide)
    have hb := o2 (swap (0 : Fin 4) 2) (by decide) (by decide)
    have hab : orderOf (swap (0 : Fin 4) 1 * swap 2 3 * swap 0 2) = 4 :=
      orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have hc := two_involutions_card _ _ ha hb
    rw [hab] at hc
    refine ⟨_, _, _, rfl, rfl, ha, hb, rfl, by decide, hab, hc, ?_, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
    symm
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · have h1 : swap (0 : Fin 4) 1 * swap 2 3 ∈
          closure ({swap 0 1 * swap 2 3, swap 0 2} : Set (Perm (Fin 4))) :=
        subset_closure (Or.inl rfl)
      have h2 : swap (0 : Fin 4) 2 ∈
          closure ({swap 0 1 * swap 2 3, swap 0 2} : Set (Perm (Fin 4))) :=
        subset_closure (Or.inr rfl)
      have h3 := mul_mem h1 h2
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | hg)
      · exact one_mem _
      · exact h3
      · exact pow_mem h3 2
      · exact pow_mem h3 3
      · exact h1
      · exact mul_mem h3 h1
      · exact mul_mem (pow_mem h3 2) h1
      · rw [Set.mem_singleton_iff.mp hg]
        exact mul_mem (pow_mem h3 3) h1
    · have e8 : ∀ a c : Perm (Fin 4), a = swap 0 1 * swap 2 3 → c = a * swap 0 2 →
          Set.ncard ({1, c, c ^ 2, c ^ 3, a, c * a, c ^ 2 * a, c ^ 3 * a} : Set (Perm (Fin 4))) = 8 := by
        intro a c h1 h2
        subst h2 h1
        rw [Set.ncard_eq_toFinset_card']; decide
      rw [e8 _ _ rfl rfl, ← Nat.card_coe_set_eq]
      exact hc.le
  · let a : Perm ℝ := Equiv.neg ℝ
    let b : Perm ℝ := Equiv.subLeft 1
    have hax : ∀ x, a x = -x := fun _ => rfl
    have hbx : ∀ x, b x = 1 - x := fun _ => rfl
    have ha : orderOf a = 2 := by
      refine orderOf_eq_prime ?_ ?_
      · ext x; rw [pow_two, Perm.mul_apply, hax, hax, neg_neg, Perm.one_apply]
      · intro h
        have := congrArg (fun f : Perm ℝ => f 1) h
        simp [hax] at this
        norm_num at this
    have hb : orderOf b = 2 := by
      refine orderOf_eq_prime ?_ ?_
      · ext x; rw [pow_two, Perm.mul_apply, hbx, hbx, sub_sub_cancel, Perm.one_apply]
      · intro h
        have := congrArg (fun f : Perm ℝ => f 0) h
        simp [hbx] at this
    have hab : ∀ x, (a * b) x = x - 1 := fun x => by
      rw [Perm.mul_apply, hax, hbx, neg_sub]
    have hba : ∀ x, (b * a) x = x + 1 := fun x => by
      rw [Perm.mul_apply, hbx, hax, sub_neg_eq_add, add_comm]
    have pw : ∀ n : ℕ, ∀ x, ((a * b) ^ n) x = x - n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro x
        rw [pow_succ, Perm.mul_apply, ih, hab]
        push_cast; ring
    have h0 : orderOf (a * b) = 0 := by
      rw [orderOf_eq_zero_iff']
      intro n hn h
      have := congrArg (fun f : Perm ℝ => f 0) h
      simp only [pw, Perm.one_apply, zero_sub, neg_eq_zero, Nat.cast_eq_zero] at this
      omega
    exact ⟨a, b, hax, hbx, ha, hb, hab, hba, h0, gen _ a b ha hb h0⟩
  · intro G _ a b ha hb
    obtain ⟨h1, h2, h3, h4⟩ := two_involutions a b ha hb
    refine ⟨fun _ => two_involutions_card a b ha hb, fun h0 => ?_, h1, h2, h3, h4, ?_⟩
    · obtain ⟨f⟩ := h4
      rw [h0] at f
      haveI : Infinite (DihedralGroup 0) :=
        Infinite.of_injective (fun i : ℤ => DihedralGroup.r (n := 0) i)
          (fun _ _ h => DihedralGroup.r.inj h)
      exact Infinite.of_injective f f.injective
    · intro h
      rw [orderOf_eq_one_iff] at h
      have b2 : b * b = 1 := by rw [← pow_two, ← hb]; exact pow_orderOf_eq_one b
      exact mul_right_cancel (h.trans b2.symm)

/-! ### generators and totient 05, 11 -/

open Arche.Lessons.Foundations.GeneratorsAndTotient in
lemma byFibres (G : Type*) [Group G] [Finite G] (d : ℕ) :
    Nat.card {x : G // orderOf x = d} =
      d.totient * Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := by
  haveI := Fintype.ofFinite G
  exact elementsOfOrderByCyclicSubgroupFibres d

lemma cardOrder {G : Type*} [Group G] [Fintype G] [DecidableEq G] (d n : ℕ) (P : G → Prop)
    [DecidablePred P] (h : ∀ x, orderOf x = d ↔ P x) (hn : Fintype.card {x // P x} = n) :
    Nat.card {x : G // orderOf x = d} = n := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, hn]

lemma ordP {G : Type*} [Monoid G] (p : ℕ) (x : G) (hp : p.Prime := by norm_num) :
    orderOf x = p ↔ x ^ p = 1 ∧ x ≠ 1 := by
  haveI := Fact.mk hp
  exact orderOf_eq_prime_iff

lemma ord4 {G : Type*} [Monoid G] (x : G) : orderOf x = 4 ↔ x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by
  constructor
  · intro h
    refine ⟨h ▸ pow_orderOf_eq_one x, fun h2 => ?_⟩
    have := orderOf_dvd_of_pow_eq_one h2
    rw [h] at this
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  · rintro ⟨h4, h2⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4

/-- x.grp.foundations.generators-and-totient.05.solution -/
theorem totient05 :
    (∀ (G : Type*) [Group G] [Finite G] (d : ℕ),
      d.totient ∣ Nat.card {x : G // orderOf x = d}) ∧
    (Nat.totient 4 = 2 ∧ ∀ (G : Type*) [Group G] [Finite G],
      Nat.card {x : G // orderOf x = 4} ≠ 9) ∧
    (Nat.totient 12 = 4 ∧ ∀ (G : Type*) [Group G] [Finite G],
      Nat.card {x : G // orderOf x = 12} ≠ 10) ∧
    (Nat.totient 7 = 6 ∧ Nat.card {x : Multiplicative (ZMod 7) // orderOf x = 7} = 6 ∧
      ∀ x : Multiplicative (ZMod 7), orderOf x = 7 ↔ x ≠ 1) ∧
    (Nat.totient 2 = 1 ∧
      IsKleinFour (Multiplicative (ZMod 2 × ZMod 2)) ∧
      Nat.card {x : Multiplicative (ZMod 2 × ZMod 2) // orderOf x = 2} = 3 ∧
      (∀ x : Multiplicative (ZMod 2 × ZMod 2), x ≠ 1 → x ^ 2 = 1 ∧ orderOf x = 2) ∧
      Nat.card {x : Perm (Fin 3) // orderOf x = 2} = 3 ∧
      (∀ x : Perm (Fin 3), orderOf x = 2 ↔ x.IsSwap)) := by
  have t4 : Nat.totient 4 = 2 := by decide
  have t12 : Nat.totient 12 = 4 := by decide
  have h7 : ∀ x : Multiplicative (ZMod 7), orderOf x = 7 ↔ x ≠ 1 := by
    intro x
    rw [ordP 7]
    have : ∀ y : Multiplicative (ZMod 7), y ^ 7 = 1 := by decide
    simp [this]
  have hv : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
  have h2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), orderOf x = 2 ↔ x ≠ 1 := by
    intro x
    rw [ordP 2]
    simp [hv]
  have h3 : ∀ x : Perm (Fin 3), orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := fun x => ordP 2 x
  refine ⟨?_, ⟨t4, ?_⟩, ⟨t12, ?_⟩, ⟨by decide, ?_, h7⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ d
    exact ⟨_, byFibres G d⟩
  · intro G _ _ h
    have := (byFibres G 4).symm.trans h
    rw [t4] at this
    omega
  · intro G _ _ h
    have := (byFibres G 12).symm.trans h
    rw [t12] at this
    omega
  · exact cardOrder 7 6 (fun x => x ≠ 1) h7 (by decide)
  · exact { card_four := by rw [Nat.card_eq_fintype_card]; rfl
            exponent_two := by
              rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
              exact fun g hg => (h2 g).mpr hg }
  · exact cardOrder 2 3 (fun x => x ≠ 1) h2 (by decide)
  · exact fun x hx => ⟨hv x, (h2 x).mpr hx⟩
  · exact cardOrder 2 3 _ h3 (by decide)
  · intro x
    rw [h3]
    unfold Perm.IsSwap
    revert x
    decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- x.grp.foundations.generators-and-totient.11.solution -/
theorem totient11 :
    let A := alternatingGroup (Fin 5);
    let S := Perm (Fin 4);
    (Nat.card {x : A // orderOf x = 2} = 15 ∧ Nat.card {x : A // orderOf x = 3} = 20 ∧
      Nat.card {x : A // orderOf x = 5} = 24 ∧
      Nat.card {H : Subgroup A // IsCyclic H ∧ Nat.card H = 2} = 15 ∧
      Nat.card {H : Subgroup A // IsCyclic H ∧ Nat.card H = 3} = 10 ∧
      Nat.card {H : Subgroup A // IsCyclic H ∧ Nat.card H = 5} = 6) ∧
    (Nat.card {x : S // orderOf x = 2} = 9 ∧ Nat.card {x : S // orderOf x = 3} = 8 ∧
      Nat.card {x : S // orderOf x = 4} = 6 ∧
      Nat.card {H : Subgroup S // IsCyclic H ∧ Nat.card H = 2} = 9 ∧
      Nat.card {H : Subgroup S // IsCyclic H ∧ Nat.card H = 3} = 4 ∧
      Nat.card {H : Subgroup S // IsCyclic H ∧ Nat.card H = 4} = 3 ∧
      Nat.card {x : S // x.IsSwap} = 6 ∧
      (∀ x : S, orderOf x = 4 ↔ x = c[0, 1, 2, 3] ∨ x = (c[0, 1, 2, 3])⁻¹ ∨
        x = c[0, 2, 1, 3] ∨ x = (c[0, 2, 1, 3])⁻¹ ∨
        x = c[0, 1, 3, 2] ∨ x = (c[0, 1, 3, 2])⁻¹)) ∧
    (1 + 15 + 20 + 24 = 60 ∧ Nat.card A = 60 ∧ 1 + 9 + 8 + 6 = 24 ∧ Nat.card S = 24 ∧
      (∀ x : A, x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 5) ∧
      (∀ x : S, x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 4)) ∧
    (∀ (n : ℕ) (x : Perm (Fin n)), x.cycleType.lcm = orderOf x) ∧
    (∀ x : A, (x : Perm (Fin 5)).cycleType = 0 ∨ (x : Perm (Fin 5)).cycleType = {2, 2} ∨
      (x : Perm (Fin 5)).cycleType = {3} ∨ (x : Perm (Fin 5)).cycleType = {5}) := by
  intro A S
  have a2 : Nat.card {x : A // orderOf x = 2} = 15 :=
    cardOrder 2 15 (fun x : A => x ^ 2 = 1 ∧ x ≠ 1) (fun x => ordP 2 x) (by decide)
  have a3 : Nat.card {x : A // orderOf x = 3} = 20 :=
    cardOrder 3 20 (fun x : A => x ^ 3 = 1 ∧ x ≠ 1) (fun x => ordP 3 x) (by decide)
  have a5 : Nat.card {x : A // orderOf x = 5} = 24 :=
    cardOrder 5 24 (fun x : A => x ^ 5 = 1 ∧ x ≠ 1) (fun x => ordP 5 x) (by decide)
  have s2 : Nat.card {x : S // orderOf x = 2} = 9 :=
    cardOrder 2 9 (fun x : S => x ^ 2 = 1 ∧ x ≠ 1) (fun x => ordP 2 x) (by unfold S; decide)
  have s3 : Nat.card {x : S // orderOf x = 3} = 8 :=
    cardOrder 3 8 (fun x : S => x ^ 3 = 1 ∧ x ≠ 1) (fun x => ordP 3 x) (by unfold S; decide)
  have s4 : Nat.card {x : S // orderOf x = 4} = 6 :=
    cardOrder 4 6 (fun x : S => x ^ 4 = 1 ∧ x ^ 2 ≠ 1) (fun x => ord4 x) (by unfold S; decide)
  have sub : ∀ (G : Type) [Group G] [Finite G] (d n m : ℕ), Nat.card {x : G // orderOf x = d} = n →
      0 < d.totient → n = d.totient * m →
      Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} = m := by
    intro G _ _ d n m h hd hm
    rw [byFibres G d, hm] at h
    exact Nat.eq_of_mul_eq_mul_left hd h
  have t2 : Nat.totient 2 = 1 := by decide
  have t3 : Nat.totient 3 = 2 := by decide
  have t4 : Nat.totient 4 = 2 := by decide
  have t5 : Nat.totient 5 = 4 := by decide
  have cA : Nat.card A = 60 := by
    rw [Nat.card_eq_fintype_card]; unfold A; decide
  have cS : Nat.card S = 24 := by
    rw [Nat.card_eq_fintype_card]; unfold S; decide
  refine ⟨⟨a2, a3, a5, sub A 2 15 15 a2 (by omega) (by omega), sub A 3 20 10 a3 (by omega) (by omega),
      sub A 5 24 6 a5 (by omega) (by omega)⟩,
    ⟨s2, s3, s4, sub S 2 9 9 s2 (by omega) (by omega), sub S 3 8 4 s3 (by omega) (by omega),
      sub S 4 6 3 s4 (by omega) (by omega), ?_, ?_⟩,
    ⟨rfl, cA, rfl, cS, ?_, ?_⟩, fun n x => Perm.lcm_cycleType x,
    (by unfold A; decide)⟩
  · have : Fintype.card {x : Perm (Fin 4) // ∃ a b, a ≠ b ∧ x = swap a b} = 6 := by decide
    rw [← this, ← Nat.card_eq_fintype_card]
    rfl
  · intro x
    rw [ord4]
    revert x
    unfold S
    decide
  · intro x
    have : ∀ y : A, y = 1 ∨ (y ^ 2 = 1 ∧ y ≠ 1) ∨ (y ^ 3 = 1 ∧ y ≠ 1) ∨ (y ^ 5 = 1 ∧ y ≠ 1) := by
      unfold A; decide
    rcases this x with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((ordP 2 x).mpr h))
    · exact Or.inr (Or.inr (Or.inl ((ordP 3 x).mpr h)))
    · exact Or.inr (Or.inr (Or.inr ((ordP 5 x).mpr h)))
  · intro x
    have : ∀ y : S, y = 1 ∨ (y ^ 2 = 1 ∧ y ≠ 1) ∨ (y ^ 3 = 1 ∧ y ≠ 1) ∨
        (y ^ 4 = 1 ∧ y ^ 2 ≠ 1) := by
      unfold S; decide
    rcases this x with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((ordP 2 x).mpr h))
    · exact Or.inr (Or.inr (Or.inl ((ordP 3 x).mpr h)))
    · exact Or.inr (Or.inr (Or.inr ((ord4 x).mpr h)))

/-! ### group axioms 09 -/

/-- x.grp.foundations.group-axioms.09.solution -/
theorem groupAxioms09 :
    ((2 : ZMod 4) * 2 = 0 ∧ (2 : ZMod 4) ≠ 0 ∧
      ¬ ∀ a b : ZMod 4, a ≠ 0 → b ≠ 0 → a * b ≠ 0) ∧
    (∀ n r s : ℕ, n = r * s → 1 < r → r < n → 1 < s → s < n → n ∣ r * s ∧ ¬ n ∣ r ∧ ¬ n ∣ s) ∧
    (∀ n : ℕ, 2 ≤ n →
      (∀ a b c : ZMod n, a * b * c = a * (b * c)) ∧ (∀ a b : ZMod n, a * b = b * a) ∧
      (∀ a : ZMod n, 1 * a = a) ∧ (1 : ZMod n) ≠ 0 ∧
      ((∀ a b : ZMod n, a ≠ 0 → b ≠ 0 → a * b ≠ 0) →
        ∀ a : ZMod n, a ≠ 0 → Set.InjOn (fun x => a * x) {x | x ≠ 0} ∧
          ∃ x : ZMod n, x ≠ 0 ∧ a * x = 1 ∧ x * a = 1)) ∧
    (∀ p : ℕ, p.Prime → (∀ a b : ZMod p, a ≠ 0 → b ≠ 0 → a * b ≠ 0) ∧
      (∀ a : ZMod p, a ≠ 0 → ∃ x : ZMod p, x ≠ 0 ∧ a * x = 1 ∧ x * a = 1) ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ p - 1 → a.Coprime p) := by
  have main : ∀ n : ℕ, 2 ≤ n → (∀ a b : ZMod n, a ≠ 0 → b ≠ 0 → a * b ≠ 0) →
      ∀ a : ZMod n, a ≠ 0 → Set.InjOn (fun x => a * x) {x | x ≠ 0} ∧
        ∃ x : ZMod n, x ≠ 0 ∧ a * x = 1 ∧ x * a = 1 := by
    intro n hn h3 a ha
    haveI : Fact (1 < n) := ⟨by omega⟩
    haveI : NeZero n := ⟨by omega⟩
    have inj : Set.InjOn (fun x => a * x) {x | x ≠ 0} := by
      intro x _ y _ hxy
      have : a * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hxy
      by_contra hne
      exact h3 a (x - y) ha (sub_ne_zero.mpr hne) this
    refine ⟨inj, ?_⟩
    have maps : Set.MapsTo (fun x => a * x) {x : ZMod n | x ≠ 0} {x | x ≠ 0} :=
      fun x hx => h3 a x ha hx
    have surj := (((Set.toFinite {x : ZMod n | x ≠ 0}).injOn_iff_bijOn_of_mapsTo maps).mp inj).surjOn
    obtain ⟨x, hx, hax⟩ := surj (show (1 : ZMod n) ∈ {x | x ≠ 0} from one_ne_zero)
    exact ⟨x, hx, hax, by rw [mul_comm]; exact hax⟩
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro n r s h h1 h2 h3 h4
    exact ⟨h ▸ dvd_rfl, fun d => absurd (Nat.le_of_dvd (by omega) d) (by omega),
      fun d => absurd (Nat.le_of_dvd (by omega) d) (by omega)⟩
  · intro n hn
    haveI : Fact (1 < n) := ⟨by omega⟩
    exact ⟨mul_assoc, mul_comm, one_mul, one_ne_zero, main n hn⟩
  · intro p hp
    haveI := Fact.mk hp
    have h3 : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun a b => mul_ne_zero
    refine ⟨h3, fun a ha => (main p hp.two_le h3 a ha).2, fun a h1 h2 => ?_⟩
    have := hp.two_le
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      fun d => absurd (Nat.le_of_dvd (by omega) d) (by omega))

/-! ### group axioms 14 -/

def star (c x y : ℝ) : ℝ := x + y + c * x * y

/-- `H` contains `0` and is a group under `star c` with identity `0`. -/
def StarGroup (c : ℝ) (H : Set ℝ) : Prop :=
  0 ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, star c x y ∈ H) ∧
    ∀ x ∈ H, ∃ y ∈ H, star c x y = 0 ∧ star c y x = 0

/-- x.grp.foundations.group-axioms.14.solution -/
theorem groupAxioms14 (c : ℝ) :
    ((∀ x y, star c x y = star c y x) ∧
      (∀ x y z, star c (star c x y) z = x + y + z + c * (x * y + x * z + y * z) + c ^ 2 * x * y * z) ∧
      (∀ x y z, star c (star c x y) z = star c x (star c y z)) ∧
      (∀ x, star c 0 x = x ∧ star c x 0 = x) ∧
      ((∀ x, ∃ y, star c x y = 0 ∧ star c y x = 0) ↔ c = 0)) ∧
    (c ≠ 0 →
      (∀ y, star c (-1 / c) y = -1 / c) ∧
      (∀ x, (∃ y, star c x y = 0 ∧ star c y x = 0) ↔ x ≠ -1 / c) ∧
      (∀ x, x ≠ -1 / c → star c x (-x / (1 + c * x)) = 0 ∧ -x / (1 + c * x) ≠ -1 / c) ∧
      StarGroup c {x | x ≠ -1 / c} ∧
      (∃ e : {x : ℝ // x ≠ -1 / c} ≃ ℝˣ, (∀ x, (e x : ℝ) = 1 + c * x.1) ∧
        (∀ u : ℝˣ, (e.symm u).1 = ((u : ℝ) - 1) / c) ∧
        ∀ x y : {x : ℝ // x ≠ -1 / c}, (e x : ℝ) * (e y : ℝ) = 1 + c * star c x.1 y.1) ∧
      (∀ H : Set ℝ, StarGroup c H ↔ ∃ K : Subgroup ℝˣ, H = {x | ∃ u ∈ K, (u : ℝ) = 1 + c * x}) ∧
      (∀ H : Set ℝ, StarGroup c H → -1 / c ∉ H) ∧
      StarGroup c {x | 0 < 1 + c * x} ∧
      StarGroup c {0, -2 / c} ∧ star c (-2 / c) (-2 / c) = 0 ∧ StarGroup c {0} ∧
      ({0, -2 / c} : Set ℝ) ≠ {x | x ≠ -1 / c} ∧ ({0} : Set ℝ) ≠ {x | x ≠ -1 / c} ∧
      ((∃ q : ℚ, c = q) →
        StarGroup c {x : ℝ | (∃ q : ℚ, x = q) ∧ x ≠ -1 / c} ∧
        {x : ℝ | ∃ q : ℚ, q ≠ 0 ∧ 1 + c * x = q} = {x : ℝ | (∃ q : ℚ, x = q) ∧ x ≠ -1 / c})) := by
  have comm : ∀ x y, star c x y = star c y x := fun x y => by unfold star; ring
  have hn : ∀ x, star c 0 x = x ∧ star c x 0 = x := fun x => by unfold star; constructor <;> ring
  have key : ∀ x y, 1 + c * star c x y = (1 + c * x) * (1 + c * y) := fun x y => by
    unfold star; ring
  have absorb : c ≠ 0 → ∀ y, star c (-1 / c) y = -1 / c := fun hc y => by
    unfold star; field_simp; ring
  have ne_iff : c ≠ 0 → ∀ x, x ≠ -1 / c ↔ 1 + c * x ≠ 0 := by
    intro hc x
    apply not_congr
    rw [eq_div_iff hc]
    constructor <;> intro h <;> linear_combination h
  have inv : c ≠ 0 → ∀ x, x ≠ -1 / c →
      star c x (-x / (1 + c * x)) = 0 ∧ -x / (1 + c * x) ≠ -1 / c := by
    intro hc x hx
    have h := (ne_iff hc x).mp hx
    have e : star c x (-x / (1 + c * x)) = 0 := by
      have e1 : (1 + c * x) * (-x / (1 + c * x)) = -x := mul_div_cancel₀ _ h
      unfold star; linear_combination e1
    refine ⟨e, (ne_iff hc _).mpr fun h0 => ?_⟩
    have := key x (-x / (1 + c * x))
    rw [e, h0] at this
    simp at this
  have no_inv : c ≠ 0 → ¬ ∃ y, star c (-1 / c) y = 0 := by
    rintro hc ⟨y, hy⟩
    rw [absorb hc] at hy
    exact (div_ne_zero (by norm_num) hc) hy
  have has_inv : c ≠ 0 → ∀ x, (∃ y, star c x y = 0 ∧ star c y x = 0) ↔ x ≠ -1 / c := by
    intro hc x
    constructor
    · rintro ⟨y, hy, -⟩ rfl
      exact no_inv hc ⟨y, hy⟩
    · intro hx
      exact ⟨_, (inv hc x hx).1, comm _ x ▸ (inv hc x hx).1⟩
  refine ⟨⟨comm, fun x y z => by unfold star; ring, fun x y z => by unfold star; ring, hn, ?_⟩, ?_⟩
  · constructor
    · intro h
      by_contra hc
      obtain ⟨y, hy, -⟩ := h (-1 / c)
      exact no_inv hc ⟨y, hy⟩
    · rintro rfl x
      exact ⟨-x, by unfold star; ring, by unfold star; ring⟩
  intro hc
  have val : ∀ u : ℝˣ, 1 + c * (((u : ℝ) - 1) / c) = u := fun u => by field_simp; ring
  have sub : ∀ K : Subgroup ℝˣ, StarGroup c {x | ∃ u ∈ K, (u : ℝ) = 1 + c * x} := by
    intro K
    refine ⟨⟨1, K.one_mem, by simp⟩, ?_, ?_⟩
    · rintro x ⟨u, hu, hux⟩ y ⟨v, hv, hvy⟩
      exact ⟨u * v, K.mul_mem hu hv, by rw [Units.val_mul, hux, hvy, key]⟩
    · rintro x ⟨u, hu, hux⟩
      have h : 1 + c * x ≠ 0 := hux ▸ u.ne_zero
      have hx := (ne_iff hc x).mpr h
      have e := (inv hc x hx).1
      refine ⟨_, ⟨u⁻¹, K.inv_mem hu, ?_⟩, e, comm _ x ▸ e⟩
      rw [Units.val_inv_eq_inv_val, hux]
      apply inv_eq_of_mul_eq_one_right
      rw [← key, e, mul_zero, add_zero]
  have avoid : ∀ H : Set ℝ, StarGroup c H → -1 / c ∉ H := by
    intro H h hm
    obtain ⟨y, _, hy, _⟩ := h.2.2 _ hm
    exact no_inv hc ⟨y, hy⟩
  have iff : ∀ H : Set ℝ, StarGroup c H ↔ ∃ K : Subgroup ℝˣ,
      H = {x | ∃ u ∈ K, (u : ℝ) = 1 + c * x} := by
    intro H
    constructor
    · intro h
      have nz : ∀ x ∈ H, 1 + c * x ≠ 0 := fun x hx =>
        (ne_iff hc x).mp fun e => avoid H h (e ▸ hx)
      let K : Subgroup ℝˣ :=
        { carrier := {u | ((u : ℝ) - 1) / c ∈ H}
          one_mem' := by simpa using h.1
          mul_mem' := by
            intro u v hu hv
            have := h.2.1 _ hu _ hv
            have e : star c (((u : ℝ) - 1) / c) (((v : ℝ) - 1) / c)
                = (((u * v : ℝˣ) : ℝ) - 1) / c := by
              rw [Units.val_mul]; unfold star; field_simp; ring
            rwa [e] at this
          inv_mem' := by
            intro u hu
            obtain ⟨y, hy, e, _⟩ := h.2.2 _ hu
            have k := key (((u : ℝ) - 1) / c) y
            rw [e, val, mul_zero, add_zero] at k
            have : ((u⁻¹ : ℝˣ) : ℝ) = 1 + c * y := by
              rw [Units.val_inv_eq_inv_val]
              exact inv_eq_of_mul_eq_one_right k.symm
            show (((u⁻¹ : ℝˣ) : ℝ) - 1) / c ∈ H
            rw [this, add_sub_cancel_left, mul_div_cancel_left₀ _ hc]
            exact hy }
      refine ⟨K, ?_⟩
      ext x
      constructor
      · intro hx
        refine ⟨Units.mk0 _ (nz x hx), ?_, rfl⟩
        show ((1 + c * x) - 1) / c ∈ H
        rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hc]
      · rintro ⟨u, hu, hux⟩
        have hu' : ((u : ℝ) - 1) / c ∈ H := hu
        rwa [hux, add_sub_cancel_left, mul_div_cancel_left₀ _ hc] at hu'
    · rintro ⟨K, rfl⟩
      exact sub K
  have pos : StarGroup c {x | 0 < 1 + c * x} := by
    refine ⟨by simp, ?_, ?_⟩
    · intro x hx y hy
      show 0 < 1 + c * star c x y
      rw [key]; exact mul_pos hx hy
    · intro x hx
      have hx' : x ≠ -1 / c := (ne_iff hc x).mpr (ne_of_gt hx)
      have e := (inv hc x hx').1
      refine ⟨_, ?_, e, comm _ x ▸ e⟩
      have k := key x (-x / (1 + c * x))
      rw [e, mul_zero, add_zero] at k
      exact pos_of_mul_pos_right (k ▸ one_pos) (le_of_lt hx)
  have two : star c (-2 / c) (-2 / c) = 0 := by unfold star; field_simp; ring
  have g2 : StarGroup c {0, -2 / c} := by
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · rintro x (rfl | rfl) y (rfl | rfl)
      · exact Or.inl (hn 0).1
      · exact Or.inr (hn _).1
      · exact Or.inr (hn _).2
      · exact Or.inl two
    · rintro x (rfl | rfl)
      · exact ⟨0, Or.inl rfl, (hn 0).1, (hn 0).1⟩
      · exact ⟨_, Or.inr rfl, two, two⟩
  have g1 : StarGroup c {0} := by
    refine ⟨rfl, ?_, ?_⟩
    · rintro x rfl y rfl; exact (hn 0).1
    · rintro x rfl; exact ⟨0, rfl, (hn 0).1, (hn 0).1⟩
  have one_ne : (1 / c : ℝ) ≠ -1 / c := by
    rw [Ne, div_left_inj₀ hc]; norm_num
  have one0 : (1 / c : ℝ) ≠ 0 := one_div_ne_zero hc
  refine ⟨absorb hc, has_inv hc, inv hc, ?_, ?_, iff, avoid, pos, g2, two, g1, ?_, ?_, ?_⟩
  · refine ⟨(ne_iff hc 0).mpr (by simp), ?_, ?_⟩
    · intro x hx y hy
      refine (ne_iff hc _).mpr ?_
      rw [key]
      exact mul_ne_zero ((ne_iff hc x).mp hx) ((ne_iff hc y).mp hy)
    · intro x hx
      have e := (inv hc x hx).1
      exact ⟨_, (inv hc x hx).2, e, comm _ x ▸ e⟩
  · refine ⟨{
      toFun := fun x => Units.mk0 (1 + c * x.1) ((ne_iff hc _).mp x.2)
      invFun := fun u => ⟨((u : ℝ) - 1) / c, (ne_iff hc _).mpr (by rw [val]; exact u.ne_zero)⟩
      left_inv := fun x => by
        apply Subtype.ext
        show (1 + c * x.1 - 1) / c = x.1
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc]
      right_inv := fun u => Units.ext (val u) }, fun _ => rfl, fun _ => rfl, fun x y => ?_⟩
    exact (key x.1 y.1).symm
  · intro h
    have : (1 / c) ∈ ({0, -2 / c} : Set ℝ) := h ▸ one_ne
    rcases this with h1 | h1
    · exact one0 h1
    · rw [Set.mem_singleton_iff, div_left_inj₀ hc] at h1
      norm_num at h1
  · intro h
    have : (1 / c) ∈ ({0} : Set ℝ) := h ▸ one_ne
    exact one0 this
  · rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      rintro rfl; apply hc; simpa using hq
    have eqs : {x : ℝ | ∃ r : ℚ, r ≠ 0 ∧ 1 + c * x = r} = {x : ℝ | (∃ r : ℚ, x = r) ∧ x ≠ -1 / c} := by
      ext x
      constructor
      · rintro ⟨r, hr, e⟩
        refine ⟨⟨(r - 1) / q, ?_⟩, (ne_iff hc x).mpr (by rw [e]; exact_mod_cast hr)⟩
        push_cast
        rw [← hq, ← e, add_sub_cancel_left, mul_div_cancel_left₀ _ hc]
      · rintro ⟨⟨r, rfl⟩, hx⟩
        have h := (ne_iff hc _).mp hx
        refine ⟨1 + q * r, fun h0 => h ?_, by push_cast; rw [hq]⟩
        rw [hq]; exact_mod_cast h0
    refine ⟨?_, eqs⟩
    rw [← eqs]
    refine ⟨⟨1, one_ne_zero, by simp⟩, ?_, ?_⟩
    · rintro x ⟨r, hr, e⟩ y ⟨s, hs, f⟩
      exact ⟨r * s, mul_ne_zero hr hs, by rw [key, e, f]; push_cast; ring⟩
    · rintro x ⟨r, hr, ex⟩
      have hx := (ne_iff hc x).mpr (by rw [ex]; exact_mod_cast hr)
      have e := (inv hc x hx).1
      refine ⟨_, ⟨r⁻¹, inv_ne_zero hr, ?_⟩, e, comm _ x ▸ e⟩
      have k := key x (-x / (1 + c * x))
      rw [e, mul_zero, add_zero, ex] at k
      rw [ex, Rat.cast_inv]
      exact (inv_eq_of_mul_eq_one_right k.symm).symm

/-! ### mixed sheet 05, 13, 19 -/

/-- x.grp.foundations.mixed-sheet.05.solution -/
theorem mixed05 (G : Type*) [Group G] (hsq : ∀ g : G, g ^ 2 = 1) :
    (∀ a b : G, a * b = b * a) ∧
    ((∃ x y z : G, x ≠ y ∧ x ≠ z ∧ y ≠ z) → ∃ H : Subgroup G, Nat.card H = 4) ∧
    (∀ a b : G, a ≠ 1 → b ≠ 1 → a ≠ b →
      ∃ H : Subgroup G, (H : Set G) = {1, a, b, a * b} ∧ Nat.card H = 4 ∧ IsKleinFour H ∧
        a ∈ H ∧ b ∈ H ∧ ∀ K : Subgroup G, a ∈ K → b ∈ K → H ≤ K ∧ (Nat.card K = 4 → K = H)) ∧
    (Nat.card G = 16 → Nat.card {H : Subgroup G // Nat.card H = 4} = 35) := by
  have mm : ∀ g : G, g * g = 1 := fun g => by rw [← pow_two, hsq]
  have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (mm g)
  have comm : ∀ a b : G, a * b = b * a := fun a b => by
    rw [← inv (a * b), mul_inv_rev, inv, inv]
  have four : ∀ a b : G, a ≠ 1 → b ≠ 1 → a ≠ b →
      ∃ H : Subgroup G, (H : Set G) = {1, a, b, a * b} ∧ Nat.card H = 4 ∧ IsKleinFour H ∧
        a ∈ H ∧ b ∈ H ∧ ∀ K : Subgroup G, a ∈ K → b ∈ K → H ≤ K ∧ (Nat.card K = 4 → K = H) := by
    intro a b ha hb hab
    have h1 : a * b ≠ 1 := fun h => hab (by
      rw [← inv b]; exact eq_inv_of_mul_eq_one_left h)
    have h2 : a * b ≠ a := fun h => hb (mul_left_cancel (a := a) (by rw [h, mul_one]))
    have h3 : a * b ≠ b := fun h => ha (mul_right_cancel (b := b) (by rw [h, one_mul]))
    have l1 : ∀ x y : G, x * (x * y) = y := fun x y => by rw [← mul_assoc, mm, one_mul]
    have l2 : b * (a * b) = a := by rw [comm a b, l1]
    have l3 : a * b * a = b := by rw [comm a b, mul_assoc, mm, mul_one]
    have l4 : a * b * b = a := by rw [mul_assoc, mm, mul_one]
    have l5 : b * a = a * b := comm b a
    let H : Subgroup G :=
      { carrier := {1, a, b, a * b}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp only [one_mul, mul_one, mm, l1, l2, l3, l4, l5, Set.mem_insert_iff,
              Set.mem_singleton_iff, true_or, or_true]
        inv_mem' := by
          intro x hx
          rwa [inv] }
    have hc : Nat.card H = 4 := by
      show Nat.card ({1, a, b, a * b} : Set G) = 4
      rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
        Set.ncard_pair h3.symm]
      · simp [hab, h2.symm]
      · simp [ha.symm, hb.symm, h1.symm]
    haveI : Finite H := Nat.finite_of_card_ne_zero (by omega)
    haveI : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hk : IsKleinFour H :=
      { card_four := hc
        exponent_two := by
          rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
          intro g hg
          exact orderOf_eq_prime (Subtype.ext (hsq g.1)) hg }
    refine ⟨H, rfl, hc, hk, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    intro K haK hbK
    have le : H ≤ K := by
      intro x hx
      rcases hx with rfl | rfl | rfl | hx
      · exact one_mem _
      · exact haK
      · exact hbK
      · rw [Set.mem_singleton_iff.mp hx]; exact mul_mem haK hbK
    refine ⟨le, fun hK => ?_⟩
    haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
    exact (eq_of_le_of_card_ge le (by omega)).symm
  refine ⟨comm, ?_, four, ?_⟩
  · rintro ⟨x, y, z, hxy, hxz, hyz⟩
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ a ≠ b := by
      by_cases hx : x = 1
      · exact ⟨y, z, fun h => hxy (hx.trans h.symm), fun h => hxz (hx.trans h.symm), hyz⟩
      by_cases hy : y = 1
      · exact ⟨x, z, hx, fun h => hyz (hy.trans h.symm), hxz⟩
      exact ⟨x, y, hx, hy, hxy⟩
    obtain ⟨H, -, hc, -⟩ := four a b ha hb hab
    exact ⟨H, hc⟩
  · intro h16
    classical
    haveI : Finite G := Nat.finite_of_card_ne_zero (by omega)
    haveI := Fintype.ofFinite G
    haveI : Fintype (Subgroup G) := Fintype.ofFinite _
    let P : Finset (Finset G) := (Finset.univ.erase 1).powersetCard 2
    let T : Finset (Subgroup G) := Finset.univ.filter fun H => Nat.card H = 4
    have hT : Nat.card {H : Subgroup G // Nat.card H = 4} = T.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hP : P.card = 105 := by
      simp only [P, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ← Nat.card_eq_fintype_card, h16]
      decide
    let R : Finset G → Subgroup G → Prop := fun s H => (s : Set G) ⊆ H
    have e1 : ∀ s ∈ P, (T.bipartiteAbove R s).card = 1 := by
      intro s hs
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
      have ha : a ≠ 1 := (Finset.mem_erase.mp (hsub (Finset.mem_insert_self _ _))).1
      have hb : b ≠ 1 := (Finset.mem_erase.mp (hsub (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))).1
      obtain ⟨H, -, hH, -, haH, hbH, huniq⟩ := four a b ha hb hab
      refine Finset.card_eq_one.mpr ⟨H, ?_⟩
      ext K
      simp only [Finset.mem_bipartiteAbove, T, R, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨hK, haK, hbK⟩
        exact (huniq K haK hbK).2 hK
      · rintro rfl
        exact ⟨hH, haH, hbH⟩
    have e2 : ∀ H ∈ T, (P.bipartiteBelow R H).card = 3 := by
      intro H hH
      have hH4 : Nat.card H = 4 := (Finset.mem_filter.mp hH).2
      let h : Finset G := Finset.univ.filter fun g => g ∈ H
      have hh : h.card = 4 := by
        rw [← hH4, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have : P.bipartiteBelow R H = (h.erase 1).powersetCard 2 := by
        ext s
        simp only [Finset.mem_bipartiteBelow, P, R, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨fun g hg => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (h1 hg)).1, ?_⟩, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3 hg⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨fun g hg => Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp (h1 hg)).1, Finset.mem_univ _⟩, h2⟩, fun g hg => ?_⟩
          exact (Finset.mem_filter.mp (Finset.mem_erase.mp (h1 hg)).2).2
      have m1 : (1 : G) ∈ h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem _⟩
      rw [this, Finset.card_powersetCard, Finset.card_erase_of_mem m1, hh]
      decide
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := P) (t := T)
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
      hP, smul_eq_mul, smul_eq_mul] at this
    omega

/-- x.grp.foundations.mixed-sheet.13.solution -/
theorem mixed13 :
    (∀ n a : ℕ, 4 < n → n = a ^ 2 → 2 < a ∧ 2 * a < n ∧ a ≠ 2 * a ∧ a * (2 * a) = 2 * n ∧
      2 * n ∣ (n - 1)! ∧ n ∣ (n - 1)!) ∧
    (∀ n : ℕ, 4 < n → ¬ n.Prime → n ∣ (n - 1)!) ∧
    ((3 : ℕ)! = 6 ∧ 6 % 4 = 2 ∧ ¬ 4 ∣ (3 : ℕ)!) ∧
    (∀ n : ℕ, 2 ≤ n →
      (n.Prime → ((n - 1)! : ZMod n) = -1) ∧ (n = 4 → ((n - 1)! : ZMod n) = 2) ∧
      (¬ n.Prime → n ≠ 4 → ((n - 1)! : ZMod n) = 0) ∧
      (((n - 1)! : ZMod n) = -1 ↔ n.Prime)) := by
  have two : ∀ n x y : ℕ, 0 < x → x < y → y < n → x * y ∣ (n - 1)! := by
    intro n x y hx hxy hy
    have h1 : x ∣ (y - 1)! := Nat.dvd_factorial hx (by omega)
    have h2 : x * y ∣ y ! := by
      rw [← Nat.mul_factorial_pred (by omega : y ≠ 0), mul_comm x]
      exact mul_dvd_mul_left y h1
    exact h2.trans (Nat.factorial_dvd_factorial (by omega))
  have sq : ∀ n a : ℕ, 4 < n → n = a ^ 2 → 2 < a ∧ 2 * a < n ∧ a ≠ 2 * a ∧ a * (2 * a) = 2 * n ∧
      2 * n ∣ (n - 1)! ∧ n ∣ (n - 1)! := by
    intro n a hn h
    have ha : 2 < a := by
      by_contra hc
      have : a ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h2 : 2 * a < n := by rw [h, pow_two]; exact Nat.mul_lt_mul_of_pos_right ha (by omega)
    have e : a * (2 * a) = 2 * n := by rw [h]; ring
    have d : 2 * n ∣ (n - 1)! := e ▸ two n a (2 * a) (by omega) (by omega) h2
    exact ⟨ha, h2, by omega, e, d, (dvd_mul_left n 2).trans d⟩
  have comp : ∀ n : ℕ, 4 < n → ¬ n.Prime → n ∣ (n - 1)! := by
    intro n hn hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    obtain ⟨b, hb⟩ := Nat.minFac_dvd n
    have h1 := hm.two_le
    have hle : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
    generalize n.minFac = a at *
    have hab : a ≤ b := by
      rw [pow_two, hb] at hle
      exact Nat.le_of_mul_le_mul_left hle (by omega)
    rcases lt_or_eq_of_le hab with h | h
    · have hbn : b < n := by
        rw [hb]
        calc b = 1 * b := (one_mul _).symm
          _ < a * b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have := two n a b (by omega) h hbn
      rwa [← hb] at this
    · exact (sq n a hn (by rw [pow_two, hb, h])).2.2.2.2.2
  have zero : ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → n ≠ 4 → ((n - 1)! : ZMod n) = 0 := by
    intro n hn hp h4
    have : n ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
    have : n ≠ 3 := fun h => hp (h ▸ Nat.prime_three)
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (comp n (by omega) hp)
  have wil : ∀ n : ℕ, n.Prime → ((n - 1)! : ZMod n) = -1 := by
    intro n hp
    haveI := Fact.mk hp
    exact ZMod.wilsons_lemma n
  refine ⟨sq, comp, by decide, fun n hn => ⟨wil n, ?_, zero n hn, ?_, wil n⟩⟩
  · rintro rfl; decide
  · intro h
    by_contra hp
    by_cases h4 : n = 4
    · subst h4; revert h; decide
    · rw [zero n hn hp h4] at h
      haveI : Fact (1 < n) := ⟨by omega⟩
      exact one_ne_zero (neg_eq_zero.mp h.symm)

/-- x.grp.foundations.mixed-sheet.19.solution -/
theorem mixed19 (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ((p - 1)! : ZMod p) = (-1) ^ ((p - 1) / 2) * ((((p - 1) / 2)! : ℕ) : ZMod p) ^ 2 ∧
    ((((p - 1) / 2)! : ℕ) : ZMod p) ^ 2 = (-1) ^ ((p - 1) / 2 + 1) ∧
    (p % 4 = 1 → IsSquare (-1 : ZMod p) ∧ ((((p - 1) / 2)! : ℕ) : ZMod p) ^ 2 = -1) ∧
    (p % 4 = 3 → ((((p - 1) / 2)! : ℕ) : ZMod p) = 1 ∨ ((((p - 1) / 2)! : ℕ) : ZMod p) = -1) ∧
    (p % 4 = 3 → ¬ IsSquare (-1 : ZMod p)) ∧
    (((2 ! : ℕ) : ZMod 5) = 2 ∧ (2 : ZMod 5) ^ 2 = -1 ∧ ((3 ! : ℕ) : ZMod 7) = -1 ∧
      ((5 ! : ℕ) : ZMod 11) = -1 ∧ ((6 ! : ℕ) : ZMod 13) = 5 ∧ (5 : ZMod 13) ^ 2 = -1) := by
  haveI := Fact.mk hp
  have h2 := hp.two_le
  set h := (p - 1) / 2 with hh
  have hph : p - 1 = h + h := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have split : ((p - 1)! : ZMod p) = (-1) ^ h * ((h ! : ℕ) : ZMod p) ^ 2 := by
    have e := Nat.factorial_mul_descFactorial (show h ≤ p - 1 by omega)
    rw [show p - 1 - h = h by omega] at e
    rw [← e, Nat.cast_mul, ZMod.cast_descFactorial (by omega : h ≤ p)]
    ring
  have sq : ((h ! : ℕ) : ZMod p) ^ 2 = (-1) ^ (h + 1) := by
    have w : ((p - 1)! : ZMod p) = -1 := ZMod.wilsons_lemma p
    rw [split] at w
    have m : ((-1 : ZMod p) ^ h) * (-1) ^ h = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc ((h ! : ℕ) : ZMod p) ^ 2 = (-1) ^ h * ((-1) ^ h * ((h ! : ℕ) : ZMod p) ^ 2) := by
          rw [← mul_assoc, m, one_mul]
      _ = (-1) ^ (h + 1) := by rw [w, pow_succ]
  have one : p % 4 = 1 → ((h ! : ℕ) : ZMod p) ^ 2 = -1 := by
    intro h4
    have : Even h := ⟨p / 4, by omega⟩
    rw [sq, pow_succ, this.neg_one_pow, one_mul]
  refine ⟨split, sq, fun h4 => ⟨⟨((h ! : ℕ) : ZMod p), by rw [← pow_two, one h4]⟩, one h4⟩,
    ?_, ?_, by decide⟩
  · intro h4
    have : Odd h := ⟨p / 4, by omega⟩
    have e : ((h ! : ℕ) : ZMod p) ^ 2 = 1 := by
      rw [sq, this.add_one.neg_one_pow]
    exact sq_eq_one_iff.mp e
  · intro h4 hs
    exact ZMod.exists_sq_eq_neg_one_iff.mp hs h4

/-! ### order of element 03 -/

/-- x.grp.foundations.order-of-element.03.solution -/
theorem order03 :
    (Finset.univ.image (fun u : (ZMod 16)ˣ => (u : ZMod 16)) = {1, 3, 5, 7, 9, 11, 13, 15} ∧
      (∀ u : (ZMod 16)ˣ, ((u : ZMod 16) = 1 → orderOf u = 1) ∧
        ((u : ZMod 16) ∈ ({7, 9, 15} : Finset (ZMod 16)) → orderOf u = 2) ∧
        ((u : ZMod 16) ∈ ({3, 5, 11, 13} : Finset (ZMod 16)) → orderOf u = 4))) ∧
    (Finset.univ.image (fun u : (ZMod 20)ˣ => (u : ZMod 20)) = {1, 3, 7, 9, 11, 13, 17, 19} ∧
      (∀ u : (ZMod 20)ˣ, ((u : ZMod 20) = 1 → orderOf u = 1) ∧
        ((u : ZMod 20) ∈ ({9, 11, 19} : Finset (ZMod 20)) → orderOf u = 2) ∧
        ((u : ZMod 20) ∈ ({3, 7, 13, 17} : Finset (ZMod 20)) → orderOf u = 4))) ∧
    ((¬ ∃ g : (ZMod 16)ˣ, ∀ x, x ∈ Subgroup.zpowers g) ∧ ¬ IsCyclic (ZMod 16)ˣ ∧
      (¬ ∃ g : (ZMod 20)ˣ, ∀ x, x ∈ Subgroup.zpowers g) ∧ ¬ IsCyclic (ZMod 20)ˣ) ∧
    (Nat.card {u : (ZMod 15)ˣ // orderOf u = 1} = 1 ∧
      Nat.card {u : (ZMod 15)ˣ // orderOf u = 2} = 3 ∧
      Nat.card {u : (ZMod 15)ˣ // orderOf u = 4} = 4 ∧
      Nat.card {u : (ZMod 16)ˣ // orderOf u = 1} = 1 ∧
      Nat.card {u : (ZMod 16)ˣ // orderOf u = 2} = 3 ∧
      Nat.card {u : (ZMod 16)ˣ // orderOf u = 4} = 4 ∧
      Nat.card {u : (ZMod 20)ˣ // orderOf u = 1} = 1 ∧
      Nat.card {u : (ZMod 20)ˣ // orderOf u = 2} = 3 ∧
      Nat.card {u : (ZMod 20)ˣ // orderOf u = 4} = 4) ∧
    (∀ (n : ℕ) (x : ZMod n), (-x) ^ 2 = x ^ 2) := by
  have nc : ∀ (n : ℕ) [NeZero n], Fintype.card (ZMod n)ˣ = 8 → (∀ u : (ZMod n)ˣ, u ^ 4 = 1) →
      (¬ ∃ g : (ZMod n)ˣ, ∀ x, x ∈ Subgroup.zpowers g) ∧ ¬ IsCyclic (ZMod n)ˣ := by
    intro n _ h8 h4
    have : ¬ ∃ g : (ZMod n)ˣ, ∀ x, x ∈ Subgroup.zpowers g := by
      rintro ⟨g, hg⟩
      have h1 : orderOf g = 8 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, h8]
      have := orderOf_le_of_pow_eq_one (by omega : 0 < 4) (h4 g)
      omega
    exact ⟨this, fun h => this h.exists_generator⟩
  have o1 : ∀ (n : ℕ) (u : (ZMod n)ˣ), orderOf u = 1 ↔ u = 1 := fun n u => orderOf_eq_one_iff
  have o2 : ∀ (n : ℕ) (u : (ZMod n)ˣ), orderOf u = 2 ↔ u ^ 2 = 1 ∧ u ≠ 1 := fun n u => ordP 2 u
  have o4 : ∀ (n : ℕ) (u : (ZMod n)ˣ), orderOf u = 4 ↔ u ^ 4 = 1 ∧ u ^ 2 ≠ 1 := fun n u => ord4 u
  have cnt : ∀ (n d m : ℕ) [NeZero n] (P : (ZMod n)ˣ → Prop) [DecidablePred P],
      (∀ u, orderOf u = d ↔ P u) → Fintype.card {u // P u} = m →
      Nat.card {u : (ZMod n)ˣ // orderOf u = d} = m := fun n d m _ P _ h hm => cardOrder d m P h hm
  refine ⟨⟨by decide, fun u => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩,
    ⟨by decide, fun u => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩, ?_, ?_, fun n x => neg_sq x⟩
  · rw [o1]; exact Units.ext h
  · rw [o2]; revert h; revert u; decide
  · rw [o4]; revert h; revert u; decide
  · rw [o1]; exact Units.ext h
  · rw [o2]; revert h; revert u; decide
  · rw [o4]; revert h; revert u; decide
  · have a := nc 16 (by decide) (by decide)
    have b := nc 20 (by decide) (by decide)
    exact ⟨a.1, a.2, b.1, b.2⟩
  · exact ⟨cnt 15 1 1 _ (o1 15) (by decide), cnt 15 2 3 _ (o2 15) (by decide),
      cnt 15 4 4 _ (o4 15) (by decide), cnt 16 1 1 _ (o1 16) (by decide),
      cnt 16 2 3 _ (o2 16) (by decide), cnt 16 4 4 _ (o4 16) (by decide),
      cnt 20 1 1 _ (o1 20) (by decide), cnt 20 2 3 _ (o2 20) (by decide),
      cnt 20 4 4 _ (o4 20) (by decide)⟩

end Arche.Lessons.Sol.L1.B49
