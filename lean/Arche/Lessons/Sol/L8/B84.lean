import Mathlib

/-!
Certificates for the solutions of `x.tech.use-the-smallest-prime-divisor.11`-`16` and for the witnesses
`ana.ends.false-always.witness` and `ana.ends.false-formal.witness`.
-/

namespace Arche.Lessons.Sol.L8.B84

open Subgroup

/-! ### Helpers -/

lemma le_of_coprime_index {G : Type*} [Group G] {H N : Subgroup G} [N.Normal]
    (h : Nat.Coprime (Nat.card H) N.index) : H ≤ N := by
  intro x hx
  have h1 : orderOf (QuotientGroup.mk' N x) ∣ Nat.card H :=
    (orderOf_map_dvd _ x).trans (by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : H)
      rwa [Subgroup.orderOf_mk] at this)
  have h2 : orderOf (QuotientGroup.mk' N x) ∣ N.index := orderOf_dvd_natCard _
  have h3 := Nat.eq_one_of_dvd_coprimes h h1 h2
  rw [orderOf_eq_one_iff] at h3
  exact (QuotientGroup.eq_one_iff x).1 h3

lemma normal_of_unique_card {G : Type*} [Group G] {H : Subgroup G} {n : ℕ} (hH : Nat.card H = n)
    (h : ∀ H' : Subgroup G, Nat.card H' = n → H' = H) : H.Normal := by
  constructor
  intro x hx g
  have hm := h (H.map (MulAut.conj g).toMonoidHom)
    (by rw [card_map_of_injective (MulAut.conj g).injective, hH])
  rw [← hm]
  exact ⟨x, hx, rfl⟩

lemma card_sylow_eq {G : Type*} [Group G] [Finite G] {p k m : ℕ} [Fact p.Prime]
    (P : Sylow p G) (h : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) : Nat.card P = p ^ k := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [P.card_eq_multiplicity, h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0,
    add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

/-! ### Exercise 11 -/

lemma normal_pgroup_le {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G)
    [N.Normal] (hN : IsPGroup p N) (P : Sylow p G) : N ≤ P := by
  have h : IsPGroup p (N ⊔ P.toSubgroup : Subgroup G) :=
    IsPGroup.to_sup_of_normal_left hN P.isPGroup
  exact le_sup_left.trans (P.maximal_isPGroup.le_of_ge h le_sup_right)

/-- `x.tech.use-the-smallest-prime-divisor.11.solution` -/
theorem sol11 :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal],
      IsPGroup p N → ∀ P : Sylow p G, N ≤ P) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], p = (Nat.card G).minFac →
      ∀ (N : Subgroup G) [N.Normal], Nat.card N = p → ∀ P : Sylow p G, N ≤ P) ∧
    ((alternatingGroup (Fin 3)).Normal ∧ Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      Nat.card (Sylow 3 (Equiv.Perm (Fin 3))) = 1 ∧
      (∀ P : Sylow 3 (Equiv.Perm (Fin 3)), alternatingGroup (Fin 3) ≤ P) ∧
      Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ (Nat.card (Equiv.Perm (Fin 3))).minFac ≠ 3) := by
  refine ⟨fun G _ _ p _ N _ => normal_pgroup_le p N, ?_, ?_⟩
  · intro G _ _ p _ _ N _ hN P
    exact normal_pgroup_le p N (IsPGroup.of_card (n := 1) (by rw [hN, pow_one])) P
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hn : (alternatingGroup (Fin 3)).Normal := inferInstance
  have hle : ∀ P : Sylow 3 (Equiv.Perm (Fin 3)), alternatingGroup (Fin 3) ≤ P := fun P =>
    normal_pgroup_le 3 _ (IsPGroup.of_card (n := 1) (by rw [h3, pow_one])) P
  refine ⟨hn, h3, ?_, hle, h6, by rw [h6]; norm_num⟩
  have heq : ∀ P : Sylow 3 (Equiv.Perm (Fin 3)), (P : Subgroup _) = alternatingGroup (Fin 3) := by
    intro P
    have hc : Nat.card P = 3 := by
      have := card_sylow_eq (k := 1) (m := 2) P (by rw [h6]; rfl) (by decide)
      simpa using this
    exact (Subgroup.eq_of_le_of_card_ge (hle P) (by rw [h3]; exact hc.le)).symm
  have : Subsingleton (Sylow 3 (Equiv.Perm (Fin 3))) :=
    ⟨fun P Q => Sylow.ext ((heq P).trans (heq Q).symm)⟩
  exact Nat.card_of_subsingleton default

/-! ### Exercise 12 -/

/-- A finite group whose smallest prime divisor `p` has cyclic Sylow subgroups of order `p`
has a normal subgroup of index `p`. -/
lemma complement_of_order {G : Type*} [Group G] [Finite G] {p m : ℕ} [Fact p.Prime]
    (hmin : (Nat.card G).minFac = p) (h : Nat.card G = p ^ 1 * m) (hm : ¬ p ∣ m) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = m := by
  have hp : p.Prime := Fact.out
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP : Nat.card P = p := by simpa using card_sylow_eq P h hm
  have hc : IsCyclic P := isCyclic_of_prime_card hP
  obtain ⟨K, hKn, key⟩ : ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' (P : Subgroup G) := by
    let _ := IsCyclic.commGroup (α := P)
    exact ⟨_, MonoidHom.normal_ker _, IsCyclic.isComplement' hmin hc⟩
  refine ⟨K, hKn, ?_⟩
  have := key.card_mul_card
  rw [hP, h, pow_one, mul_comm p m] at this
  exact Nat.eq_of_mul_eq_mul_right hp.pos this

/-- `x.tech.use-the-smallest-prime-divisor.12.solution` -/
theorem sol12 (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 210) :
    ∃ K L : Subgroup G, K.Normal ∧ Nat.card K = 105 ∧ L.Normal ∧ Nat.card L = 35 ∧ L ≤ K ∧
      (∀ L' : Subgroup G, L' ≤ K → Nat.card L' = 35 → L' = L) ∧
      (∃ A : Subgroup G, Nat.card A = 5 ∧ A.Normal ∧ A ≤ L ∧
        ∀ A' : Subgroup G, Nat.card A' = 5 → A' = A) ∧
      (∃ B : Subgroup G, Nat.card B = 7 ∧ B.Normal ∧ B ≤ L ∧
        ∀ B' : Subgroup G, Nat.card B' = 7 → B' = B) ∧
      Nat.card (Sylow 5 G) = 1 ∧ Nat.card (Sylow 7 G) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨K, hKn, hK⟩ := complement_of_order (G := G) (p := 2) (m := 105)
    (by rw [hG]; norm_num) (by rw [hG]; rfl) (by decide)
  obtain ⟨L0, hL0n, hL0⟩ := complement_of_order (G := K) (p := 3) (m := 35)
    (by rw [hK]; norm_num) (by rw [hK]; rfl) (by decide)
  set L := L0.map K.subtype with hLdef
  have hLc : Nat.card L = 35 := by
    rw [hLdef, card_map_of_injective K.subtype_injective, hL0]
  have hLK : L ≤ K := map_subtype_le _
  have hL0i : L0.index = 3 := by
    have := L0.card_mul_index
    rw [hL0, hK] at this
    omega
  have huniq : ∀ L' : Subgroup G, L' ≤ K → Nat.card L' = 35 → L' = L := by
    intro L' hle hc
    have hc' : Nat.card (L'.subgroupOf K) = 35 := by
      rw [Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv, hc]
    have h1 : L'.subgroupOf K ≤ L0 := le_of_coprime_index (by rw [hc', hL0i]; decide)
    have h2 : L' ≤ L := by
      intro x hx
      exact ⟨⟨x, hle hx⟩, h1 (by simpa [mem_subgroupOf] using hx), rfl⟩
    exact eq_of_le_of_card_ge h2 (by rw [hLc, hc])
  have hLn : L.Normal := by
    constructor
    intro x hx g
    have hm := huniq (L.map (MulAut.conj g).toMonoidHom)
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact hKn.conj_mem y (hLK hy) g)
      (by rw [card_map_of_injective (MulAut.conj g).injective, hLc])
    rw [← hm]
    exact ⟨x, hx, rfl⟩
  have hLi : L.index = 6 := by
    have := L.card_mul_index
    rw [hLc, hG] at this
    omega
  have main : ∀ (r s : ℕ) [Fact r.Prime], r * s = 35 → ¬ r ∣ s → (∀ d, d ∣ s → d % r = 1 % r → d = 1) →
      Nat.Coprime r 6 →
      ∃ A : Subgroup G, Nat.card A = r ∧ A.Normal ∧ A ≤ L ∧
        (∀ A' : Subgroup G, Nat.card A' = r → A' = A) ∧ Nat.card (Sylow r G) = 1 := by
    intro r s _ hrs hrns hd hco
    have hr : r.Prime := Fact.out
    have hin : ∀ A : Subgroup G, Nat.card A = r → A ≤ L := fun A hA =>
      le_of_coprime_index (by rw [hA, hLi]; exact hco)
    have hsyl : ∀ Q : Sylow r L, Nat.card Q = r := by
      intro Q
      simpa using card_sylow_eq (k := 1) (m := s) Q (by rw [hLc, pow_one, hrs]) hrns
    have h1 : Nat.card (Sylow r L) = 1 := by
      obtain ⟨Q⟩ : Nonempty (Sylow r L) := inferInstance
      have hi : (Q : Subgroup L).index = s := by
        have := (Q : Subgroup L).card_mul_index
        rw [hsyl Q, hLc, ← hrs] at this
        exact Nat.eq_of_mul_eq_mul_left hr.pos this
      refine hd _ (hi ▸ Q.card_dvd_index) ?_
      exact card_sylow_modEq_one r L
    have hsub : Subsingleton (Sylow r L) := (Nat.card_eq_one_iff_unique.1 h1).1
    have huA : ∀ A A' : Subgroup G, Nat.card A = r → Nat.card A' = r → A' = A := by
      intro A A' hA hA'
      have e : ∀ B : Subgroup G, Nat.card B = r → ∃ Q : Sylow r L, (Q : Subgroup L) = B.subgroupOf L := by
        intro B hB
        have hB' : Nat.card (B.subgroupOf L) = r := by
          rw [Nat.card_congr (subgroupOfEquivOfLe (hin B hB)).toEquiv, hB]
        obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (p := r) (n := 1) (by rw [hB', pow_one])).exists_le_sylow
        exact ⟨Q, (eq_of_le_of_card_ge hQ (by rw [hsyl Q, hB'])).symm⟩
      obtain ⟨Q, hQ⟩ := e A hA
      obtain ⟨Q', hQ'⟩ := e A' hA'
      have : A'.subgroupOf L = A.subgroupOf L := by
        rw [← hQ, ← hQ', Subsingleton.elim Q Q']
      rw [subgroupOf_inj, inf_of_le_left (hin A' hA'), inf_of_le_left (hin A hA)] at this
      exact this
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) r
      (by rw [hG]; exact (Dvd.intro s hrs).trans (by norm_num))
    have hA : Nat.card (zpowers x) = r := by rw [Nat.card_zpowers, hx]
    refine ⟨zpowers x, hA, normal_of_unique_card hA (fun A' hA' => huA _ _ hA hA'),
      hin _ hA, fun A' hA' => huA _ _ hA hA', ?_⟩
    have hsylG : ∀ Q : Sylow r G, Nat.card Q = r := by
      intro Q
      have h210 : r ∣ 210 := (Dvd.intro s hrs).trans (by norm_num)
      have hns : ¬ r ∣ 6 * s := by
        intro h
        rcases (Nat.Prime.dvd_mul hr).1 h with h | h
        · exact hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hco dvd_rfl h)
        · exact hrns h
      simpa using card_sylow_eq (k := 1) (m := 6 * s) Q
        (by rw [hG, pow_one, mul_left_comm, hrs]; norm_num) hns
    have : Subsingleton (Sylow r G) := ⟨fun Q Q' => Sylow.ext
      (huA _ _ (hsylG Q') (hsylG Q))⟩
    exact Nat.card_of_subsingleton default
  obtain ⟨A, hA, hAn, hAL, hAu, h5⟩ := main 5 7 rfl (by decide)
    (fun d hd hm => by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 hd with rfl | rfl
      · rfl
      · simp at hm) (by decide)
  obtain ⟨B, hB, hBn, hBL, hBu, h7⟩ := main 7 5 rfl (by decide)
    (fun d hd hm => by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 hd with rfl | rfl
      · rfl
      · simp at hm) (by decide)
  exact ⟨K, L, hKn, hK, hLn, hLc, hLK, huniq, ⟨A, hA, hAn, hAL, hAu⟩, ⟨B, hB, hBn, hBL, hBu⟩,
    h5, h7⟩

/-! ### Exercise 13 -/

section PQ

variable {G : Type*} [Group G] {p q : ℕ}

lemma minFac_pq (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : (p * q).minFac = p := by
  have h1 : p * q ≠ 1 := fun h => hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h)
  have hm := Nat.minFac_prime h1
  have hle : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)
  rcases (Nat.Prime.dvd_mul hm).1 (Nat.minFac_dvd (p * q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hm hp).1 h
  · have := (Nat.prime_dvd_prime_iff_eq hm hq).1 h
    omega

lemma pq_structure [Finite G] (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hG : Nat.card G = p * q) :
    (∃ P : Subgroup G, Nat.card P = p) ∧ (∃ Q : Subgroup G, Nat.card Q = q) ∧
    (∀ Q : Subgroup G, Nat.card Q = q → Q.Normal ∧ ∀ Q' : Subgroup G, Nat.card Q' = q → Q' = Q) ∧
    (∀ P Q : Subgroup G, Nat.card P = p → Nat.card Q = q →
      IsComplement' Q P ∧ Q ⊓ P = ⊥ ∧
      ((∀ a b : G, a * b = b * a) ↔ ∀ x ∈ P, ∀ y ∈ Q, x * y * x⁻¹ = y)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have cauchy : ∀ r : ℕ, [Fact r.Prime] → r ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = r := by
    intro r _ hr
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) r hr
    exact ⟨zpowers x, by rw [Nat.card_zpowers, hx]⟩
  have hco : Nat.Coprime q p := (Nat.coprime_primes hq hp).2 (by omega)
  have hQ : ∀ Q : Subgroup G, Nat.card Q = q →
      Q.Normal ∧ ∀ Q' : Subgroup G, Nat.card Q' = q → Q' = Q := by
    intro Q hQ
    have hi : Q.index = p := by
      have := Q.card_mul_index
      rw [hQ, hG, mul_comm p q] at this
      exact Nat.eq_of_mul_eq_mul_left hq.pos this
    have hn : Q.Normal := normal_of_index_eq_minFac_card (by rw [hi, hG, minFac_pq hp hq hpq])
    refine ⟨hn, fun Q' hQ' => ?_⟩
    exact eq_of_le_of_card_ge (le_of_coprime_index (by rw [hQ', hi]; exact hco)) (by rw [hQ, hQ'])
  refine ⟨cauchy p (hG ▸ dvd_mul_right _ _), cauchy q (hG ▸ dvd_mul_left _ _), hQ, ?_⟩
  intro P Q hP hQc
  have hc : IsComplement' Q P :=
    isComplement'_of_coprime (by rw [hQc, hP, hG, mul_comm]) (by rw [hQc, hP]; exact hco)
  refine ⟨hc, hc.disjoint.eq_bot, fun h x _ y _ => by rw [h x y, mul_inv_cancel_right], fun h => ?_⟩
  have hPc : IsCyclic P := isCyclic_of_prime_card hP
  have hQcy : IsCyclic Q := isCyclic_of_prime_card hQc
  have cP : ∀ x ∈ P, ∀ x' ∈ P, x * x' = x' * x := fun x hx x' hx' => by
    let _ := IsCyclic.commGroup (α := P)
    exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : P) ⟨x', hx'⟩)
  have cQ : ∀ y ∈ Q, ∀ y' ∈ Q, y * y' = y' * y := fun y hy y' hy' => by
    let _ := IsCyclic.commGroup (α := Q)
    exact congrArg Subtype.val (mul_comm (⟨y, hy⟩ : Q) ⟨y', hy'⟩)
  have cPQ : ∀ x ∈ P, ∀ y ∈ Q, Commute x y := fun x hx y hy =>
    mul_inv_eq_iff_eq_mul.1 (h x hx y hy)
  intro a b
  obtain ⟨⟨⟨y, hy⟩, ⟨x, hx⟩⟩, ha⟩ := hc.2 a
  obtain ⟨⟨⟨y', hy'⟩, ⟨x', hx'⟩⟩, hb⟩ := hc.2 b
  simp only at ha hb
  have h1 : Commute y (y' * x') := Commute.mul_right (cQ y hy y' hy') (cPQ x' hx' y hy).symm
  have h2 : Commute x (y' * x') := Commute.mul_right (cPQ x hx y' hy') (cP x hx x' hx')
  rw [← ha, ← hb]
  exact (Commute.mul_left h1 h2).eq

lemma pq_comm [Finite G] (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hG : Nat.card G = p * q) (hdvd : ¬ p ∣ q - 1) : ∀ a b : G, a * b = b * a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, ⟨Q, hQ⟩, hQn, hcomp⟩ := pq_structure hp hq hpq hG
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP : Nat.card P = p := by
    have := card_sylow_eq (k := 1) (m := q) P (by rw [hG, pow_one])
      (fun h => by have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h; omega)
    simpa using this
  have hPi : (P : Subgroup G).index = q := by
    have := (P : Subgroup G).card_mul_index
    rw [hP, hG] at this
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have h1 : Nat.card (Sylow p G) = 1 := by
    have hd := P.card_dvd_index
    rw [hPi] at hd
    rcases (Nat.dvd_prime hq).1 hd with h | h
    · exact h
    · have hm := card_sylow_modEq_one p G
      rw [h] at hm
      exact absurd ((Nat.modEq_iff_dvd' hq.one_le).1 hm.symm) hdvd
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h1).1
  have hPn : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  have hQn' := (hQn Q hQ).1
  obtain ⟨_, hbot, hiff⟩ := hcomp P Q hP hQ
  refine hiff.2 (fun x hx y hy => ?_)
  have := Subgroup.commute_of_normal_of_disjoint (P : Subgroup G) Q hPn hQn'
    (disjoint_iff.2 (by rw [inf_comm]; exact hbot)) x y hx hy
  rw [this.eq, mul_inv_cancel_right]

end PQ

/-- The semidirect product `ℤ/q ⋊_t ℤ/p`, for `t` of order `p` modulo `q`, is non-abelian
of order `p q`. -/
lemma semidirect_witness (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (t : ZMod q)
    (ht : orderOf t = p) :
    ∃ φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)),
      (∀ y : ZMod q, φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd y)
        = Multiplicative.ofAdd (t * y)) ∧
      Nat.card (Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p)) = p * q ∧
      ¬ ∀ a b : Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p), a * b = b * a := by
  have hp : p.Prime := Fact.out
  have htp : t ^ p = 1 := ht ▸ pow_orderOf_eq_one t
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one htp hp.ne_zero
  have hup : u ^ p = 1 := Units.ext (by simp [hu, htp])
  let act : (ZMod q)ˣ →* MulAut (Multiplicative (ZMod q)) :=
    { toFun := fun v => AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod q) v)
      map_one' := by
        ext y
        change Multiplicative.ofAdd ((1 : (ZMod q)ˣ) • y.toAdd) = y
        simp
      map_mul' := fun v w => by
        ext y
        change Multiplicative.ofAdd ((v * w) • y.toAdd) = Multiplicative.ofAdd (v • w • y.toAdd)
        rw [mul_smul] }
  have hg : orderOf (act u) ∣ p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, hup, map_one]
  let f : ZMod p →+ Additive (MulAut (Multiplicative (ZMod q))) :=
    ZMod.lift p ⟨(zmultiplesHom _) (Additive.ofMul (act u)), by
      change (p : ℤ) • Additive.ofMul (act u) = 0
      rw [natCast_zsmul, ← ofMul_pow, ← map_pow, hup, map_one, ofMul_one]⟩
  let φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)) := f.toMultiplicativeLeft
  have hφ1 : φ (Multiplicative.ofAdd 1) = act u := by
    change Additive.toMul (f 1) = act u
    have : f ((1 : ℤ) : ZMod p) = Additive.ofMul (act u) := by
      rw [ZMod.lift_coe]; simp
    rw [Int.cast_one] at this
    rw [this]; rfl
  have hφ : ∀ y : ZMod q, φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd y)
      = Multiplicative.ofAdd (t * y) := by
    intro y
    rw [hφ1, ← hu]
    rfl
  have hcard : Nat.card (Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p)) = p * q := by
    rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr (Multiplicative.toAdd (α := ZMod p)), Nat.card_zmod, Nat.card_zmod, mul_comm]
  refine ⟨φ, hφ, hcard, fun h => ?_⟩
  have h1 := congrArg SemidirectProduct.left (h (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, one_mul, map_one, mul_one,
    hφ] at h1
  have : t = 1 := Multiplicative.ofAdd.injective h1
  rw [this, orderOf_one] at ht
  exact hp.one_lt.ne ht

lemma comm_of_listed (n : ℕ) (hn : n ∈ ({15, 33, 35, 51} : Finset ℕ)) (G : Type*) [Group G]
    (hG : Nat.card G = n) : ∀ a b : G, a * b = b * a := by
    have key : ∀ p q : ℕ, p.Prime → q.Prime → p < q → ¬ p ∣ q - 1 → n = p * q →
        ∀ a b : G, a * b = b * a := by
      intro p q hp hq hpq hd e
      have : Finite G := Nat.finite_of_card_ne_zero (by
        rw [hG, e]; exact Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
      exact pq_comm hp hq hpq (hG.trans e) hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact key 3 5 (by norm_num) (by norm_num) (by norm_num) (by decide) rfl
    · exact key 3 11 (by norm_num) (by norm_num) (by norm_num) (by decide) rfl
    · exact key 5 7 (by norm_num) (by norm_num) (by norm_num) (by decide) rfl
    · exact key 3 17 (by norm_num) (by norm_num) (by norm_num) (by decide) rfl

/-- `x.tech.use-the-smallest-prime-divisor.13.solution` -/
theorem sol13 :
    (∀ n ∈ ({15, 21, 33, 35, 39, 51, 55, 57} : Finset ℕ),
      (∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ¬ ∀ a b : G, a * b = b * a) ↔
        n ∈ ({21, 39, 55, 57} : Finset ℕ)) ∧
    (∀ n ∈ ({15, 33, 35, 51} : Finset ℕ), ∀ (G : Type*) [Group G], Nat.card G = n →
      ∀ a b : G, a * b = b * a) ∧
    (∀ (p q : ℕ), p.Prime → q.Prime → p < q → ∀ (G : Type*) [Group G], Nat.card G = p * q →
      (∃ P : Subgroup G, Nat.card P = p) ∧ (∃ Q : Subgroup G, Nat.card Q = q) ∧
      (∀ Q : Subgroup G, Nat.card Q = q → Q.Normal ∧ ∀ Q' : Subgroup G, Nat.card Q' = q → Q' = Q) ∧
      (∀ P Q : Subgroup G, Nat.card P = p → Nat.card Q = q →
        IsComplement' Q P ∧ Q ⊓ P = ⊥ ∧
        ((∀ a b : G, a * b = b * a) ↔ ∀ x ∈ P, ∀ y ∈ Q, x * y * x⁻¹ = y)) ∧
      (∀ P Q : Subgroup G, Nat.card P = p → Nat.card Q = q →
        IsCyclic (MulAut Q) ∧ Nat.card (MulAut Q) = q - 1 ∧
        ((∃ f : P →* MulAut Q, f ≠ 1) ↔ p ∣ q - 1))) ∧
    (orderOf (2 : ZMod 7) = 3 ∧ orderOf (3 : ZMod 13) = 3 ∧ orderOf (3 : ZMod 11) = 5 ∧
      orderOf (7 : ZMod 19) = 3) ∧
    (¬ 3 ∣ 5 - 1 ∧ 3 ∣ 7 - 1 ∧ ¬ 3 ∣ 11 - 1 ∧ ¬ 5 ∣ 7 - 1 ∧ 3 ∣ 13 - 1 ∧ ¬ 3 ∣ 17 - 1 ∧
      5 ∣ 11 - 1 ∧ 3 ∣ 19 - 1) ∧
    (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (t : ZMod q), orderOf t = p →
      ∃ φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)),
        (∀ y : ZMod q, φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd y)
          = Multiplicative.ofAdd (t * y)) ∧
        Nat.card (Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p)) = p * q ∧
        ¬ ∀ a b : Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p), a * b = b * a) := by
  have ord : orderOf (2 : ZMod 7) = 3 ∧ orderOf (3 : ZMod 13) = 3 ∧ orderOf (3 : ZMod 11) = 5 ∧
      orderOf (7 : ZMod 19) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
      orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide)⟩
  refine ⟨?_, comm_of_listed, ?_, ord, by decide, fun p q _ _ t ht => semidirect_witness p q t ht⟩
  · have ex : ∀ (n p q : ℕ) [Fact p.Prime] [Fact q.Prime] (t : ZMod q), orderOf t = p → p * q = n →
        ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ¬ ∀ a b : G, a * b = b * a := by
      intro n p q _ _ t ht e
      obtain ⟨φ, _, hc, hn⟩ := semidirect_witness p q t ht
      exact ⟨_, inferInstance, hc.trans e, hn⟩
    have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have f5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have f7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have f11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    have f13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have f19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    intro n hn
    constructor
    · rintro ⟨G, _, hG, hna⟩
      by_contra h
      apply hna
      refine comm_of_listed n ?_ G hG
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn h ⊢
      omega
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ex 21 3 7 _ ord.1 rfl
      · exact ex 39 3 13 _ ord.2.1 rfl
      · exact ex 55 5 11 _ ord.2.2.1 rfl
      · exact ex 57 3 19 _ ord.2.2.2 rfl
  · intro p q hp hq hpq G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by
      rw [hG]; exact Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
    obtain ⟨a, b, c, d⟩ := pq_structure hp hq hpq hG
    refine ⟨a, b, c, d, fun P Q hP hQ => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    have : IsCyclic Q := isCyclic_of_prime_card hQ
    have : IsCyclic P := isCyclic_of_prime_card hP
    have e := IsCyclic.mulAutMulEquiv Q
    have hcard : Nat.card (MulAut Q) = q - 1 := by
      rw [Nat.card_congr e.toEquiv, hQ, Nat.card_eq_fintype_card, ZMod.card_units]
    have hcyc : IsCyclic (MulAut Q) := by
      have : IsCyclic (ZMod (Nat.card Q))ˣ := by
        rw [hQ]; infer_instance
      exact isCyclic_of_surjective e.symm e.symm.surjective
    refine ⟨hcyc, hcard, ?_, fun h => ?_⟩
    · rintro ⟨f, hf⟩
      have h1 : Nat.card f.range ∣ p := hP ▸ card_range_dvd f
      have h2 : Nat.card f.range ∣ q - 1 := hcard ▸ card_subgroup_dvd_card f.range
      rcases (Nat.dvd_prime hp).1 h1 with h | h
      · exact absurd (MonoidHom.range_eq_bot_iff.1 (eq_bot_of_card_eq _ h)) hf
      · exact h ▸ h2
    · have : Finite (MulAut Q) := Nat.finite_of_card_ne_zero (by
        rw [hcard]; have := hq.two_le; omega)
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := MulAut Q) p (hcard ▸ h)
      obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := P)
      have hxo : orderOf x = p := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hx, hP]
      let f := monoidHomOfForallMemZpowers hx (g' := g) (by rw [hxo, hg])
      refine ⟨f, fun h1 => ?_⟩
      have : f x = g := monoidHomOfForallMemZpowers_apply_gen hx _
      rw [h1, MonoidHom.one_apply] at this
      rw [← this, orderOf_one] at hg
      exact hp.one_lt.ne hg

/-! ### Exercise 14 -/

lemma card_range_of_index_prime {G : Type*} [Group G] (p : ℕ) (hp : p.Prime)
    (_hfin : ∀ g : G, IsOfFinOrder g) (hsmall : ∀ g : G, ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ orderOf g)
    (H : Subgroup G) (hH : H.index = p) :
    H.normalCore ≤ H ∧ Finite (MulAction.toPermHom G (G ⧸ H)).range ∧
      Nat.card (MulAction.toPermHom G (G ⧸ H)).range ∣ p.factorial ∧
      p ∣ Nat.card (MulAction.toPermHom G (G ⧸ H)).range ∧
      Nat.card (MulAction.toPermHom G (G ⧸ H)).range = p ∧
      H.normalCore.index = p ∧ H.normalCore = H := by
  have : H.FiniteIndex := ⟨by rw [hH]; exact hp.ne_zero⟩
  have : Finite (G ⧸ H) := inferInstance
  set φ := MulAction.toPermHom G (G ⧸ H) with hφ
  have hker : φ.ker = H.normalCore := (Subgroup.normalCore_eq_ker H).symm
  have hle : H.normalCore ≤ H := normalCore_le H
  have hidx : H.normalCore.index = Nat.card φ.range := by rw [← hker, index_ker]
  have hfac : Nat.card φ.range ∣ p.factorial := by
    have := card_subgroup_dvd_card φ.range
    rwa [Nat.card_perm, ← index_eq_card, hH] at this
  have hpd : p ∣ Nat.card φ.range := by
    rw [← hidx, ← hH]; exact index_dvd_of_le hle
  have hprimes : ∀ q : ℕ, q.Prime → q ∣ Nat.card φ.range → q = p := by
    intro q hq hqd
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := φ.range) q hqd
    obtain ⟨g, hg⟩ := x.2
    have h1 : q ∣ orderOf g := by
      have := orderOf_map_dvd φ g
      rwa [hg, Subgroup.orderOf_coe, hx] at this
    have h2 : p ≤ q := not_lt.1 (fun h => hsmall g q hq h h1)
    have h3 : q ≤ p := (Nat.Prime.dvd_factorial hq).1 (hqd.trans hfac)
    omega
  have h0 : Nat.card φ.range ≠ 0 := Nat.card_pos.ne'
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd h0 (p := p) (fun {d} hd hdd => hprimes d hd hdd)
  have hcard : Nat.card φ.range = p := by
    set a := (Nat.card φ.range).primeFactorsList.length
    have ha0 : a ≠ 0 := by
      intro h
      rw [hpow, h, pow_zero] at hpd
      exact hp.one_lt.ne' (Nat.dvd_one.1 hpd)
    have ha2 : ¬ 2 ≤ a := by
      intro h
      have h2 : p ^ 2 ∣ p.factorial := (pow_dvd_pow p h).trans (hpow ▸ hfac)
      have h3 : p.factorial = p * (p - 1).factorial := (Nat.mul_factorial_pred hp.ne_zero).symm
      rw [h3, pow_two] at h2
      have h4 := (Nat.mul_dvd_mul_iff_left hp.pos).1 h2
      have h5 := (Nat.Prime.dvd_factorial hp).1 h4
      have := hp.pos
      omega
    have : a = 1 := by omega
    rw [hpow, this, pow_one]
  have hci : H.normalCore.index = p := hidx.trans hcard
  refine ⟨hle, inferInstance, hfac, hpd, hcard, hci, ?_⟩
  have h1 := relIndex_mul_index hle
  rw [hci, hH] at h1
  have h2 : H.normalCore.relIndex H = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (by rw [h1, one_mul])
  exact le_antisymm hle (relIndex_eq_one.1 h2)

/-- The maps `(x, y) ↦ ((-1)^m x + k, y + m)` of the integer grid. -/
def gridMap (k m : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun z := ((m.negOnePow : ℤ) * z.1 + k, z.2 + m)
  invFun z := ((m.negOnePow : ℤ) * (z.1 - k), z.2 - m)
  left_inv z := by
    have h : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    ext <;> simp [← mul_assoc, h]
  right_inv z := by
    have h : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    ext <;> simp [← mul_assoc, h]

lemma gridMap_mul (k m k' m' : ℤ) :
    gridMap k m * gridMap k' m' = gridMap (k + (m.negOnePow : ℤ) * k') (m + m') := by
  refine Equiv.ext (fun z => ?_)
  change ((m.negOnePow : ℤ) * ((m'.negOnePow : ℤ) * z.1 + k') + k, z.2 + m' + m)
    = (((m + m').negOnePow : ℤ) * z.1 + (k + (m.negOnePow : ℤ) * k'), z.2 + (m + m'))
  rw [Int.negOnePow_add, Units.val_mul]
  ext
  · dsimp only; ring
  · dsimp only; ring

lemma gridMap_zero : gridMap 0 0 = 1 := by
  refine Equiv.ext (fun z => ?_)
  change (((0 : ℤ).negOnePow : ℤ) * z.1 + 0, z.2 + 0) = z
  simp

lemma gridMap_inv (k m : ℤ) :
    (gridMap k m)⁻¹ = gridMap (-((m.negOnePow : ℤ) * k)) (-m) := by
  apply inv_eq_of_mul_eq_one_right
  have h : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [gridMap_mul, ← gridMap_zero]
  congr 1
  · rw [mul_neg, ← mul_assoc, h]; ring
  · ring

def gridGroup : Subgroup (Equiv.Perm (ℤ × ℤ)) where
  carrier := {f | ∃ k m, f = gridMap k m}
  one_mem' := ⟨0, 0, gridMap_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k, m, rfl⟩ ⟨k', m', rfl⟩
    exact ⟨_, _, gridMap_mul k m k' m'⟩
  inv_mem' := by
    rintro _ ⟨k, m, rfl⟩
    exact ⟨_, _, gridMap_inv k m⟩

def el (k m : ℤ) : gridGroup := ⟨gridMap k m, k, m, rfl⟩

lemma el_surj (g : gridGroup) : ∃ k m, g = el k m := by
  obtain ⟨k, m, h⟩ := g.2
  exact ⟨k, m, Subtype.ext h⟩

lemma el_mul (k m k' m' : ℤ) :
    el k m * el k' m' = el (k + (m.negOnePow : ℤ) * k') (m + m') :=
  Subtype.ext (gridMap_mul k m k' m')

lemma el_inv (k m : ℤ) : (el k m)⁻¹ = el (-((m.negOnePow : ℤ) * k)) (-m) :=
  Subtype.ext (gridMap_inv k m)

lemma el_one : el 0 0 = 1 := Subtype.ext gridMap_zero

lemma el_inj {k m k' m' : ℤ} (h : el k m = el k' m') : k = k' ∧ m = m' := by
  have := congrArg (fun g : gridGroup => (g : Equiv.Perm (ℤ × ℤ)) (0, 0)) h
  change (((m.negOnePow : ℤ) * 0 + k, (0 : ℤ) + m) = ((m'.negOnePow : ℤ) * 0 + k', (0 : ℤ) + m'))
    at this
  simpa using this

lemma el_pow (k m : ℤ) (j : ℕ) : ∃ k', el k m ^ j = el k' (j * m) := by
  induction j with
  | zero => exact ⟨0, by rw [pow_zero, ← el_one]; simp⟩
  | succ j ih =>
    obtain ⟨k', h⟩ := ih
    refine ⟨k' + ((j * m : ℤ).negOnePow : ℤ) * k, ?_⟩
    rw [pow_succ, h, el_mul]
    congr 1
    push_cast; ring

lemma el_pow_zero (k : ℤ) (j : ℕ) : el k 0 ^ j = el (j * k) 0 := by
  induction j with
  | zero => rw [pow_zero, ← el_one]; simp
  | succ j ih =>
    rw [pow_succ, ih, el_mul]
    congr 1
    simp; ring

lemma grid_torsionFree (g : gridGroup) (hg : g ≠ 1) : ¬ IsOfFinOrder g := by
  intro h
  obtain ⟨j, hj, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨k, m, rfl⟩ := el_surj g
  have hj' : (j : ℤ) ≠ 0 := by exact_mod_cast hj.ne'
  obtain ⟨k', hk'⟩ := el_pow k m j
  rw [hk', ← el_one] at hp
  have hm : m = 0 := (mul_eq_zero.1 (el_inj hp).2).resolve_left hj'
  subst hm
  rw [el_pow_zero] at hk'
  have hk : k = 0 := (mul_eq_zero.1 (el_inj (hk'.trans hp)).1).resolve_left hj'
  exact hg (by rw [hk, el_one])

def gridH : Subgroup gridGroup where
  carrier := {g | ∃ k m, (3 : ℤ) ∣ k ∧ g = el k m}
  one_mem' := ⟨0, 0, dvd_zero _, el_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k, m, h, rfl⟩ ⟨k', m', h', rfl⟩
    exact ⟨_, _, dvd_add h (dvd_mul_of_dvd_right h' _), el_mul k m k' m'⟩
  inv_mem' := by
    rintro _ ⟨k, m, h, rfl⟩
    exact ⟨_, _, dvd_neg.2 (dvd_mul_of_dvd_right h _), el_inv k m⟩

lemma mem_gridH (k m : ℤ) : el k m ∈ gridH ↔ (3 : ℤ) ∣ k := by
  constructor
  · rintro ⟨k', m', h, e⟩
    rw [(el_inj e).1]; exact h
  · exact fun h => ⟨k, m, h, rfl⟩

lemma gridH_index : gridH.index = 3 := by
  let f : Fin 3 → gridGroup ⧸ gridH := fun j => QuotientGroup.mk (el (j : ℕ) 0)
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have := QuotientGroup.eq.1 h
      rw [el_inv, el_mul, mem_gridH] at this
      simp only [neg_zero, Int.negOnePow_zero, Units.val_one, one_mul] at this
      have hi := i.2
      have hj := j.2
      exact Fin.ext (by omega)
    · intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, m, rfl⟩ := el_surj g
      refine ⟨⟨(k % 3).toNat, by omega⟩, ?_⟩
      apply QuotientGroup.eq.2
      rw [el_inv, el_mul, mem_gridH]
      simp only [neg_zero, Int.negOnePow_zero, Units.val_one, one_mul]
      omega
  rw [index_eq_card, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

lemma gridH_not_normal : ¬ gridH.Normal := by
  intro h
  have hw : el 0 1 ∈ gridH := (mem_gridH 0 1).2 (dvd_zero _)
  have := h.conj_mem _ hw (el 1 0)
  rw [el_inv, el_mul, el_mul, mem_gridH] at this
  simp at this

lemma grid_order_two :
    orderOf (MulAction.toPermHom gridGroup (gridGroup ⧸ gridH) (el 0 1)) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · refine Equiv.ext (fun q => ?_)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, m, rfl⟩ := el_surj g
    rw [← map_pow, Equiv.Perm.one_apply]
    change (QuotientGroup.mk (el 0 1 ^ 2 * el k m) : gridGroup ⧸ gridH) = QuotientGroup.mk (el k m)
    apply QuotientGroup.eq.2
    rw [pow_two, el_mul, el_mul, el_inv, el_mul, mem_gridH]
    have h2 : (2 : ℤ).negOnePow = 1 := Int.negOnePow_even 2 even_two
    norm_num [h2]
    rw [show -m + -2 = -(2 + m) by ring, Int.negOnePow_neg, neg_add_cancel]
    exact dvd_zero _
  · intro h
    have := congrArg (fun σ : Equiv.Perm (gridGroup ⧸ gridH) => σ (QuotientGroup.mk (el 1 0))) h
    change (QuotientGroup.mk (el 0 1 * el 1 0) : gridGroup ⧸ gridH) = QuotientGroup.mk (el 1 0) at this
    have := QuotientGroup.eq.1 this
    rw [el_mul, el_inv, el_mul, mem_gridH] at this
    simp [Int.negOnePow_neg] at this

lemma dihedral_index_three :
    ∃ H : Subgroup (DihedralGroup 0), H.index = 3 ∧ ¬ H.Normal := by
  let H : Subgroup (DihedralGroup 0) :=
    { carrier := {g | match g with
        | .r i => (3 : ℤ) ∣ (show ℤ from i)
        | .sr i => (3 : ℤ) ∣ (show ℤ from i)}
      one_mem' := by
        change (3 : ℤ) ∣ 0
        exact dvd_zero _
      mul_mem' := by
        rintro (a | a) (b | b) ha hb <;>
          change (3 : ℤ) ∣ (show ℤ from a) at ha <;>
          change (3 : ℤ) ∣ (show ℤ from b) at hb
        · change (3 : ℤ) ∣ (show ℤ from a) + (show ℤ from b)
          exact dvd_add ha hb
        · change (3 : ℤ) ∣ (show ℤ from b) - (show ℤ from a)
          exact dvd_sub hb ha
        · change (3 : ℤ) ∣ (show ℤ from a) + (show ℤ from b)
          exact dvd_add ha hb
        · change (3 : ℤ) ∣ (show ℤ from b) - (show ℤ from a)
          exact dvd_sub hb ha
      inv_mem' := by
        rintro (a | a) ha
        · change (3 : ℤ) ∣ -(show ℤ from a)
          exact dvd_neg.2 (show (3 : ℤ) ∣ (show ℤ from a) from ha)
        · exact ha }
  refine ⟨H, ?_, fun h => ?_⟩
  · let f : Fin 3 → DihedralGroup 0 ⧸ H := fun j =>
      QuotientGroup.mk (DihedralGroup.r (show ZMod 0 from ((j : ℕ) : ℤ)))
    have hf : Function.Bijective f := by
      constructor
      · intro i j h
        have h' : (3 : ℤ) ∣ -((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) := QuotientGroup.eq.1 h
        have hi := i.2
        have hj := j.2
        exact Fin.ext (by omega)
      · intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rcases g with a | a
        · obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (show ℤ from a) := ⟨_, rfl⟩
          refine ⟨⟨(n % 3).toNat, by omega⟩, QuotientGroup.eq.2 ?_⟩
          change (3 : ℤ) ∣ -(((n % 3).toNat : ℕ) : ℤ) + (show ℤ from a)
          omega
        · obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (show ℤ from a) := ⟨_, rfl⟩
          refine ⟨⟨((-n) % 3).toNat, by omega⟩, QuotientGroup.eq.2 ?_⟩
          change (3 : ℤ) ∣ (show ℤ from a) - -((((-n) % 3).toNat : ℕ) : ℤ)
          omega
    rw [index_eq_card, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]
  · have hs : DihedralGroup.sr (show ZMod 0 from (0 : ℤ)) ∈ H := by
      change (3 : ℤ) ∣ 0
      exact dvd_zero _
    have h' := h.conj_mem _ hs (DihedralGroup.r (show ZMod 0 from (1 : ℤ)))
    change (3 : ℤ) ∣ (0 : ℤ) - 1 + -1 at h'
    omega

lemma normal_order_p_central {G : Type*} [Group G] (p : ℕ) (hp : p.Prime)
    (_hfin : ∀ g : G, IsOfFinOrder g) (hsmall : ∀ g : G, ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ orderOf g)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = p) : N ≤ center G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite N := Nat.finite_of_card_ne_zero (by rw [hN]; exact hp.ne_zero)
  have : IsCyclic N := isCyclic_of_prime_card hN
  have haut : Nat.card (MulAut N) = p - 1 := by
    rw [Nat.card_congr (IsCyclic.mulAutMulEquiv N).toEquiv, hN, Nat.card_eq_fintype_card,
      ZMod.card_units]
  have : Finite (MulAut N) := Nat.finite_of_card_ne_zero (by
    rw [haut]; have := hp.two_le; omega)
  intro n hn
  rw [mem_center_iff]
  intro g
  have h1 : orderOf (MulAut.conjNormal (H := N) g) = 1 := by
    by_contra h
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h
    have h2 : q ∣ orderOf g := hqd.trans (orderOf_map_dvd _ g)
    have h3 : q ∣ p - 1 := hqd.trans (haut ▸ orderOf_dvd_natCard _)
    have := Nat.le_of_dvd (by have := hp.two_le; omega) h3
    exact hsmall g q hq (by have := hp.two_le; omega) h2
  rw [orderOf_eq_one_iff] at h1
  have h2 := congrArg (fun σ : MulAut N => ((σ ⟨n, hn⟩ : N) : G)) h1
  simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h2
  exact mul_inv_eq_iff_eq_mul.1 h2

lemma square_of_odd_order {G : Type*} [Group G] (g : G) (k : ℕ) (hk : orderOf g = 2 * k + 1) :
    (g ^ (k + 1)) ^ 2 = g := by
  have h := pow_orderOf_eq_one g
  rw [hk] at h
  rw [← pow_mul, show (k + 1) * 2 = 2 * k + 1 + 1 by ring, pow_succ, h, one_mul]

/-- `x.tech.use-the-smallest-prime-divisor.14.solution` -/
theorem sol14 :
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → (∀ g : G, IsOfFinOrder g) →
      (∀ g : G, ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ orderOf g) →
      ∀ H : Subgroup G, H.index = p → H.Normal ∧ H.normalCore = H ∧ H.normalCore ≤ H ∧
        Nat.card (G ⧸ H) = p ∧ MulAction.IsPretransitive G (G ⧸ H) ∧
        Nat.card (MulAction.toPermHom G (G ⧸ H)).range ∣ p.factorial ∧
        p ∣ Nat.card (MulAction.toPermHom G (G ⧸ H)).range ∧
        Nat.card (MulAction.toPermHom G (G ⧸ H)).range = p ∧ H.normalCore.index = p) ∧
    ((∀ g : gridGroup, g ≠ 1 → ¬ IsOfFinOrder g) ∧ gridH.index = 3 ∧ ¬ gridH.Normal ∧
      (∀ g : gridGroup, IsOfFinOrder g → ∀ q : ℕ, q.Prime → q < 3 → ¬ q ∣ orderOf g) ∧
      ¬ IsOfFinOrder (el 0 1) ∧
      orderOf (MulAction.toPermHom gridGroup (gridGroup ⧸ gridH) (el 0 1)) = 2) ∧
    ((∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 2 → H.Normal ∧
        Nat.card (MulAction.toPermHom G (G ⧸ H)).range ∣ Nat.factorial 2 ∧
        ∀ g ∉ H, (∀ x : G, x ∉ H ↔ g⁻¹ * x ∈ H) ∧ (∀ x : G, x ∉ H ↔ x * g⁻¹ ∈ H)) ∧
      ¬ ∃ q : ℕ, q.Prime ∧ q < 2) ∧
    (∀ (G : Type*) [Group G], (∀ g : G, ∃ x : G, x ^ 2 = g) →
      ∀ H : Subgroup G, H.index = 3 → H.Normal) ∧
    ((∀ (G : Type*) [Group G] (g : G) (k : ℕ), orderOf g = 2 * k + 1 → (g ^ (k + 1)) ^ 2 = g) ∧
      (∀ (G : Type*) [Group G], (∀ g : G, IsOfFinOrder g) →
        (∀ g : G, ∀ q : ℕ, q.Prime → q < 3 → ¬ q ∣ orderOf g) → ∀ g : G, ∃ x : G, x ^ 2 = g)) ∧
    ((∀ g : Multiplicative ℚ, ∃ x, x ^ 2 = g) ∧
      (∀ g : Multiplicative ℚ, g ≠ 1 → ¬ IsOfFinOrder g)) ∧
    (∃ H : Subgroup (DihedralGroup 0), H.index = 3 ∧ ¬ H.Normal) ∧
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → (∀ g : G, IsOfFinOrder g) →
      (∀ g : G, ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ orderOf g) →
      ∀ (N : Subgroup G) [N.Normal], Nat.card N = p → N ≤ center G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, dihedral_index_three, ?_⟩
  · intro G _ p hp hfin hsmall H hH
    obtain ⟨h1, _, h3, h4, h5, h6, h7⟩ := card_range_of_index_prime p hp hfin hsmall H hH
    exact ⟨h7 ▸ inferInstance, h7, h1, by rw [← index_eq_card, hH], inferInstance, h3, h4, h5, h6⟩
  · refine ⟨grid_torsionFree, gridH_index, gridH_not_normal, ?_, ?_, grid_order_two⟩
    · intro g hg q hq _ hd
      have : g = 1 := by_contra (fun h => grid_torsionFree g h hg)
      rw [this, orderOf_one] at hd
      exact hq.one_lt.ne' (Nat.dvd_one.1 hd)
    · refine grid_torsionFree _ (fun h => ?_)
      rw [← el_one] at h
      exact one_ne_zero (el_inj h).2
  · refine ⟨fun G _ H hH => ?_, fun ⟨q, hq, h⟩ => by have := hq.two_le; omega⟩
    have hn : H.Normal := normal_of_index_eq_two hH
    have : H.FiniteIndex := ⟨by omega⟩
    refine ⟨hn, ?_, fun g hg => ⟨fun x => ?_, fun x => ?_⟩⟩
    · have := card_subgroup_dvd_card (MulAction.toPermHom G (G ⧸ H)).range
      rwa [Nat.card_perm, ← index_eq_card, hH] at this
    · rw [mul_mem_iff_of_index_two hH, inv_mem_iff]
      tauto
    · rw [mul_mem_iff_of_index_two hH, inv_mem_iff]
      tauto
  · intro G _ hsq H hH
    have : H.FiniteIndex := ⟨by omega⟩
    set φ := MulAction.toPermHom G (G ⧸ H) with hφ
    have hker : φ.ker = H.normalCore := (Subgroup.normalCore_eq_ker H).symm
    have hle : H.normalCore ≤ H := normalCore_le H
    have hidx : H.normalCore.index = Nat.card φ.range := by rw [← hker, index_ker]
    have h6 : Nat.card φ.range ∣ 6 := by
      have := card_subgroup_dvd_card φ.range
      rwa [Nat.card_perm, ← index_eq_card, hH] at this
    have h3 : 3 ∣ Nat.card φ.range := by
      rw [← hidx, ← hH]; exact index_dvd_of_le hle
    have hne : Nat.card φ.range ≠ 6 := by
      intro h
      have hI : ∀ y : φ.range, ∃ z : φ.range, z ^ 2 = y := by
        rintro ⟨_, g, rfl⟩
        obtain ⟨x, hx⟩ := hsq g
        exact ⟨⟨φ x, x, rfl⟩, Subtype.ext (by simp [← map_pow, hx])⟩
      have : Finite φ.range := inferInstance
      have hinj : Function.Injective (fun z : φ.range => z ^ 2) := Finite.injective_iff_surjective.2 hI
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := φ.range) 2 (by rw [h]; decide)
      have : t = 1 := hinj (show t ^ 2 = 1 ^ 2 by rw [one_pow, ← ht, pow_orderOf_eq_one])
      rw [this, orderOf_one] at ht
      omega
    have hcard : Nat.card φ.range = 3 := by
      have h1 := Nat.le_of_dvd (by norm_num) h6
      have h0 : 0 < Nat.card φ.range := Nat.card_pos
      omega
    have h1 := relIndex_mul_index hle
    rw [hidx, hcard, hH] at h1
    have h2 : H.normalCore.relIndex H = 1 := by omega
    have : H.normalCore = H := le_antisymm hle (relIndex_eq_one.1 h2)
    exact this ▸ inferInstance
  · refine ⟨fun G _ g k hk => square_of_odd_order g k hk, fun G _ hfin hsmall g => ?_⟩
    have h2 : ¬ 2 ∣ orderOf g := hsmall g 2 Nat.prime_two (by norm_num)
    exact ⟨_, square_of_odd_order g (orderOf g / 2) (by omega)⟩
  · refine ⟨fun g => ⟨Multiplicative.ofAdd (g.toAdd / 2), ?_⟩, fun g hg h => ?_⟩
    · rw [← ofAdd_nsmul]
      apply Multiplicative.toAdd.injective
      simp; ring
    · obtain ⟨j, hj, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      have := congrArg Multiplicative.toAdd hp
      rw [toAdd_pow, toAdd_one, smul_eq_zero] at this
      rcases this with h | h
      · omega
      · exact hg (Multiplicative.toAdd.injective h)
  · intro G _ p hp hfin hsmall N _ hN
    exact normal_order_p_central p hp hfin hsmall N hN

/-! ### Exercise 15 -/

/-- `x.tech.use-the-smallest-prime-divisor.15.solution` -/
theorem sol15 (G : Type*) [Group G] [Finite G] (hG : Nat.card G = 45) :
    Nat.card (Sylow 5 G) ∣ 9 ∧ Nat.card (Sylow 5 G) ≡ 1 [MOD 5] ∧
    Nat.divisors 9 = {1, 3, 9} ∧ (1 % 5 = 1 ∧ 3 % 5 = 3 ∧ 9 % 5 = 4) ∧
    Nat.card (Sylow 5 G) = 1 ∧
    ∀ Q : Sylow 5 G, Nat.card Q = 5 ∧ (Q : Subgroup G).Normal := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hc : ∀ Q : Sylow 5 G, Nat.card Q = 5 := fun Q => by
    simpa using card_sylow_eq (k := 1) (m := 9) Q (by rw [hG]; rfl) (by decide)
  obtain ⟨Q⟩ : Nonempty (Sylow 5 G) := inferInstance
  have hi : (Q : Subgroup G).index = 9 := by
    have := (Q : Subgroup G).card_mul_index
    rw [hc Q, hG] at this
    omega
  have hd : Nat.card (Sylow 5 G) ∣ 9 := hi ▸ Q.card_dvd_index
  have hm := card_sylow_modEq_one 5 G
  have h9 : Nat.divisors 9 = {1, 3, 9} := by decide
  have h1 : Nat.card (Sylow 5 G) = 1 := by
    have : Nat.card (Sylow 5 G) ∈ ({1, 3, 9} : Finset ℕ) := h9 ▸ Nat.mem_divisors.2 ⟨hd, by norm_num⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    unfold Nat.ModEq at hm
    omega
  have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.1 h1).1
  exact ⟨hd, hm, h9, ⟨rfl, rfl, rfl⟩, h1, fun P => ⟨hc P, Sylow.normal_of_subsingleton P⟩⟩

/-! ### Exercise 16 -/

/-- `x.tech.use-the-smallest-prime-divisor.16.solution` -/
theorem sol16 (G : Type*) [Group G] (hG : Nat.card G = 36) :
    Nat.card (Sylow 3 G) ∣ 4 ∧ Nat.card (Sylow 3 G) ≡ 1 [MOD 3] ∧
    (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4) ∧
    (Nat.card (Sylow 3 G) = 1 → ∀ P : Sylow 3 G, (P : Subgroup G).Normal ∧ Nat.card P = 9) ∧
    (Nat.card (Sylow 3 G) = 4 → MulAction.IsPretransitive G (Sylow 3 G) ∧
      (MulAction.toPermHom G (Sylow 3 G)).ker ≠ ⊥ ∧ (MulAction.toPermHom G (Sylow 3 G)).ker ≠ ⊤) ∧
    (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤) ∧ ¬ IsSimpleGroup G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : ∀ Q : Sylow 3 G, Nat.card Q = 9 := fun Q => by
    simpa using card_sylow_eq (k := 2) (m := 4) Q (by rw [hG]; rfl) (by decide)
  obtain ⟨Q⟩ : Nonempty (Sylow 3 G) := inferInstance
  have hi : (Q : Subgroup G).index = 4 := by
    have := (Q : Subgroup G).card_mul_index
    rw [hc Q, hG] at this
    omega
  have hd : Nat.card (Sylow 3 G) ∣ 4 := hi ▸ Q.card_dvd_index
  have hm := card_sylow_modEq_one 3 G
  have h14 : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    have h1 := Nat.le_of_dvd (by norm_num) hd
    have h0 : 0 < Nat.card (Sylow 3 G) := Nat.card_pos
    unfold Nat.ModEq at hm
    omega
  have one : Nat.card (Sylow 3 G) = 1 →
      ∀ P : Sylow 3 G, (P : Subgroup G).Normal ∧ Nat.card P = 9 := by
    intro h P
    have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.1 h).1
    exact ⟨Sylow.normal_of_subsingleton P, hc P⟩
  have four : Nat.card (Sylow 3 G) = 4 → MulAction.IsPretransitive G (Sylow 3 G) ∧
      (MulAction.toPermHom G (Sylow 3 G)).ker ≠ ⊥ ∧ (MulAction.toPermHom G (Sylow 3 G)).ker ≠ ⊤ := by
    intro h
    refine ⟨inferInstance, fun hb => ?_, fun ht => ?_⟩
    · rw [MonoidHom.ker_eq_bot_iff] at hb
      have := card_dvd_of_injective _ hb
      rw [hG, Nat.card_perm, h] at this
      exact absurd this (by decide)
    · have : Subsingleton (Sylow 3 G) := by
        refine ⟨fun P R => ?_⟩
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P R
        have : g ∈ (MulAction.toPermHom G (Sylow 3 G)).ker := ht ▸ mem_top g
        have := congrArg (fun σ : Equiv.Perm (Sylow 3 G) => σ P) (MonoidHom.mem_ker.1 this)
        rw [← hg]; exact this.symm
      have := Nat.card_of_subsingleton (α := Sylow 3 G) Q
      omega
  have hN : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    rcases h14 with h | h
    · refine ⟨Q, (one h Q).1, fun hb => ?_, fun ht => ?_⟩
      · have := hc Q
        change Nat.card (Q : Subgroup G) = 9 at this
        rw [hb, card_bot] at this
        omega
      · have := hc Q
        change Nat.card (Q : Subgroup G) = 9 at this
        rw [ht, card_top, hG] at this
        omega
    · exact ⟨_, MonoidHom.normal_ker _, (four h).2.1, (four h).2.2⟩
  refine ⟨hd, hm, h14, one, four, hN, fun hs => ?_⟩
  obtain ⟨N, hn, hb, ht⟩ := hN
  rcases hn.eq_bot_or_eq_top with h | h
  · exact hb h
  · exact ht h

/-! ### `ana.ends.false-always` -/

open Real Set Filter Topology

/-- `u` has a continuous second derivative on `[0,1]`, `-u'' + q u = f` there, and `u 0 = u 1 = 0`. -/
def IsSol (q f u : ℝ → ℝ) : Prop :=
  ∃ u' u'' : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc 0 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' x) (Icc 0 1) x) ∧
    ContinuousOn u'' (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, -u'' x + q x * u x = f x) ∧
    u 0 = 0 ∧ u 1 = 0

lemma integral_sin_pi : ∫ x in (0 : ℝ)..1, sin (π * x) = 2 / π := by
  rw [intervalIntegral.integral_comp_mul_left _ pi_ne_zero, mul_zero, mul_one, integral_sin,
    cos_zero, cos_pi, smul_eq_mul]
  ring

lemma by_parts_twice (u u' u'' : ℝ → ℝ)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc 0 1) x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' x) (Icc 0 1) x)
    (h3 : ContinuousOn u'' (Icc 0 1)) (h0 : u 0 = 0) (h11 : u 1 = 0) :
    ∫ x in (0 : ℝ)..1, u'' x * sin (π * x) = -π ^ 2 * ∫ x in (0 : ℝ)..1, u x * sin (π * x) := by
  have cu : ContinuousOn u (Icc 0 1) := fun x hx => (h1 x hx).continuousWithinAt
  have cu' : ContinuousOn u' (Icc 0 1) := fun x hx => (h2 x hx).continuousWithinAt
  have cs : ContinuousOn (fun x => sin (π * x)) (Icc (0 : ℝ) 1) := by fun_prop
  have cc : ContinuousOn (fun x => cos (π * x)) (Icc (0 : ℝ) 1) := by fun_prop
  have I1 : IntervalIntegrable (fun x => u'' x * sin (π * x)) MeasureTheory.volume 0 1 :=
    (h3.mul cs).intervalIntegrable_of_Icc zero_le_one
  have I2 : IntervalIntegrable (fun x => u x * sin (π * x)) MeasureTheory.volume 0 1 :=
    (cu.mul cs).intervalIntegrable_of_Icc zero_le_one
  have key : ∫ x in (0 : ℝ)..1, (u'' x * sin (π * x) + π ^ 2 * (u x * sin (π * x)))
      = (u' 1 * sin (π * 1) - π * (u 1 * cos (π * 1)))
        - (u' 0 * sin (π * 0) - π * (u 0 * cos (π * 0))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun x => u' x * sin (π * x) - π * (u x * cos (π * x))) zero_le_one
      ((cu'.mul cs).sub (continuousOn_const.mul (cu.mul cc))) (fun x hx => ?_)
      (I1.add (I2.const_mul _))
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hn : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have d1 := (h1 x hx').hasDerivAt hn
    have d2 := (h2 x hx').hasDerivAt hn
    have dl : HasDerivAt (fun y : ℝ => π * y) π x := by
      simpa using (hasDerivAt_id x).const_mul π
    have D := (d2.mul dl.sin).sub ((d1.mul dl.cos).const_mul π)
    exact D.congr_deriv (by ring)
  rw [intervalIntegral.integral_add I1 (I2.const_mul _), intervalIntegral.integral_const_mul,
    h0, h11, mul_one, mul_zero, sin_pi, sin_zero] at key
  linarith

/-- `ana.ends.false-always.witness` -/
theorem falseAlways :
    ContinuousOn (fun _ : ℝ => -π ^ 2) (Icc 0 1) ∧
    (∀ u u' u'' : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Icc 0 1) x) →
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' x) (Icc 0 1) x) →
      ContinuousOn u'' (Icc 0 1) → u 0 = 0 → u 1 = 0 →
      ∫ x in (0 : ℝ)..1, u'' x * sin (π * x) = -π ^ 2 * ∫ x in (0 : ℝ)..1, u x * sin (π * x)) ∧
    ∫ x in (0 : ℝ)..1, sin (π * x) = 2 / π ∧
    (¬ ∃ u, IsSol (fun _ => -π ^ 2) (fun _ => 1) u) ∧
    (∀ t : ℝ, IsSol (fun _ => -π ^ 2) (fun _ => 0) (fun x => t * sin (π * x))) ∧
    Set.InjOn (fun (t : ℝ) (x : Icc (0 : ℝ) 1) => t * sin (π * x)) univ ∧
    ¬ (∀ q : ℝ → ℝ, ContinuousOn q (Icc 0 1) → ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      ∃ u, IsSol q f u ∧ ∀ v, IsSol q f v → EqOn v u (Icc 0 1)) := by
  have none : ¬ ∃ u, IsSol (fun _ => -π ^ 2) (fun _ => 1) u := by
    rintro ⟨u, u', u'', h1, h2, h3, he, h0, h11⟩
    have B := by_parts_twice u u' u'' h1 h2 h3 h0 h11
    have cu : ContinuousOn u (Icc 0 1) := fun x hx => (h1 x hx).continuousWithinAt
    have cs : ContinuousOn (fun x => sin (π * x)) (Icc (0 : ℝ) 1) := by fun_prop
    have I2 : IntervalIntegrable (fun x => u x * sin (π * x)) MeasureTheory.volume 0 1 :=
      (cu.mul cs).intervalIntegrable_of_Icc zero_le_one
    have Is : IntervalIntegrable (fun x => sin (π * x)) MeasureTheory.volume 0 1 :=
      cs.intervalIntegrable_of_Icc zero_le_one
    have E : ∫ x in (0 : ℝ)..1, u'' x * sin (π * x)
        = ∫ x in (0 : ℝ)..1, (-π ^ 2 * (u x * sin (π * x)) - sin (π * x)) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le zero_le_one] at hx
      have := he x hx
      have hu : u'' x = -π ^ 2 * u x - 1 := by linarith
      simp only [hu]; ring
    rw [intervalIntegral.integral_sub (I2.const_mul _) Is, intervalIntegral.integral_const_mul,
      integral_sin_pi, B] at E
    have : (0 : ℝ) < 2 / π := div_pos two_pos pi_pos
    linarith
  have many : ∀ t : ℝ, IsSol (fun _ => -π ^ 2) (fun _ => 0) (fun x => t * sin (π * x)) := by
    intro t
    have dl : ∀ x : ℝ, HasDerivAt (fun y : ℝ => π * y) π x := fun x => by
      simpa using (hasDerivAt_id x).const_mul π
    refine ⟨fun x => t * (cos (π * x) * π), fun x => t * (-sin (π * x) * π * π),
      fun x _ => ((dl x).sin.const_mul t).hasDerivWithinAt,
      fun x _ => (((dl x).cos.mul_const π).const_mul t).hasDerivWithinAt,
      by fun_prop, fun x _ => by ring, by simp, by simp⟩
  have inj : Set.InjOn (fun (t : ℝ) (x : Icc (0 : ℝ) 1) => t * sin (π * x)) univ := by
    intro a _ b _ h
    have := congrFun h ⟨1 / 2, by norm_num, by norm_num⟩
    simpa [← div_eq_mul_inv] using this
  refine ⟨continuousOn_const, by_parts_twice, integral_sin_pi, none, many, inj, fun h => ?_⟩
  obtain ⟨u, hu, _⟩ := h (fun _ => -π ^ 2) continuousOn_const (fun _ => 1) continuousOn_const
  exact none ⟨u, hu⟩

/-! ### `ana.ends.false-formal` -/

section Formal

open PowerSeries Nat

lemma euler_coeff (a : ℕ → ℝ) (n : ℕ) :
    coeff n (X ^ 2 * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.mk a)) + (3 * X - 1) * PowerSeries.derivative (PowerSeries.mk a) + PowerSeries.mk a)
      = ((n : ℝ) + 1) ^ 2 * a n - ((n : ℝ) + 1) * a (n + 1) := by
  have e : X ^ 2 * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.mk a)) + (3 * X - 1) * PowerSeries.derivative (PowerSeries.mk a) + PowerSeries.mk a
      = X * (X * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.mk a))) + C (3 : ℝ) * (X * PowerSeries.derivative (PowerSeries.mk a))
        - PowerSeries.derivative (PowerSeries.mk a) + PowerSeries.mk a := by
    rw [show (C (3 : ℝ) : PowerSeries ℝ) = 3 from map_ofNat C 3]; ring
  rw [e]
  simp only [map_add, map_sub, coeff_C_mul]
  rcases n with _ | _ | n
  · simp only [coeff_zero_X_mul, coeff_derivative, PowerSeries.coeff_mk]
    push_cast; ring
  · simp only [coeff_succ_X_mul, coeff_zero_X_mul, coeff_derivative, PowerSeries.coeff_mk]
    push_cast; ring
  · simp only [coeff_succ_X_mul, coeff_derivative, PowerSeries.coeff_mk]
    push_cast; ring

lemma terms_not_tendsto (x : ℂ) (hx : x ≠ 0) :
    ¬ Tendsto (fun n : ℕ => (n ! : ℂ) * x ^ n) atTop (𝓝 0) := by
  intro h
  have h1 := h.norm
  have h2 := FloorSemiring.tendsto_pow_div_factorial_atTop (K := ℝ) ‖x‖⁻¹
  have h3 := h1.mul h2
  rw [norm_zero, zero_mul] at h3
  have e : (fun n : ℕ => ‖(n ! : ℂ) * x ^ n‖ * (‖x‖⁻¹ ^ n / (n ! : ℝ))) = fun _ => 1 := by
    funext n
    have hf : (n ! : ℝ) ≠ 0 := by positivity
    have hn : ‖x‖ ^ n ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hx)
    rw [norm_mul, norm_pow, Complex.norm_natCast, inv_pow]
    field_simp
  rw [e] at h3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

/-- `ana.ends.false-formal.witness` -/
theorem falseFormal :
    (∀ (a : ℕ → ℝ) (n : ℕ), coeff n (X ^ 2 * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.mk a))
        + (3 * X - 1) * PowerSeries.derivative (PowerSeries.mk a) + PowerSeries.mk a)
        = (n : ℝ) * ((n : ℝ) - 1) * a n + 3 * n * a n - ((n : ℝ) + 1) * a (n + 1) + a n ∧
      (n : ℝ) * ((n : ℝ) - 1) * a n + 3 * n * a n - ((n : ℝ) + 1) * a (n + 1) + a n
        = ((n : ℝ) + 1) ^ 2 * a n - ((n : ℝ) + 1) * a (n + 1)) ∧
    (∀ a : ℕ → ℝ, (X ^ 2 * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.mk a))
        + (3 * X - 1) * PowerSeries.derivative (PowerSeries.mk a) + PowerSeries.mk a = 0 ↔ ∀ n, a (n + 1) = ((n : ℝ) + 1) * a n) ∧
      ((∀ n, a (n + 1) = ((n : ℝ) + 1) * a n) ↔ ∀ n, a n = (n ! : ℝ) * a 0)) ∧
    (X ^ 2 * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.mk fun n => (n ! : ℝ)))
        + (3 * X - 1) * PowerSeries.derivative (PowerSeries.mk fun n => (n ! : ℝ)) + PowerSeries.mk (fun n => (n ! : ℝ)) = 0) ∧
    (∀ x : ℂ, x ≠ 0 → ¬ Tendsto (fun n : ℕ => (n ! : ℂ) * x ^ n) atTop (𝓝 0) ∧
      ¬ ∃ L, Tendsto (fun N => ∑ n ∈ Finset.range N, (n ! : ℂ) * x ^ n) atTop (𝓝 L)) ∧
    Summable (fun n : ℕ => (n ! : ℂ) * (0 : ℂ) ^ n) ∧
    (¬ ∃ b : PowerSeries ℝ, X * b = 3 * X - 1) ∧
    ¬ (∀ A B D : Polynomial ℝ, A ≠ 0 → ∀ a : ℕ → ℝ,
      (A : PowerSeries ℝ) * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.mk a))
        + (B : PowerSeries ℝ) * PowerSeries.derivative (PowerSeries.mk a) + (D : PowerSeries ℝ) * PowerSeries.mk a = 0 →
      ∃ x : ℝ, x ≠ 0 ∧ Summable (fun n => a n * x ^ n)) := by
  have iff1 : ∀ a : ℕ → ℝ, (X ^ 2 * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.mk a))
      + (3 * X - 1) * PowerSeries.derivative (PowerSeries.mk a) + PowerSeries.mk a = 0 ↔ ∀ n, a (n + 1) = ((n : ℝ) + 1) * a n) := by
    intro a
    rw [PowerSeries.ext_iff]
    refine forall_congr' (fun n => ?_)
    rw [euler_coeff, map_zero]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show ((n : ℝ) + 1) ^ 2 * a n - ((n : ℝ) + 1) * a (n + 1)
      = ((n : ℝ) + 1) * (((n : ℝ) + 1) * a n - a (n + 1)) by ring, _root_.mul_eq_zero, or_iff_right h,
      sub_eq_zero, eq_comm]
  have iff2 : ∀ a : ℕ → ℝ,
      (∀ n, a (n + 1) = ((n : ℝ) + 1) * a n) ↔ ∀ n, a n = (n ! : ℝ) * a 0 := by
    intro a
    constructor
    · intro h n
      induction n with
      | zero => simp
      | succ n ih => rw [h n, ih, Nat.factorial_succ]; push_cast; ring
    · intro h n
      rw [h (n + 1), h n, Nat.factorial_succ]; push_cast; ring
  have sol := (iff1 (fun n => (n ! : ℝ))).2 ((iff2 (fun n => (n ! : ℝ))).2 (fun n => by simp [Nat.factorial]))
  have div : ∀ x : ℂ, x ≠ 0 → ¬ Tendsto (fun n : ℕ => (n ! : ℂ) * x ^ n) atTop (𝓝 0) ∧
      ¬ ∃ L, Tendsto (fun N => ∑ n ∈ Finset.range N, (n ! : ℂ) * x ^ n) atTop (𝓝 L) := by
    intro x hx
    refine ⟨terms_not_tendsto x hx, fun ⟨L, hL⟩ => terms_not_tendsto x hx ?_⟩
    have := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    rw [sub_self] at this
    refine this.congr (fun n => ?_)
    simp only [Function.comp, Finset.sum_range_succ, add_sub_cancel_left]
  refine ⟨fun a n => ⟨by rw [euler_coeff]; ring, by ring⟩, fun a => ⟨iff1 a, iff2 a⟩, sol, div,
    ?_, ?_, fun h => ?_⟩
  · refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    rw [Finset.mem_singleton] at hn
    rw [zero_pow hn, mul_zero]
  · rintro ⟨b, hb⟩
    have := congrArg (constantCoeff (R := ℝ)) hb
    simp at this
  · obtain ⟨x, hx, hs⟩ := h (Polynomial.X ^ 2) (3 * Polynomial.X - 1) 1
      (pow_ne_zero _ Polynomial.X_ne_zero) (fun n => (n ! : ℝ)) (by
        have e3 : ((3 : Polynomial ℝ) : PowerSeries ℝ) = 3 := by
          exact map_ofNat Polynomial.coeToPowerSeries.ringHom 3
        rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X,
          Polynomial.coe_one, e3, one_mul]
        exact sol)
    refine terms_not_tendsto (x : ℂ) (by exact_mod_cast hx) ?_
    have := (Complex.continuous_ofReal.tendsto 0).comp hs.tendsto_atTop_zero
    rw [Complex.ofReal_zero] at this
    exact this.congr (fun n => by simp)

end Formal

end Arche.Lessons.Sol.L8.B84
