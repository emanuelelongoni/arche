import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! Auxiliary facts on Sylow counts, used by the certificates of batch S03: the arithmetic of the
counting theorem, the count of elements of prime order, the normal complement of a subgroup of
smallest prime order, and the normaliser of the intersection of two Sylow subgroups. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.SharedS03

open Subgroup

universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
/-- A `p`-subgroup of index prime to `p` has the full order `p ^ n`. -/
theorem full_order {p n m : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m)
    (H : Subgroup G) (hH : ∃ k, Nat.card H = p ^ k) (hi : ¬ p ∣ H.index) :
    Nat.card H = p ^ n ∧ H.index = m := by
  obtain ⟨k, hk⟩ := hH
  have h : p ^ k * H.index = p ^ n * m := by rw [← hk, H.card_mul_index, hG]
  have le1 : k ≤ n := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
    ((((Nat.Prime.coprime_iff_not_dvd hp).2 hm).pow_left k).dvd_of_dvd_mul_right ⟨_, h.symm⟩)
  have le2 : n ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
    ((((Nat.Prime.coprime_iff_not_dvd hp).2 hi).pow_left n).dvd_of_dvd_mul_right ⟨_, h⟩)
  obtain rfl : k = n := le_antisymm le1 le2
  exact ⟨hk, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) h⟩

/-- The counting theorem, in numbers. -/
theorem sylow_data {p n m : ℕ} [hp : Fact p.Prime] (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m)
    (P : Sylow p G) :
    Nat.card P = p ^ n ∧ (P : Subgroup G).index = m ∧ Nat.card (Sylow p G) ∣ m ∧
      Nat.card (Sylow p G) ≡ 1 [MOD p] := by
  obtain ⟨h1, h2⟩ := full_order hp.out hG hm (P : Subgroup G)
    (IsPGroup.iff_card.mp P.isPGroup) P.not_dvd_index
  exact ⟨h1, h2, h2 ▸ P.card_dvd_index, card_sylow_modEq_one p G⟩

/-- One Sylow subgroup only: it is normal. -/
theorem normal_of_count {p : ℕ} [Fact p.Prime] (h : Nat.card (Sylow p G) = 1) (P : Sylow p G) :
    (P : Subgroup G).Normal := by
  rw [P.card_eq_index_normalizer, index_eq_one] at h
  exact normalizer_eq_top_iff.mp h

theorem eq_one_of_lt {p n : ℕ} (hp : p.Prime) (h : n ≡ 1 [MOD p]) (hn : n < p) : n = 1 := by
  have := h
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hp.one_lt] at this

/-- Sylow subgroups of prime order `q` contain `n_q (q - 1)` elements of order `q`. -/
theorem count_elements {q : ℕ} [hq : Fact q.Prime] (h : ∀ S : Sylow q G, Nat.card S = q) :
    Nat.card (Sylow q G) * (q - 1) + Nat.card {g : G // orderOf g ≠ q} ≤ Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (Sylow q G) := Fintype.ofFinite _
  have order (S : Sylow q G) (x : S) (hx : x ≠ 1) : orderOf (x : G) = q := by
    rw [orderOf_coe]
    have : Fact (Nat.card S).Prime := ⟨(h S).symm ▸ hq.out⟩
    exact (orderOf_eq_card_of_zpowers_eq_top (zpowers_eq_top_of_prime_card rfl hx)).trans (h S)
  have span (S : Sylow q G) (x : S) (hx : x ≠ 1) : zpowers (x : G) = S := by
    refine Subgroup.eq_of_le_of_card_ge (by rw [zpowers_le]; exact x.2) ?_
    rw [Nat.card_zpowers, order S x hx]
    exact (h S).le
  let f : (Σ S : Sylow q G, {x : S // x ≠ 1}) → {g : G // orderOf g = q} :=
    fun y => ⟨(y.2.1 : G), order y.1 y.2.1 y.2.2⟩
  have inj : Function.Injective f := by
    rintro ⟨S, x, hx⟩ ⟨T, y, hy⟩ e
    have e' : (x : G) = (y : G) := congrArg Subtype.val e
    have ST : S = T := Sylow.ext (by rw [← span S x hx, ← span T y hy, e'])
    subst ST
    obtain rfl : x = y := Subtype.ext e'
    rfl
  have c1 := Nat.card_le_card_of_injective f inj
  have each (S : Sylow q G) : Nat.card {x : S // x ≠ 1} = q - 1 := by
    have e := Nat.card_congr (Equiv.sumCompl (fun x : S => x = 1))
    rw [Nat.card_sum, Nat.card_unique] at e
    have e' : 1 + Nat.card {x : S // ¬ x = 1} = q := e.trans (h S)
    change Nat.card {x : S // ¬ x = 1} = _
    omega
  rw [Nat.card_sigma, Finset.sum_congr rfl (fun S _ => each S), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at c1
  have c2 := Nat.card_congr (Equiv.sumCompl (fun g : G => orderOf g = q))
  rw [Nat.card_sum] at c2
  change _ + Nat.card {g : G // ¬ orderOf g = q} ≤ _
  omega

/-- If there are `m` Sylow `q`-subgroups in a group of order `m q`, the elements left over are too
few for two subgroups of order `m`. -/
theorem unique_by_count {q r m : ℕ} [hq : Fact q.Prime] [Fact r.Prime]
    (hG : Nat.card G = m * q) (hm : ¬ q ∣ m) (hn : Nat.card (Sylow q G) = m)
    (hr : ∀ S : Sylow r G, Nat.card S = m) : Nat.card (Sylow r G) = 1 := by
  have c := count_elements (G := G) (q := q)
    (fun S => by simpa using (sylow_data (n := 1) (m := m) (by rw [hG]; ring) hm S).1)
  have few : ({g : G | orderOf g ≠ q} : Set G).ncard ≤ m := by
    change Nat.card {g : G // orderOf g ≠ q} ≤ m
    rw [hn, hG] at c
    have : m * q = m * (q - 1) + m := by
      obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by have := hq.out.pos; omega⟩
      simp [Nat.mul_succ]
    omega
  have all (S : Sylow r G) : ((S : Subgroup G) : Set G) = {g : G | orderOf g ≠ q} := by
    refine Set.eq_of_subset_of_ncard_le (fun x hx e => hm ?_) ?_ (Set.toFinite _)
    · rw [← hr S, ← e]
      exact Subgroup.orderOf_dvd_natCard _ hx
    · exact few.trans (hr S).ge
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun S T => Sylow.ext (SetLike.coe_injective ((all S).trans (all T).symm))⟩,
    inferInstance⟩

/-- grp.sylow.order-p2q: `n_p = 1` or `n_q = 1`. -/
theorem order_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q) :
    Nat.card (Sylow p G) = 1 ∨ Nat.card (Sylow q G) = 1 := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hpq : ¬ p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  have hqp : ¬ q ∣ p ^ 2 := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)).symm
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  obtain ⟨-, -, d, c⟩ := sylow_data hG hpq P
  obtain ⟨-, -, d', c'⟩ := sylow_data (n := 1) (m := p ^ 2) (by rw [hG]; ring) hqp Q
  rcases lt_or_gt_of_ne hne with lt | gt
  · obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow hp).1 d'
    interval_cases i
    · right; simpa using e
    · right; exact eq_one_of_lt hq c' (by rw [e]; simpa using lt)
    · left
      exact unique_by_count hG hqp e (fun S => (sylow_data hG hpq S).1)
  · left
    exact eq_one_of_lt hp c ((Nat.le_of_dvd hq.pos d).trans_lt gt)

/-- grp.sylow.mersenne-order: a normal Sylow `2`-subgroup or a normal Sylow `q`-subgroup. -/
theorem mersenne {k q : ℕ} (hk : 2 ≤ k) (hq : q.Prime) (e : q + 1 = 2 ^ k)
    (hG : Nat.card G = 2 ^ k * q) :
    Nat.card (Sylow 2 G) = 1 ∨ Nat.card (Sylow q G) = 1 := by
  have := Fact.mk hq
  have four : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : ¬ 2 ∣ q := by
    have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    omega
  have hq2 : ¬ q ∣ 2 ^ k := by
    rw [← e]
    intro h
    have := (Nat.dvd_add_right (dvd_refl q)).1 h
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  obtain ⟨-, -, d, c⟩ := sylow_data (n := 1) (m := 2 ^ k) (by rw [hG]; ring) hq2 Q
  have le := Nat.le_of_dvd (by positivity) d
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' Nat.card_pos).1 c.symm
  have pos : 0 < Nat.card (Sylow q G) := Nat.card_pos
  have hj2 : j < 2 := by
    by_contra h
    have : q * 2 ≤ q * j := Nat.mul_le_mul_left q (not_lt.1 h)
    have := hq.two_le
    omega
  interval_cases j
  · right; omega
  · left
    exact unique_by_count hG hq2 (by omega) (fun S => (sylow_data hG h2 S).1)

/-- grp.sylow.index-below-p. -/
theorem index_below {p a m : ℕ} (hp : p.Prime) (h0 : 0 < m) (hm : m < p)
    (hG : Nat.card G = p ^ a * m) : Nat.card (Sylow p G) = 1 := by
  have := Fact.mk hp
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨-, -, d, c⟩ := sylow_data hG (Nat.not_dvd_of_pos_of_lt h0 hm) P
  exact eq_one_of_lt hp c ((Nat.le_of_dvd h0 d).trans_lt hm)

/-- A smallest prime divisor `p` that divides the order once: there is a normal subgroup of
order `|G| / p`. With `p = 2` this is grp.sylow.twice-odd-order. -/
theorem normal_complement {p M : ℕ} (hp : p.Prime) (hM : ¬ p ∣ M)
    (least : ∀ r : ℕ, r.Prime → r ∣ M → p ≤ r) (hG : Nat.card G = p * M) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = M := by
  have := Fact.mk hp
  have hmin : (Nat.card G).minFac = p := by
    apply le_antisymm
    · exact Nat.minFac_le_of_dvd hp.two_le (hG ▸ dvd_mul_right p M)
    · have pr : (Nat.card G).minFac.Prime := Nat.minFac_prime (fun h => by
        rw [hG] at h; exact hp.one_lt.ne' (Nat.dvd_one.1 (h ▸ dvd_mul_right p M)))
      have d := Nat.minFac_dvd (Nat.card G)
      have d' : (Nat.card G).minFac ∣ p * M := hG ▸ d
      rcases pr.dvd_mul.1 d' with d | d
      · exact ((Nat.prime_dvd_prime_iff_eq pr hp).1 d).ge
      · exact least _ pr d
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hP : Nat.card P = p := by
    simpa using (sylow_data (n := 1) (m := M) (by rw [hG]; ring) hM P).1
  have cyc : IsCyclic P := isCyclic_of_prime_card hP
  have comp := IsCyclic.isComplement' hmin (P := P) cyc
  refine ⟨(MonoidHom.transferSylow P (cyc.normalizer_le_centralizer hmin)).ker,
    inferInstance, ?_⟩
  have c := comp.card_mul_card
  rw [show Nat.card (P : Subgroup G) = p from hP, hG, mul_comm] at c
  exact Nat.eq_of_mul_eq_mul_left hp.pos c

/-- If a normal subgroup `K` has only one Sylow `r`-subgroup, that subgroup is normal in `G`. -/
theorem normal_of_normal {r n m : ℕ} [Fact r.Prime] (K : Subgroup G) [K.Normal]
    (hK : Nat.card K = r ^ n * m) (hm : ¬ r ∣ m) (one : Nat.card (Sylow r K) = 1) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = r ^ n := by
  obtain ⟨R⟩ : Nonempty (Sylow r K) := inferInstance
  have nR := normal_of_count one R
  have cR : (R : Subgroup K).Characteristic := R.characteristic_of_normal nR
  refine ⟨(R : Subgroup K).map K.subtype, inferInstance, ?_⟩
  rw [Subgroup.card_map_of_injective K.subtype_injective]
  exact (sylow_data hK hm R).1

/-- grp.sylow.order-pqr: the Sylow subgroup for the largest prime is normal. -/
theorem order_pqr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pq : p < q)
    (qr : q < r) (hG : Nat.card G = p * q * r) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = r := by
  have := Fact.mk hr
  have pdiv {s : ℕ} (hs : s.Prime) (h : s ∣ q * r) : s = q ∨ s = r :=
    ((hs.dvd_mul).1 h).imp (Nat.prime_dvd_prime_iff_eq hs hq).1 (Nat.prime_dvd_prime_iff_eq hs hr).1
  obtain ⟨K, nK, cK⟩ := normal_complement (M := q * r) hp
    (fun h => by rcases pdiv hp h with h | h <;> omega)
    (fun s hs h => by rcases pdiv hs h with h | h <;> omega) (by rw [hG, mul_assoc])
  have cK' : Nat.card K = r ^ 1 * q := by rw [cK]; ring
  obtain ⟨R, nR, cR⟩ := normal_of_normal K cK' (Nat.not_dvd_of_pos_of_lt hq.pos qr)
    (index_below hr hq.pos qr cK')
  exact ⟨R, nR, by simpa using cR⟩

/-- grp.sylow.sylow-intersection-normaliser, part 3. -/
theorem exists_intersection {p a m : ℕ} [hp : Fact p.Prime] (hG : Nat.card G = p ^ a * m)
    (hm : ¬ p ∣ m) (hn : ¬ Nat.card (Sylow p G) ≡ 1 [MOD p ^ 2]) :
    ∃ P Q : Sylow p G, P ≠ Q ∧ Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) * p = p ^ a := by
  classical
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  by_contra none
  have cP := (sylow_data hG hm P).1
  -- the orbit of Q under conjugation by P has [P : P ∩ Q] elements
  have orb (Q : Sylow p G) :
      Nat.card (MulAction.orbit P Q) * Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) = p ^ a := by
    have st : MulAction.stabilizer P Q = (Q : Subgroup G).subgroupOf P := by
      ext x
      rw [MulAction.mem_stabilizer_iff, mem_subgroupOf]
      change (x : G) • Q = Q ↔ _
      rw [Sylow.smul_eq_iff_mem_normalizer]
      have key := P.isPGroup.inf_normalizer_sylow Q
      constructor
      · intro hx
        have : (x : G) ∈ (P : Subgroup G) ⊓ normalizer (Q : Set G) := ⟨x.2, hx⟩
        rw [key] at this
        exact this.2
      · exact fun hx => le_normalizer hx
    have c1 : Nat.card (MulAction.orbit P Q) = ((Q : Subgroup G).subgroupOf P).index := by
      rw [← st, MulAction.index_stabilizer]; rfl
    have c2 : Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) =
        Nat.card ((Q : Subgroup G).subgroupOf P) := by
      rw [← inf_subgroupOf_left, Nat.card_congr (subgroupOfEquivOfLe inf_le_left).toEquiv]
    rw [c1, c2, index_mul_card]
    exact cP
  have big (Q : Sylow p G) (hQ : Q ≠ P) : p ^ 2 ∣ Nat.card (MulAction.orbit P Q) := by
    obtain ⟨i, -, e⟩ := (Nat.dvd_prime_pow hp.out).1 (Dvd.intro _ (orb Q))
    have o := orb Q
    rcases i with _ | _ | i
    · exfalso
      rw [e, pow_zero, one_mul] at o
      have : (P : Subgroup G) ⊓ Q = P := Subgroup.eq_of_le_of_card_ge inf_le_left (by
        rw [o]; exact cP.le)
      exact hQ (Sylow.ext (P.maximal_isPGroup.eq_of_ge Q.isPGroup (inf_eq_left.1 this)))
    · exact absurd ⟨P, Q, hQ.symm, by rw [e] at o; rw [← o]; ring⟩ none
    · rw [e]; exact pow_dvd_pow p (by omega)
  have fixed (Q : Sylow p G) (hQ : Q ∈ MulAction.orbit P P) : Q = P := by
    obtain ⟨x, rfl⟩ := hQ
    exact Sylow.smul_eq_iff_mem_normalizer.2 (le_normalizer x.2)
  let Ω := Quotient (MulAction.orbitRel P (Sylow p G))
  have : Fintype Ω := Fintype.ofFinite Ω
  have total : Nat.card (Sylow p G) = ∑ ω : Ω, Nat.card (MulAction.orbit P ω.out) := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (MulAction.selfEquivSigmaOrbits P (Sylow p G))
  let ω₀ : Ω := Quotient.mk _ P
  have out0 : ω₀.out = P := fixed _ (MulAction.orbitRel_apply.1 (Quotient.mk_out P))
  have one : Nat.card (MulAction.orbit P ω₀.out) = 1 := by
    rw [out0, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => Subtype.ext ((fixed _ x.2).trans (fixed _ y.2).symm)⟩,
      ⟨⟨P, MulAction.mem_orbit_self P⟩⟩⟩
  have rest : p ^ 2 ∣ ∑ ω ∈ Finset.univ.erase ω₀, Nat.card (MulAction.orbit P ω.out) :=
    Finset.dvd_sum fun ω hω => big _ fun h => (Finset.mem_erase.1 hω).1 (by
      rw [← Quotient.out_eq ω, h])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀), one] at total
  apply hn
  rw [total]
  obtain ⟨t, ht⟩ := rest
  rw [ht]
  simp [Nat.ModEq]

/-- grp.sylow.sylow-intersection-normaliser, parts 1 and 2. -/
theorem normaliser_of_intersection {p : ℕ} [hp : Fact p.Prime] (P Q : Sylow p G) (hne : P ≠ Q)
    (cPQ : Nat.card P = Nat.card Q)
    (hD : Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) * p = Nat.card P) :
    let M := normalizer (((P : Subgroup G) ⊓ Q : Subgroup G) : Set G)
    (P : Subgroup G) ≤ M ∧ (Q : Subgroup G) ≤ M ∧ p + 1 ≤ (P : Subgroup G).relIndex M ∧
      (P : Subgroup G).relIndex M ∣ (P : Subgroup G).index := by
  intro M
  have inside (S : Sylow p G) (le : (P : Subgroup G) ⊓ Q ≤ S)
      (c : Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) * p = Nat.card S) :
      (S : Subgroup G) ≤ M := by
    rw [← normal_subgroupOf_iff_le_normalizer le]
    apply normal_of_index_eq_minFac_card
    have i : (((P : Subgroup G) ⊓ Q).subgroupOf (S : Subgroup G)).index = p := by
      have := (((P : Subgroup G) ⊓ Q).subgroupOf (S : Subgroup G)).card_mul_index
      rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv] at this
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (this.trans c.symm)
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp S.isPGroup
    have k0 : k ≠ 0 := by
      rintro rfl
      have : p ∣ 1 := by rw [← pow_zero p, ← hk]; exact ⟨_, by rw [mul_comm]; exact c.symm⟩
      exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
    rw [i, show Nat.card (S : Subgroup G) = p ^ k from hk, hp.out.pow_minFac k0]
  have hP := inside P inf_le_left hD
  have hQ := inside Q inf_le_right (hD.trans cPQ)
  refine ⟨hP, hQ, ?_, ⟨M.index, (relIndex_mul_index hP).symm⟩⟩
  have d : Nat.card (Sylow p M) ∣ (P : Subgroup G).relIndex M := (P.subtype hP).card_dvd_index
  have c := card_sylow_modEq_one p M
  have two : Nat.card (Sylow p M) ≠ 1 := by
    intro h
    have := (Nat.card_eq_one_iff_unique.1 h).1
    exact hne (Sylow.subtype_injective (Subsingleton.elim (P.subtype hP) (Q.subtype hQ)))
  have pos : 0 < Nat.card (Sylow p M) := Nat.card_pos
  have ge : p + 1 ≤ Nat.card (Sylow p M) := by
    obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' Nat.card_pos).1 c.symm
    rcases j with _ | j
    · omega
    · have : p * 1 ≤ p * (j + 1) := Nat.mul_le_mul_left p (by omega)
      omega
  exact ge.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) d)

/-- The use of the intersection lemma at the orders 24, 36 and 48: no divisor of `m` other than `m`
exceeds `p`, so the intersection is normal in `G`. -/
theorem normal_intersection {p a m : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ a * m)
    (hm : ¬ p ∣ m) (hn : ¬ Nat.card (Sylow p G) ≡ 1 [MOD p ^ 2])
    (only : ∀ d, d ∣ m → p + 1 ≤ d → d = m) :
    ∃ D : Subgroup G, D.Normal ∧ Nat.card D * p = p ^ a := by
  obtain ⟨P, Q, hne, hD⟩ := exists_intersection hG hm hn
  obtain ⟨cP, iP, -⟩ := sylow_data hG hm P
  obtain ⟨cQ, -⟩ := sylow_data hG hm Q
  obtain ⟨hP, -, ge, d⟩ := normaliser_of_intersection P Q hne (cP.trans cQ.symm) (hD.trans cP.symm)
  refine ⟨(P : Subgroup G) ⊓ Q, ?_, hD⟩
  rw [iP] at d
  have full := only _ d ge
  have mul := relIndex_mul_index hP
  rw [full, iP] at mul
  have m0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero p)
  exact normalizer_eq_top_iff.mp (index_eq_one.1
    (Nat.eq_of_mul_eq_mul_left m0 (mul.trans (mul_one m).symm)))

end Arche.Lessons.Catalogue.Sylow.SharedS03
