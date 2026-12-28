import Mathlib

/-!
Worked solutions of two exercises on transitive and regular actions, and six witnesses
against false claims about permutation groups. Points are numbered from `0`, so the point
`i` of the atoms is `i - 1` here.
-/

namespace Arche.Lessons.Sol.L3.B18

open Equiv Equiv.Perm

set_option maxRecDepth 20000

/-! ### A regular subgroup and a point stabiliser -/

section Regular

universe u v

/-- (a), for any subgroup acting regularly. -/
theorem factor {G : Type u} [Group G] {X : Type v} [MulAction G X] (N : Subgroup G) (x : X)
    (hreg : ∀ y z : X, ∃! n : N, (n : G) • y = z) (g : G) :
    ∃! p : N × MulAction.stabilizer G x, g = (p.1 : G) * (p.2 : G) := by
  obtain ⟨n, hn, huniq⟩ := hreg x (g • x)
  have hh : (n : G)⁻¹ * g ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hn, inv_smul_smul]
  refine ⟨(n, ⟨_, hh⟩), (mul_inv_cancel_left (n : G) g).symm, ?_⟩
  rintro ⟨n', ⟨h', hh'⟩⟩ hg
  have hn' : n' = n := by
    apply huniq
    have hg' : g = (n' : G) * h' := hg
    rw [hg', mul_smul, MulAction.mem_stabilizer_iff.mp hh']
  subst hn'
  have : h' = (n' : G)⁻¹ * g := by
    have hg' : g = (n' : G) * h' := hg
    rw [hg', inv_mul_cancel_left]
  subst this
  rfl

/-- The double transpositions of `S₄` with the identity. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3
    ∨ g = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ a b : Perm (Fin 4),
        (a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2) →
        (b = 1 ∨ b = swap 0 1 * swap 2 3 ∨ b = swap 0 2 * swap 1 3 ∨ b = swap 0 3 * swap 1 2) →
        (a * b = 1 ∨ a * b = swap 0 1 * swap 2 3 ∨ a * b = swap 0 2 * swap 1 3
          ∨ a * b = swap 0 3 * swap 1 2) := by decide
    intro a b ha hb
    exact h a b ha hb
  inv_mem' := by
    have h : ∀ a : Perm (Fin 4),
        (a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2) →
        (a⁻¹ = 1 ∨ a⁻¹ = swap 0 1 * swap 2 3 ∨ a⁻¹ = swap 0 2 * swap 1 3
          ∨ a⁻¹ = swap 0 3 * swap 1 2) := by decide
    intro a ha
    exact h a ha

instance : DecidablePred (· ∈ V) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3
    ∨ g = swap 0 3 * swap 1 2))

/-- x.grp.actions.transitive-and-regular.16.solution -/
theorem regular_subgroup_and_stabiliser :
    (∀ (G : Type u) [Group G] (X : Type v) [MulAction G X] [MulAction.IsPretransitive G X]
      (N : Subgroup G) (x : X), (∀ y z : X, ∃! n : N, (n : G) • y = z) →
      (∀ g : G, ∃! p : N × MulAction.stabilizer G x, g = (p.1 : G) * (p.2 : G)) ∧
      N ⊓ MulAction.stabilizer G x = ⊥ ∧
      (N.Normal → ∀ h ∈ MulAction.stabilizer G x, ∀ n ∈ N,
        h * n * h⁻¹ ∈ N ∧ (h * n * h⁻¹) • x = h • (n • x))) ∧
    V.Normal ∧ Nat.card V = 4 ∧
    (∀ y z : Fin 4, ∃! n : V, (n : Perm (Fin 4)) • y = z) ∧
    ((1 : Perm (Fin 4)) 3 = 3 ∧ (swap 0 3 * swap 1 2 : Perm (Fin 4)) 3 = 0 ∧
      (swap 0 2 * swap 1 3 : Perm (Fin 4)) 3 = 1 ∧ (swap 0 1 * swap 2 3 : Perm (Fin 4)) 3 = 2) ∧
    Nat.card (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)) = 6 ∧
    Nat.card (Perm (Fin 4)) = 4 * 6 ∧
    (∀ g : Perm (Fin 4), ∃! p : V × MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4),
      g = (p.1 : Perm (Fin 4)) * (p.2 : Perm (Fin 4))) ∧
    (∀ h : Perm (Fin 4), h 3 = 3 → ∀ n ∈ V, h * n * h⁻¹ ∈ V ∧ (h * n * h⁻¹) 3 = h (n 3)) ∧
    swap (0 : Fin 4) 1 * (swap 0 3 * swap 1 2) * (swap 0 1)⁻¹ = swap 0 2 * swap 1 3 := by
  have hnormal : V.Normal := by
    constructor
    have h : ∀ n g : Perm (Fin 4), n ∈ V → g * n * g⁻¹ ∈ V := by decide
    exact fun n hn g => h n g hn
  have hregV : ∀ y z : Fin 4, ∃! n : V, (n : Perm (Fin 4)) • y = z := by
    unfold ExistsUnique
    decide
  refine ⟨?_, hnormal, ?_, hregV, by decide, ?_, ?_, fun g => factor V 3 hregV g, ?_, by decide⟩
  · intro G _ X _ _ N x hreg
    refine ⟨factor N x hreg, ?_, ?_⟩
    · rw [eq_bot_iff]
      intro g hg
      obtain ⟨n, _, huniq⟩ := hreg x x
      have h1 : (⟨g, hg.1⟩ : N) = n := huniq _ (MulAction.mem_stabilizer_iff.mp hg.2)
      have h2 : (1 : N) = n := huniq _ (one_smul G x)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (h1.trans h2.symm))
    · intro hN h hh n hn
      refine ⟨hN.conj_mem n hn h, ?_⟩
      have : h⁻¹ • x = x := MulAction.mem_stabilizer_iff.mp (inv_mem hh)
      rw [mul_smul, mul_smul, this]
  · rw [Nat.card_eq_fintype_card]; decide
  · have h : Fintype.card {g : Perm (Fin 4) // g 3 = 3} = 6 := by decide
    rw [← h, ← Nat.card_eq_fintype_card]
    rfl
  · rw [Nat.card_eq_fintype_card]; decide
  · intro h hh n hn
    refine ⟨hnormal.conj_mem n hn h, ?_⟩
    have : h⁻¹ 3 = 3 := Perm.inv_eq_iff_eq.mpr hh.symm
    rw [Perm.mul_apply, Perm.mul_apply, this]

end Regular

/-! ### Actions without fixed points of a group of order `pq` -/

section Orbits

/-- `n` is `a p + b q`. -/
def Rep (p q n : ℕ) : Prop := ∃ a b : ℕ, n = a * p + b * q

/-- `G` acts on `n` points with no fixed point. -/
def Free (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∃ _ : MulAction G (Fin n), ∀ x : Fin n, ∃ g : G, g • x ≠ x

lemma rep_sum {ι : Type*} (p q : ℕ) (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, Rep p q (f i)) :
    Rep p q (∑ i ∈ s, f i) := by
  refine Finset.sum_induction f (Rep p q) ?_ ⟨0, 0, by simp⟩ h
  rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
  exact ⟨a + c, b + d, by ring⟩

lemma necessary {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G = p * q) (h : Free G n) : Rep p q n := by
  classical
  obtain ⟨act, hfree⟩ := h
  let := act
  have := Fintype.ofFinite G
  have e := MulAction.selfEquivSigmaOrbits G (Fin n)
  have hn : n = ∑ ω : MulAction.orbitRel.Quotient G (Fin n),
      Nat.card (MulAction.orbit G ω.out) := by
    rw [← Nat.card_sigma, ← Nat.card_congr e, Nat.card_fin]
  rw [hn]
  refine rep_sum p q _ _ (fun ω _ => ?_)
  have hcard : Nat.card (MulAction.orbit G ω.out) = (MulAction.stabilizer G ω.out).index := by
    rw [MulAction.index_stabilizer, Nat.card_coe_set_eq]
  have hdvd : Nat.card (MulAction.orbit G ω.out) ∣ p * q := by
    rw [hcard, ← hG]; exact Subgroup.index_dvd_card _
  have hne : Nat.card (MulAction.orbit G ω.out) ≠ 1 := by
    intro h1
    obtain ⟨g, hg⟩ := hfree ω.out
    apply hg
    have htop : MulAction.stabilizer G ω.out = ⊤ := Subgroup.index_eq_one.mp (hcard ▸ h1)
    have : g ∈ MulAction.stabilizer G ω.out := htop ▸ Subgroup.mem_top g
    exact this
  obtain ⟨d, e', hd, he, hde⟩ := Nat.dvd_mul.mp hdvd
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1 <;>
    rcases (Nat.dvd_prime hq).mp he with h2 | h2
  · rw [h1, h2] at hde; exact absurd hde.symm hne
  · rw [h1, h2, one_mul] at hde; exact ⟨0, 1, by omega⟩
  · rw [h1, h2, mul_one] at hde; exact ⟨1, 0, by omega⟩
  · rw [h1, h2] at hde; exact ⟨q, 0, by rw [← hde]; ring⟩

lemma coset_moves {G : Type*} [Group G] (H : Subgroup G) (h : H.index ≠ 1) (x : G ⧸ H) :
    ∃ g : G, g • x ≠ x := by
  by_contra hc
  push Not at hc
  apply h
  rw [Subgroup.index_eq_one, eq_top_iff]
  intro g _
  have h1 : ∀ y : G ⧸ H, y = x := by
    intro y
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G x y
    rw [← hk, hc]
  have : g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by rw [h1 (g • _), h1 ((1 : G) : G ⧸ H)]
  have h2 : g ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H) := this
  rwa [MulAction.stabilizer_quotient] at h2

lemma sufficient {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G = p * q) (n : ℕ) (h : Rep p q n) : Free G n := by
  classical
  have := Fact.mk hp
  have := Fact.mk hq
  obtain ⟨a, b, hn⟩ := h
  have key : ∀ r s : ℕ, r.Prime → s ≠ 1 → Nat.card G = s * r → (∃ g : G, orderOf g = r) →
      ∃ H : Subgroup G, H.index = s := by
    rintro r s hr _ hc ⟨g, hg⟩
    refine ⟨Subgroup.zpowers g, ?_⟩
    have h1 := (Subgroup.zpowers g).card_mul_index
    rw [Nat.card_zpowers, hg, hc, mul_comm s r] at h1
    exact Nat.eq_of_mul_eq_mul_left hr.pos h1
  obtain ⟨Q, hQ⟩ := key q p hq hp.ne_one hG
    (exists_prime_orderOf_dvd_card' q (hG ▸ dvd_mul_left q p))
  obtain ⟨P, hP⟩ := key p q hp hq.ne_one (hG.trans (mul_comm _ _))
    (exists_prime_orderOf_dvd_card' p (hG ▸ dvd_mul_right p q))
  let S := (Fin a × (G ⧸ Q)) ⊕ (Fin b × (G ⧸ P))
  have hS : Nat.card S = n := by
    have hQ' : Nat.card (G ⧸ Q) = p := hQ
    have hP' : Nat.card (G ⧸ P) = q := hP
    simp only [S, Nat.card_sum, Nat.card_prod, Nat.card_fin, hQ', hP', hn]
  have e : S ≃ Fin n := (Finite.equivFin S).trans (finCongr hS)
  let f : G → S → S := fun g => Sum.map (Prod.map id (g • ·)) (Prod.map id (g • ·))
  have f1 : ∀ x, f 1 x = x := by
    rintro (⟨i, c⟩ | ⟨i, c⟩) <;> simp [f, Prod.map]
  have fm : ∀ g h x, f (g * h) x = f g (f h x) := by
    rintro g h (⟨i, c⟩ | ⟨i, c⟩) <;> simp [f, Prod.map, mul_smul]
  have o1 : ∀ x : Fin n, e (f 1 (e.symm x)) = x := fun x => by rw [f1, e.apply_symm_apply]
  have om : ∀ (g h : G) (x : Fin n),
      e (f (g * h) (e.symm x)) = e (f g (e.symm (e (f h (e.symm x))))) := fun g h x => by
    rw [e.symm_apply_apply, fm]
  refine ⟨{ smul := fun g x => e (f g (e.symm x)), one_smul := o1, mul_smul := om }, fun x => ?_⟩
  have : ∀ y : S, ∃ g : G, f g y ≠ y := by
    rintro (⟨i, c⟩ | ⟨i, c⟩)
    · obtain ⟨g, hg⟩ := coset_moves Q (hQ ▸ hp.ne_one) c
      exact ⟨g, fun h => hg (congrArg Prod.snd (Sum.inl.inj h))⟩
    · obtain ⟨g, hg⟩ := coset_moves P (hP ▸ hq.ne_one) c
      exact ⟨g, fun h => hg (congrArg Prod.snd (Sum.inr.inj h))⟩
  obtain ⟨g, hg⟩ := this (e.symm x)
  refine ⟨g, fun h => hg ?_⟩
  have h' : e (f g (e.symm x)) = x := h
  exact e.injective (h'.trans (e.apply_symm_apply x).symm)

/-- Write `n ≡ a p` modulo `q` with `a < q`. -/
lemma residue {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (n : ℕ) :
    ∃ a : ℕ, a < q ∧ (q : ℤ) ∣ (n : ℤ) - a * p := by
  have := Fact.mk hq
  have hp0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd hp.pos h
    omega
  refine ⟨((n : ZMod q) * (p : ZMod q)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hp0, sub_self]

lemma not_rep_frob {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ¬ Rep p q (p * q - p - q) := by
  have hco : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  have h := (frobeniusNumber_pair hco hp.one_lt hq.one_lt).1
  rintro ⟨a, b, hab⟩
  apply h
  rw [AddSubmonoid.mem_closure_pair]
  exact ⟨a, b, by simpa using hab.symm⟩

lemma rep_above {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (n : ℕ)
    (hn : p * q - p - q < n) : Rep p q n := by
  have hco : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  have h := (frobeniusNumber_pair hco hp.one_lt hq.one_lt).2
  have : n ∈ AddSubmonoid.closure ({p, q} : Set ℕ) := by
    by_contra hc
    exact absurd (h hc) (by omega)
  rw [AddSubmonoid.mem_closure_pair] at this
  obtain ⟨a, b, hab⟩ := this
  exact ⟨a, b, by simpa using hab.symm⟩

lemma frob_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    p * q - p - q + 1 = (p - 1) * (q - 1) := by
  have h2 := hp.two_le
  have h3 : 2 * q ≤ p * q := Nat.mul_le_mul_right q h2
  have h4 : (p - 1) * (q - 1) + p + q = p * q + 1 := by
    obtain ⟨c, rfl⟩ : ∃ c, p = c + 1 := ⟨p - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

lemma symmetric {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (n : ℕ)
    (hn : n ≤ p * q - p - q) : Rep p q n ↔ ¬ Rep p q (p * q - p - q - n) := by
  constructor
  · rintro ⟨a, b, h1⟩ ⟨c, d, h2⟩
    exact not_rep_frob hp hq hpq
      ⟨a + c, b + d, by rw [add_mul, add_mul]; omega⟩
  · intro h
    by_contra hc
    apply h
    obtain ⟨a, ha, k, hk⟩ := residue hp hq hpq n
    have hk0 : k < 0 := by
      by_contra hk0
      push Not at hk0
      apply hc
      refine ⟨a, k.toNat, ?_⟩
      have : ((n : ℕ) : ℤ) = ((a * p + k.toNat * q : ℕ) : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg hk0]
        linear_combination hk
      exact_mod_cast this
    refine ⟨q - 1 - a, (-k - 1).toNat, ?_⟩
    have h2 := frob_eq hp hq hpq
    have h3 := hp.two_le
    have hF : ((p * q - p - q : ℕ) : ℤ) = p * q - p - q := by
      have h4 : p + q ≤ p * q := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q h3
        omega
      rw [Nat.sub_sub, Nat.cast_sub h4]; push_cast; ring
    have : ((p * q - p - q - n : ℕ) : ℤ)
        = (((q - 1 - a) * p + (-k - 1).toNat * q : ℕ) : ℤ) := by
      rw [Nat.cast_sub hn, hF]
      push_cast [Nat.cast_sub (show a ≤ q - 1 by omega), Nat.cast_sub (show 1 ≤ q by omega)]
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -k - 1)]
      linear_combination -hk
    exact_mod_cast this

lemma count {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    {n : ℕ | 0 < n ∧ ¬ Rep p q n}.ncard = (p - 1) * (q - 1) / 2 := by
  classical
  set F := p * q - p - q with hF
  set A := (Finset.range (F + 1)).filter (fun n => ¬ Rep p q n) with hA
  set B := (Finset.range (F + 1)).filter (fun n => Rep p q n) with hB
  have hset : {n : ℕ | 0 < n ∧ ¬ Rep p q n} = (A : Set ℕ) := by
    ext n
    simp only [hA, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨?_, h⟩
      by_contra hc
      exact h (rep_above hp hq hpq n (by omega))
    · rintro ⟨_, h⟩
      refine ⟨Nat.pos_of_ne_zero ?_, h⟩
      rintro rfl
      exact h ⟨0, 0, by simp⟩
  have hAB : A.card = B.card := by
    refine Finset.card_bij' (fun n _ => F - n) (fun n _ => F - n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [hA, hB, Finset.mem_filter, Finset.mem_range] at hn ⊢
      refine ⟨by omega, ?_⟩
      by_contra hc
      exact hn.2 ((symmetric hp hq hpq n (by omega)).mpr hc)
    · intro n hn
      simp only [hA, hB, Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨by omega, (symmetric hp hq hpq n (by omega)).mp hn.2⟩
    · intro n hn
      simp only [hA, Finset.mem_filter, Finset.mem_range] at hn
      omega
    · intro n hn
      simp only [hB, Finset.mem_filter, Finset.mem_range] at hn
      omega
  have hsum : B.card + A.card = F + 1 := by
    rw [hA, hB, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have h2 := frob_eq hp hq hpq
  rw [hset, Set.ncard_coe_finset]
  omega

/-- x.grp.actions.transitive-and-regular.17.solution -/
theorem fixed_point_free_actions_of_order_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = p * q →
      ∀ n : ℕ, 0 < n → (Free G n ↔ Rep p q n)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = p * q →
      ¬ Free G (p * q - p - q) ∧ ∀ n, p * q - p - q < n → Free G n) ∧
    {n : ℕ | 0 < n ∧ ¬ Rep p q n}.ncard = (p - 1) * (q - 1) / 2 ∧
    (3 * 5 - 3 - 5 = 7 ∧ 5 * 7 - 5 - 7 = 23 ∧ 5 * 11 - 5 - 11 = 39) ∧
    ((3 - 1) * (5 - 1) / 2 = 4 ∧ (5 - 1) * (7 - 1) / 2 = 12 ∧ (5 - 1) * (11 - 1) / 2 = 20) := by
  refine ⟨?_, ?_, count hp hq hpq, by decide, by decide⟩
  · intro G _ _ hG n _
    exact ⟨necessary hp hq G hG, sufficient hp hq G hG n⟩
  · intro G _ _ hG
    exact ⟨fun h => not_rep_frob hp hq hpq (necessary hp hq G hG h),
      fun n hn => sufficient hp hq G hG n (rep_above hp hq hpq n hn)⟩

end Orbits

/-! ### Witnesses -/

/-- grp.permutations.false-3-cycles-conjugate-in-every-an.witness -/
theorem three_cycles_not_conjugate :
    let x : Perm (Fin 3) := swap 0 2 * swap 0 1
    let y : Perm (Fin 3) := swap 0 1 * swap 0 2
    let u : Perm (Fin 4) := swap 0 2 * swap 0 1
    let w : Perm (Fin 4) := swap 0 1 * swap 0 2
    (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 0 ∧ y 0 = 2 ∧ y 2 = 1 ∧ y 1 = 0) ∧
    (u 0 = 1 ∧ u 1 = 2 ∧ u 2 = 0 ∧ u 3 = 3 ∧ w 0 = 2 ∧ w 2 = 1 ∧ w 1 = 0 ∧ w 3 = 3) ∧
    x.IsThreeCycle ∧ y.IsThreeCycle ∧ u.IsThreeCycle ∧ w.IsThreeCycle ∧
    (∀ σ ∈ alternatingGroup (Fin 3), σ * x * σ⁻¹ = x) ∧
    (∀ σ : Perm (Fin 4), σ * u * σ⁻¹ = w ↔ σ = swap 1 2 ∨ σ = swap 0 2 ∨ σ = swap 0 1) ∧
    (∀ σ : Perm (Fin 3), σ * x * σ⁻¹ = y → sign σ = -1) ∧
    (∀ σ : Perm (Fin 4), σ * u * σ⁻¹ = w → sign σ = -1) ∧
    (∀ σ : Perm (Fin 3), σ * x = x * σ ↔ σ = 1 ∨ σ = x ∨ σ = y) ∧
    (∀ σ : Perm (Fin 4), σ * u = u * σ ↔ σ = 1 ∨ σ = u ∨ σ = w) ∧
    ¬ (∀ n ≥ 3, ∀ a b : alternatingGroup (Fin n), (a : Perm (Fin n)).IsThreeCycle →
      (b : Perm (Fin n)).IsThreeCycle → IsConj a b) := by
  intro x y u w
  have hx : x.IsThreeCycle := isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hy : y.IsThreeCycle := isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hu : u.IsThreeCycle := isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hw : w.IsThreeCycle := isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have h3 : ∀ σ : Perm (Fin 3), σ * x * σ⁻¹ = y → sign σ = -1 := by
    simp only [x, y]; decide
  have h4 : ∀ σ : Perm (Fin 4), σ * u * σ⁻¹ = w → sign σ = -1 := by
    simp only [u, w]; decide
  refine ⟨by decide, by decide, hx, hy, hu, hw, ?_, by simp only [u, w]; decide, h3, h4,
    by simp only [x, y]; decide, by simp only [u, w]; decide, ?_⟩
  · have : ∀ σ : Perm (Fin 3), sign σ = 1 → σ * x * σ⁻¹ = x := by simp only [x]; decide
    exact fun σ hσ => this σ (mem_alternatingGroup.mp hσ)
  · intro h
    have hxa : x ∈ alternatingGroup (Fin 3) := hx.mem_alternatingGroup
    have hya : y ∈ alternatingGroup (Fin 3) := hy.mem_alternatingGroup
    obtain ⟨c, hc⟩ := isConj_iff.mp (h 3 le_rfl ⟨x, hxa⟩ ⟨y, hya⟩ hx hy)
    have hc' : (c : Perm (Fin 3)) * x * (c : Perm (Fin 3))⁻¹ = y := congrArg Subtype.val hc
    have := h3 _ hc'
    rw [mem_alternatingGroup.mp c.2] at this
    exact absurd this (by decide)

/-- grp.permutations.false-5-cycle-conjugate-to-all-powers.witness -/
theorem five_cycle_not_conjugate_to_square :
    let x : Perm (Fin 5) := finRotate 5
    let s : Perm (Fin 5) := swap 1 3 * swap 1 4 * swap 1 2
    (∀ i, x i = i + 1) ∧ x.cycleType = {5} ∧ x ^ 2 ≠ 1 ∧
    (s 0 = 0 ∧ s 1 = 2 ∧ s 2 = 4 ∧ s 4 = 3 ∧ s 3 = 1) ∧
    s * x * s⁻¹ = x ^ 2 ∧ sign s = -1 ∧
    (∀ σ : Perm (Fin 5), σ * x = x * σ ↔ σ ∈ Subgroup.zpowers x) ∧
    (∀ σ ∈ Subgroup.zpowers x, sign σ = 1) ∧
    (∀ σ : Perm (Fin 5), σ * x * σ⁻¹ = x ^ 2 → sign σ = -1) ∧
    ¬ (∀ a : alternatingGroup (Fin 5), (a : Perm (Fin 5)).cycleType = {5} →
      ∀ k : ℕ, a ^ k ≠ 1 → IsConj a (a ^ k)) := by
  intro x s
  have hrot : ∀ i : Fin 5, x i = i + 1 := fun i => finRotate_apply i
  have hct : x.cycleType = {5} := by
    have h1 : x.IsCycle := isCycle_finRotate
    have h2 : x.supportFinset = Finset.univ := supportFinset_finRotate
    rw [h1.cycleType, h2]; rfl
  have hsign : sign x = 1 := by simp only [x]; decide
  have hz : ∀ σ ∈ Subgroup.zpowers x, sign σ = 1 := by
    rintro σ ⟨k, rfl⟩
    simp only [map_zpow, hsign, one_zpow]
  have hcent : ∀ σ : Perm (Fin 5), σ * x = x * σ →
      σ = 1 ∨ σ = x ∨ σ = x ^ 2 ∨ σ = x ^ 3 ∨ σ = x ^ 4 := by
    simp only [x]; decide
  have hodd : ∀ σ : Perm (Fin 5), σ * x * σ⁻¹ = x ^ 2 → sign σ = -1 := by
    simp only [x]; decide
  have hne : x ^ 2 ≠ 1 := by simp only [x]; decide
  refine ⟨hrot, hct, hne, by decide, by simp only [x, s]; decide, by decide, ?_, hz, hodd, ?_⟩
  · intro σ
    constructor
    · intro h
      have hm : ∀ k : ℕ, x ^ k ∈ Subgroup.zpowers x :=
        fun k => pow_mem (Subgroup.mem_zpowers x) k
      rcases hcent σ h with rfl | h | h | h | h
      · exact one_mem _
      · rw [h]; exact Subgroup.mem_zpowers x
      · rw [h]; exact hm 2
      · rw [h]; exact hm 3
      · rw [h]; exact hm 4
    · rintro ⟨k, rfl⟩
      exact ((Commute.refl x).zpow_left k).eq
  · intro h
    have hxa : x ∈ alternatingGroup (Fin 5) := mem_alternatingGroup.mpr hsign
    have hk : (⟨x, hxa⟩ : alternatingGroup (Fin 5)) ^ 2 ≠ 1 :=
      fun hh => hne (congrArg Subtype.val hh)
    obtain ⟨c, hc⟩ := isConj_iff.mp (h ⟨x, hxa⟩ hct 2 hk)
    have hc' : (c : Perm (Fin 5)) * x * (c : Perm (Fin 5))⁻¹ = x ^ 2 := congrArg Subtype.val hc
    have := hodd _ hc'
    rw [mem_alternatingGroup.mp c.2] at this
    exact absurd this (by decide)

section AltFive

local notation "A5" => alternatingGroup (Fin 5)

lemma no_small_index (H : Subgroup A5) (h1 : H.index ≠ 1) (h4 : H.index ≤ 4) : False := by
  have hsimple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have h60 : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have hker : (MulAction.toPermHom A5 (A5 ⧸ H)).ker = H.normalCore := H.normalCore_eq_ker.symm
  rcases H.normalCore_normal.eq_bot_or_eq_top with h | h
  · have hinj : Function.Injective (MulAction.toPermHom A5 (A5 ⧸ H)) := by
      rw [← MonoidHom.ker_eq_bot_iff, hker, h]
    have hle := Nat.card_le_card_of_injective _ hinj
    have hq : Nat.card (A5 ⧸ H) = H.index := rfl
    rw [Nat.card_perm, hq, h60] at hle
    have := Nat.factorial_le h4
    have h24 : Nat.factorial 4 = 24 := rfl
    omega
  · apply h1
    rw [Subgroup.index_eq_one, eq_top_iff, ← h]
    exact H.normalCore_le

/-- A subgroup of `A5` listed by its elements. -/
lemma of_list (l : List (Perm (Fin 5))) (d : ℕ)
    (hn : l.Nodup) (hl : l.length = d) (h1 : (1 : Perm (Fin 5)) ∈ l) (hs : ∀ a ∈ l, sign a = 1)
    (hm : ∀ a ∈ l, ∀ b ∈ l, a * b ∈ l) (hi : ∀ a ∈ l, a⁻¹ ∈ l) :
    ∃ H : Subgroup A5, Nat.card H = d := by
  let K : Subgroup (Perm (Fin 5)) :=
    { carrier := {g | g ∈ l}
      one_mem' := h1
      mul_mem' := fun ha hb => hm _ ha _ hb
      inv_mem' := fun ha => hi _ ha }
  have hK : K ≤ A5 := fun g hg => mem_alternatingGroup.mpr (hs g hg)
  refine ⟨K.subgroupOf A5, ?_⟩
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK).toEquiv]
  have : (K : Set (Perm (Fin 5))) = (l.toFinset : Set (Perm (Fin 5))) := by
    ext g; simp [K]
  change Nat.card (K : Set (Perm (Fin 5))) = d
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn, hl]

/-- grp.permutations.false-a5-has-a-subgroup-of-order-30.witness -/
theorem a5_subgroup_orders :
    (¬ ∃ H : Subgroup A5, Nat.card H = 30) ∧
    (¬ ∃ H : Subgroup A5, Nat.card H = 15) ∧
    (¬ ∃ H : Subgroup A5, Nat.card H = 20) ∧
    {d : ℕ | ∃ H : Subgroup A5, Nat.card H = d} = {1, 2, 3, 4, 5, 6, 10, 12, 60} ∧
    ¬ (∀ d : ℕ, d ∣ 60 → ∃ H : Subgroup A5, Nat.card H = d) := by
  have h60 : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have big : ∀ d : ℕ, d = 15 ∨ d = 20 ∨ d = 30 → ¬ ∃ H : Subgroup A5, Nat.card H = d := by
    rintro d hd ⟨H, hH⟩
    have h := H.card_mul_index
    rw [hH, h60] at h
    refine no_small_index H ?_ ?_ <;> rcases hd with rfl | rfl | rfl <;> omega
  refine ⟨big 30 (by simp), big 15 (by simp), big 20 (by simp), ?_,
    fun h => big 30 (by simp) (h 30 (by norm_num))⟩
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨H, hH⟩
    have hdvd : d ∣ 60 := by
      rw [← hH, ← h60]; exact H.card_subgroup_dvd_card
    have hmem : d ∈ Nat.divisors 60 := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
    have hdiv : Nat.divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} := by decide
    rw [hdiv] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have h15 : d ≠ 15 := fun h => big d (Or.inl h) ⟨H, hH⟩
    have h20 : d ≠ 20 := fun h => big d (Or.inr (Or.inl h)) ⟨H, hH⟩
    have h30 : d ≠ 30 := fun h => big d (Or.inr (Or.inr h)) ⟨H, hH⟩
    omega
  · let c : Perm (Fin 5) := swap 0 2 * swap 0 1
    let r : Perm (Fin 5) := finRotate 5
    let f : Perm (Fin 5) := swap 1 4 * swap 2 3
    let t : Perm (Fin 5) := swap 0 1 * swap 3 4
    let a : Perm (Fin 5) := swap 0 1 * swap 2 3
    let b : Perm (Fin 5) := swap 0 2 * swap 1 3
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact of_list [1] 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact of_list [1, a] 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact of_list [1, c, c ^ 2] 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact of_list [1, a, b, a * b] 4
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact of_list [1, r, r ^ 2, r ^ 3, r ^ 4] 5
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact of_list [1, c, c ^ 2, t, c * t, c ^ 2 * t] 6
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact of_list [1, r, r ^ 2, r ^ 3, r ^ 4, f, r * f, r ^ 2 * f, r ^ 3 * f, r ^ 4 * f] 10
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact of_list [1, a, b, a * b, c, c * a, c * b, c * (a * b),
        c ^ 2, c ^ 2 * a, c ^ 2 * b, c ^ 2 * (a * b)] 12
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact ⟨⊤, by rw [Subgroup.card_top, h60]⟩

end AltFive

/-- grp.permutations.false-alternating-odd-subgroup-contains-a-transposition.witness -/
theorem odd_subgroup_without_transposition :
    let x : Perm (Fin 4) := finRotate 4
    let H : Subgroup (Perm (Fin 4)) := Subgroup.zpowers x
    (∀ i, x i = i + 1) ∧
    (H : Set (Perm (Fin 4))) = {1, x, x ^ 2, x ^ 3} ∧ [1, x, x ^ 2, x ^ 3].Nodup ∧
    x ^ 2 = swap 0 2 * swap 1 3 ∧ x ^ 3 = x⁻¹ ∧
    (sign (1 : Perm (Fin 4)) = 1 ∧ sign x = -1 ∧ sign (x ^ 2) = 1 ∧ sign (x ^ 3) = -1) ∧
    ¬ H ≤ alternatingGroup (Fin 4) ∧ (∀ g ∈ H, ¬ g.IsSwap) ∧
    (∀ h ∈ H, sign h = -1 → ∀ g, (g ∈ H ∧ sign g = -1) ↔
      ∃ k ∈ H ⊓ alternatingGroup (Fin 4), g = h * k) ∧
    ¬ (∀ (n : ℕ) (K : Subgroup (Perm (Fin n))), ¬ K ≤ alternatingGroup (Fin n) →
      ∃ g ∈ K, g.IsSwap) := by
  intro x H
  have hrot : ∀ i : Fin 4, x i = i + 1 := fun i => finRotate_apply i
  have hx4 : x ^ 4 = 1 := by simp only [x]; decide
  have hmem : ∀ g ∈ H, g = 1 ∨ g = x ∨ g = x ^ 2 ∨ g = x ^ 3 := by
    intro g hg
    have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
    obtain ⟨k, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.mpr hg
    have : x ^ k = x ^ (k % 4) := pow_eq_pow_mod k hx4
    have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    change x ^ k = 1 ∨ x ^ k = x ∨ x ^ k = x ^ 2 ∨ x ^ k = x ^ 3
    rw [this]
    interval_cases (k % 4) <;> simp
  have hsw : ∀ g ∈ H, ¬ g.IsSwap := by
    have h : ∀ g : Perm (Fin 4), g = 1 ∨ g = finRotate 4 ∨ g = finRotate 4 ^ 2 ∨
        g = finRotate 4 ^ 3 → ¬ ∃ a b : Fin 4, a ≠ b ∧ g = swap a b := by decide
    exact fun g hg => h g (hmem g hg)
  have hsx : sign x = -1 := by simp only [x]; decide
  have hnot : ¬ H ≤ alternatingGroup (Fin 4) := by
    intro h
    have := mem_alternatingGroup.mp (h (Subgroup.mem_zpowers x))
    rw [hsx] at this
    exact absurd this (by decide)
  refine ⟨hrot, ?_, by simp only [x]; decide, by simp only [x]; decide,
    by simp only [x]; decide, by simp only [x]; decide, hnot, hsw, ?_, ?_⟩
  · ext g
    constructor
    · exact hmem g
    · have hm : ∀ k : ℕ, x ^ k ∈ H := fun k => pow_mem (Subgroup.mem_zpowers x) k
      rintro (h | h | h | h)
      · rw [h]; exact one_mem H
      · rw [h]; exact Subgroup.mem_zpowers x
      · rw [h]; exact hm 2
      · rw [h]; exact hm 3
  · intro h hh hs g
    constructor
    · rintro ⟨hg, hsg⟩
      refine ⟨h⁻¹ * g, ⟨H.mul_mem (H.inv_mem hh) hg, ?_⟩, (mul_inv_cancel_left h g).symm⟩
      apply mem_alternatingGroup.mpr
      rw [map_mul, map_inv, hs, hsg]
      decide
    · rintro ⟨k, hk, rfl⟩
      refine ⟨H.mul_mem hh hk.1, ?_⟩
      rw [map_mul, hs, mem_alternatingGroup.mp hk.2, mul_one]
  · intro h
    obtain ⟨g, hg, hs⟩ := h 4 H hnot
    exact hsw g hg hs

/-- grp.permutations.false-any-n-minus-one-transpositions.witness -/
theorem three_transpositions_do_not_generate :
    let T : Set (Perm (Fin 4)) := {swap 0 1, swap 0 2, swap 1 2}
    T.ncard = 3 ∧ (∀ s ∈ T, s.IsSwap ∧ s 3 = 3) ∧
    (∀ g ∈ Subgroup.closure T, g 3 = 3) ∧
    Nat.card (Subgroup.closure T) = 6 ∧ Subgroup.closure T ≠ ⊤ ∧
    (∀ s : Perm (Fin 2), s.IsSwap → Subgroup.closure {s} = ⊤) ∧
    (∀ s t : Perm (Fin 3), s.IsSwap → t.IsSwap → s ≠ t → Subgroup.closure {s, t} = ⊤) ∧
    ¬ (∀ (n : ℕ) (S : Finset (Perm (Fin n))), (∀ s ∈ S, s.IsSwap) → S.card = n - 1 →
      Subgroup.closure (S : Set (Perm (Fin n))) = ⊤) := by
  intro T
  have hT : ∀ s ∈ T, s.IsSwap ∧ s 3 = 3 := by
    rintro s (rfl | rfl | rfl)
    · exact ⟨⟨0, 1, by decide, rfl⟩, by decide⟩
    · exact ⟨⟨0, 2, by decide, rfl⟩, by decide⟩
    · exact ⟨⟨1, 2, by decide, rfl⟩, by decide⟩
  have hfix : Subgroup.closure T ≤ MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4) :=
    (Subgroup.closure_le _).mpr fun s hs => (hT s hs).2
  have heq : Subgroup.closure T = MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4) := by
    refine le_antisymm hfix fun g hg => ?_
    have h : ∀ g : Perm (Fin 4), g 3 = 3 → g = 1 ∨ g = swap 0 1 ∨ g = swap 0 2 ∨ g = swap 1 2 ∨
        g = swap 0 1 * swap 0 2 ∨ g = swap 0 2 * swap 0 1 := by decide
    have h1 : swap (0 : Fin 4) 1 ∈ Subgroup.closure T := Subgroup.subset_closure (Or.inl rfl)
    have h2 : swap (0 : Fin 4) 2 ∈ Subgroup.closure T :=
      Subgroup.subset_closure (Or.inr (Or.inl rfl))
    have h3 : swap (1 : Fin 4) 2 ∈ Subgroup.closure T :=
      Subgroup.subset_closure (Or.inr (Or.inr rfl))
    rcases h g hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact h1
    · exact h2
    · exact h3
    · exact mul_mem h1 h2
    · exact mul_mem h2 h1
  have hne : Subgroup.closure T ≠ ⊤ := by
    intro h
    have : swap (0 : Fin 4) 3 ∈ Subgroup.closure T := h ▸ Subgroup.mem_top _
    have := hfix this
    exact absurd this (show ¬ (swap (0 : Fin 4) 3) 3 = 3 by decide)
  have h3 : T = (({swap 0 1, swap 0 2, swap 1 2} : Finset (Perm (Fin 4))) :
      Set (Perm (Fin 4))) := by
    simp [T]
  have hcard : ({swap 0 1, swap 0 2, swap 1 2} : Finset (Perm (Fin 4))).card = 3 := by decide
  refine ⟨?_, hT, fun g hg => hfix hg, ?_, hne, ?_, ?_, ?_⟩
  · rw [h3, Set.ncard_coe_finset, hcard]
  · rw [heq]
    have h : Fintype.card {g : Perm (Fin 4) // g 3 = 3} = 6 := by decide
    rw [← h, ← Nat.card_eq_fintype_card]
    rfl
  · intro s hs
    have h : ∀ s : Perm (Fin 2), (∃ a b : Fin 2, a ≠ b ∧ s = swap a b) →
        ∀ g : Perm (Fin 2), g = 1 ∨ g = s := by decide
    rw [eq_top_iff]
    intro g _
    rcases h s hs g with rfl | rfl
    · exact one_mem _
    · exact Subgroup.subset_closure rfl
  · intro s t hs ht hst
    have h : ∀ s t : Perm (Fin 3), (∃ a b : Fin 3, a ≠ b ∧ s = swap a b) →
        (∃ a b : Fin 3, a ≠ b ∧ t = swap a b) → s ≠ t →
        ∀ g : Perm (Fin 3), g = 1 ∨ g = s ∨ g = t ∨ g = s * t ∨ g = t * s ∨ g = s * t * s := by
      decide
    have hs' : s ∈ Subgroup.closure {s, t} := Subgroup.subset_closure (Or.inl rfl)
    have ht' : t ∈ Subgroup.closure {s, t} := Subgroup.subset_closure (Or.inr rfl)
    rw [eq_top_iff]
    intro g _
    rcases h s t hs ht hst g with rfl | h | h | h | h | h
    · exact one_mem _
    all_goals rw [h]
    exacts [hs', ht', mul_mem hs' ht', mul_mem ht' hs', mul_mem (mul_mem hs' ht') hs']
  · intro h
    apply hne
    rw [h3]
    exact h 4 _ (fun s hs => (hT s (by rw [h3]; exact hs)).1) hcard

/-- grp.permutations.false-any-transposition-with-an-n-cycle.witness -/
theorem transposition_and_cycle_do_not_generate :
    let t : Perm (Fin 4) := swap 0 2
    let c : Perm (Fin 4) := finRotate 4
    t.IsSwap ∧ (∀ i, c i = i + 1) ∧ c.IsCycle ∧ c.supportFinset = Finset.univ ∧
    Nat.card (Subgroup.closure {t, c}) = 8 ∧ Subgroup.closure {t, c} ≠ ⊤ ∧
    (∀ s d : Perm (Fin 2), s.IsSwap → d.IsCycle → d.supportFinset = Finset.univ →
      Subgroup.closure {s, d} = ⊤) ∧
    (∀ s d : Perm (Fin 3), s.IsSwap → d.IsCycle → d.supportFinset = Finset.univ →
      Subgroup.closure {s, d} = ⊤) ∧
    ¬ (∀ (n : ℕ) (s d : Perm (Fin n)), s.IsSwap → d.IsCycle → d.supportFinset = Finset.univ →
      Subgroup.closure {s, d} = ⊤) := by
  intro t c
  have ht : t.IsSwap := ⟨0, 2, by decide, rfl⟩
  have hrot : ∀ i : Fin 4, c i = i + 1 := fun i => finRotate_apply i
  have hc : c.IsCycle := isCycle_finRotate
  have hsupp : c.supportFinset = Finset.univ := supportFinset_finRotate
  let l : List (Perm (Fin 4)) := [1, c, c ^ 2, c ^ 3, t, c * t, c ^ 2 * t, c ^ 3 * t]
  have hn : l.Nodup := by simp only [l, c, t]; decide
  have h1 : (1 : Perm (Fin 4)) ∈ l := by simp [l]
  have hm : ∀ a ∈ l, ∀ b ∈ l, a * b ∈ l := by simp only [l, c, t]; decide
  have hi : ∀ a ∈ l, a⁻¹ ∈ l := by simp only [l, c, t]; decide
  let K : Subgroup (Perm (Fin 4)) :=
    { carrier := {g | g ∈ l}
      one_mem' := h1
      mul_mem' := fun ha hb => hm _ ha _ hb
      inv_mem' := fun ha => hi _ ha }
  have heq : Subgroup.closure {t, c} = K := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) fun g hg => ?_
    · rintro g (rfl | h)
      · change t ∈ l
        simp [l]
      · rw [Set.mem_singleton_iff.mp h]
        change c ∈ l
        simp [l]
    · have ht' : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (Or.inl rfl)
      have hc' : c ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (Or.inr rfl)
      have hg' : g ∈ l := hg
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with h | h | h | h | h | h | h | h <;> rw [h]
      exacts [one_mem _, hc', pow_mem hc' 2, pow_mem hc' 3, ht', mul_mem hc' ht',
        mul_mem (pow_mem hc' 2) ht', mul_mem (pow_mem hc' 3) ht']
  have hcard : Nat.card (Subgroup.closure {t, c}) = 8 := by
    rw [heq]
    have : (K : Set (Perm (Fin 4))) = (l.toFinset : Set (Perm (Fin 4))) := by
      ext g; simp [K]
    change Nat.card (K : Set (Perm (Fin 4))) = 8
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]
    rfl
  have hne : Subgroup.closure {t, c} ≠ ⊤ := by
    intro h
    rw [h, Subgroup.card_top, Nat.card_perm, Nat.card_fin] at hcard
    exact absurd hcard (by decide)
  have fpf : ∀ {n : ℕ} (d : Perm (Fin n)), d.supportFinset = Finset.univ → ∀ x, d x ≠ x := by
    intro n d h x
    exact mem_supportFinset_iff.mp (h ▸ Finset.mem_univ x)
  refine ⟨ht, hrot, hc, hsupp, hcard, hne, ?_, ?_, ?_⟩
  · intro s d hs _ hd
    have h : ∀ s : Perm (Fin 2), (∃ a b : Fin 2, a ≠ b ∧ s = swap a b) →
        ∀ g : Perm (Fin 2), g = 1 ∨ g = s := by decide
    rw [eq_top_iff]
    intro g _
    rcases h s hs g with rfl | rfl
    · exact one_mem _
    · exact Subgroup.subset_closure (Or.inl rfl)
  · intro s d hs _ hd
    have h : ∀ s d : Perm (Fin 3), (∃ a b : Fin 3, a ≠ b ∧ s = swap a b) → (∀ x, d x ≠ x) →
        ∀ g : Perm (Fin 3), g = 1 ∨ g = s ∨ g = d ∨ g = d * d ∨ g = s * d ∨ g = d * s := by
      decide
    have hs' : s ∈ Subgroup.closure {s, d} := Subgroup.subset_closure (Or.inl rfl)
    have hd' : d ∈ Subgroup.closure {s, d} := Subgroup.subset_closure (Or.inr rfl)
    rw [eq_top_iff]
    intro g _
    rcases h s d hs (fpf d hd) g with rfl | h | h | h | h | h
    · exact one_mem _
    all_goals rw [h]
    exacts [hs', hd', mul_mem hd' hd', mul_mem hs' hd', mul_mem hd' hs']
  · intro h
    exact hne (h 4 t c ht hc hsupp)

end Arche.Lessons.Sol.L3.B18
