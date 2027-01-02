import Arche.Lessons.Catalogue.Sylow.SharedS05
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! The structure of a group of order `p * q` with primes `p < q`, twice, and the relation between
a generator of the normal subgroup of order `q` and an element of order `p`. -/

namespace Arche.Lessons.Catalogue.Sylow.OrderPQ

open SharedS05 Subgroup

variable {G : Type*} [Group G] {p q : ℕ}

/-- The number of subgroups of order `r`. -/
noncomputable def number (G : Type*) [Group G] (r : ℕ) : ℕ :=
  Nat.card {H : Subgroup G // Nat.card H = r}

/-- The four parts of the structure theorem for the group `G` and the primes `p < q`. -/
structure Structure (G : Type*) [Group G] (p q : ℕ) : Prop where
  /-- There is exactly one subgroup of order `q`. -/
  one_q : ∃! Q : Subgroup G, Nat.card Q = q
  /-- It is normal. -/
  normal_q : ∀ Q : Subgroup G, Nat.card Q = q → Q.Normal
  /-- It contains every element of order `q`. -/
  contains : ∀ Q : Subgroup G, Nat.card Q = q → ∀ g : G, orderOf g = q → g ∈ Q
  /-- There is a subgroup of order `p`. -/
  exists_p : ∃ P : Subgroup G, Nat.card P = p
  /-- Two subgroups of orders `p` and `q` meet in the identity. -/
  meet : ∀ P Q : Subgroup G, Nat.card P = p → Nat.card Q = q → P ⊓ Q = ⊥
  /-- `G = QP`, and each element is a product in exactly one way. -/
  product : ∀ P Q : Subgroup G, Nat.card P = p → Nat.card Q = q →
    ∀ g : G, ∃! z : Q × P, (z.1 : G) * z.2 = g
  /-- Generators of the two subgroups generate `G`. -/
  generate : ∀ a b : G, Nat.card (zpowers a) = q → Nat.card (zpowers b) = p →
    closure {a, b} = ⊤
  /-- The elements are the products `a ^ i * b ^ j`, each occurring once. -/
  normal_form : ∀ a b : G, Nat.card (zpowers a) = q → Nat.card (zpowers b) = p →
    ∀ g : G, ∃! z : Fin q × Fin p, a ^ (z.1 : ℕ) * b ^ (z.2 : ℕ) = g
  /-- The number of subgroups of order `p` is `1` or `q`. -/
  number_p : number G p = 1 ∨ number G p = q
  /-- Cyclic is the same as abelian. -/
  cyclic_iff_abelian : IsCyclic G ↔ ∀ x y : G, x * y = y * x
  /-- Cyclic is the same as having one subgroup of order `p`. -/
  cyclic_iff_one : IsCyclic G ↔ number G p = 1
  /-- If there are `q` subgroups of order `p`, all elements outside `Q` have order `p`. -/
  outside : number G p = q → ∀ Q : Subgroup G, Nat.card Q = q → ∀ g : G, g ∉ Q → orderOf g = p
  /-- If there are `q` subgroups of order `p`, then `p` divides `q - 1`. -/
  divides : number G p = q → p ∣ q - 1
  /-- If `p` does not divide `q - 1`, then `G` is cyclic. -/
  cyclic_of_not_dvd : ¬ p ∣ q - 1 → IsCyclic G

omit [Group G] in
theorem finite_of_order (hp : p.Prime) (hq : q.Prime) (hG : Nat.card G = p * q) : Finite G :=
  Nat.finite_of_card_ne_zero (hG ▸ mul_ne_zero hp.ne_zero hq.ne_zero)

theorem coprime (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : Nat.Coprime p q :=
  (Nat.coprime_primes hp hq).mpr hpq.ne

/-- Part 2, first half: Lagrange's theorem gives the trivial intersection. -/
theorem meet (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {P Q : Subgroup G}
    (hP : Nat.card P = p) (hQ : Nat.card Q = q) : P ⊓ Q = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h1 := hP ▸ P.orderOf_dvd_natCard hx.1
  have h2 := hQ ▸ Q.orderOf_dvd_natCard hx.2
  exact orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp ((coprime hp hq hpq) ▸ Nat.dvd_gcd h1 h2))

/-- Part 2: the products `xy`, `x` in `Q` and `y` in `P`, are different, and there are `pq`. -/
theorem product (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q)
    {P Q : Subgroup G} (hP : Nat.card P = p) (hQ : Nat.card Q = q) :
    Function.Bijective fun z : Q × P => (z.1 : G) * z.2 := by
  have := finite_of_order hp hq hG
  refine Function.Injective.bijective_of_nat_card_le ?_ ?_
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have h : (x : G) * y = x' * y' := h
    have e : (x' : G)⁻¹ * x = y' * (y : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
    have m : (x' : G)⁻¹ * x ∈ P ⊓ Q :=
      ⟨e ▸ P.mul_mem y'.2 (P.inv_mem y.2), Q.mul_mem (Q.inv_mem x'.2) x.2⟩
    rw [meet hp hq hpq hP hQ, mem_bot] at m
    have hx : x' = x := Subtype.ext (inv_mul_eq_one.mp m)
    have hy : y' = y := Subtype.ext (mul_inv_eq_one.mp (e.symm.trans m))
    rw [hx, hy]
  · rw [Nat.card_prod, hP, hQ, hG, mul_comm]

/-- Part 2, last sentence, as a bijection. -/
theorem normal_form (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q)
    {a b : G} (ha : orderOf a = q) (hb : orderOf b = p) :
    Function.Bijective fun z : Fin q × Fin p => a ^ (z.1 : ℕ) * b ^ (z.2 : ℕ) := by
  have := finite_of_order hp hq hG
  have B := product hp hq hpq hG (P := zpowers b) (Q := zpowers a)
    (by rw [Nat.card_zpowers, hb]) (by rw [Nat.card_zpowers, ha])
  refine Function.Injective.bijective_of_nat_card_le ?_ ?_
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have e := B.1 (a₁ := (⟨a ^ (i : ℕ), npow_mem_zpowers a i⟩, ⟨b ^ (j : ℕ), npow_mem_zpowers b j⟩))
      (a₂ := (⟨a ^ (i' : ℕ), npow_mem_zpowers a i'⟩, ⟨b ^ (j' : ℕ), npow_mem_zpowers b j'⟩)) h
    have e1 : a ^ (i : ℕ) = a ^ (i' : ℕ) := congrArg (fun z => (z.1 : G)) e
    have e2 : b ^ (j : ℕ) = b ^ (j' : ℕ) := congrArg (fun z => (z.2 : G)) e
    have f1 := pow_injOn_Iio_orderOf (x := a) (by simp [ha]) (by simp [ha]) e1
    have f2 := pow_injOn_Iio_orderOf (x := b) (by simp [hb]) (by simp [hb]) e2
    exact Prod.ext (Fin.ext f1) (Fin.ext f2)
  · rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, hG, mul_comm]

/-- Part 2: `a` and `b` generate `G`. -/
theorem generate (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q)
    {a b : G} (ha : orderOf a = q) (hb : orderOf b = p) : closure {a, b} = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨z, rfl⟩ := (normal_form hp hq hpq hG ha hb).2 g
  exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)

/-- Commuting elements of the coprime orders `q` and `p` give an element of order `pq`. -/
theorem cyclic_of_commute (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q)
    {a b : G} (ha : orderOf a = q) (hb : orderOf b = p) (h : a * b = b * a) : IsCyclic G := by
  have := finite_of_order hp hq hG
  apply isCyclic_of_orderOf_eq_card (a * b)
  rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime h (by
    rw [ha, hb]; exact (coprime hp hq hpq).symm), ha, hb, hG, mul_comm]

/-- The order of an element is `1`, `p`, `q` or `pq`. -/
theorem orders (hp : p.Prime) (hq : q.Prime) (hG : Nat.card G = p * q) (g : G) :
    orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = q ∨ orderOf g = p * q := by
  obtain ⟨x, y, hx, hy, e⟩ := (Nat.dvd_mul).mp (hG ▸ orderOf_dvd_natCard g)
  rcases (Nat.dvd_prime hp).mp hx with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hy with rfl | rfl <;> simp [← e]

/-- In a group that is not cyclic every element outside `Q` has order `p`. -/
theorem outside (hp : p.Prime) (hq : q.Prime) (hG : Nat.card G = p * q) {Q : Subgroup G}
    (hQ : ∀ g : G, orderOf g = q → g ∈ Q) (hc : ¬ IsCyclic G) {g : G} (hg : g ∉ Q) :
    orderOf g = p := by
  have := finite_of_order hp hq hG
  rcases orders hp hq hG g with h | h | h | h
  · exact absurd (orderOf_eq_one_iff.mp h ▸ Q.one_mem) hg
  · exact h
  · exact absurd (hQ g h) hg
  · exact absurd (isCyclic_of_orderOf_eq_card g (h.trans hG.symm)) hc

/-- A cyclic group is abelian. -/
theorem abelian_of_cyclic (h : IsCyclic G) (x y : G) : x * y = y * x :=
  IsCyclic.commGroup.mul_comm x y

/-- An element of a group of order `pq` of each of the two prime orders. -/
theorem cauchy (hp : p.Prime) (hq : q.Prime) (hG : Nat.card G = p * q) :
    (∃ a : G, orderOf a = q) ∧ ∃ b : G, orderOf b = p := by
  have := finite_of_order hp hq hG
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  exact ⟨exists_prime_orderOf_dvd_card' q (hG ▸ dvd_mul_left q p),
    exists_prime_orderOf_dvd_card' p (hG ▸ dvd_mul_right p q)⟩

/-- Proof A: the two counting conditions.
Atom: `grp.sylow.order-pq-structure.proof-sylow-counts`. -/
theorem by_sylow_counts (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q) :
    Structure G p q := by
  have := finite_of_order hp hq hG
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have c1 : ¬ q ∣ p := fun h => absurd (Nat.le_of_dvd hp.pos h) (by omega)
  have c2 : ¬ p ∣ q := fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hG' : Nat.card G = q * p := hG.trans (mul_comm p q)
  -- part 1
  obtain ⟨dq, mq⟩ := counting (k := 1) (by rw [hG, pow_one]) c1
  have nq : Nat.card (Sylow q G) = 1 := by
    rcases (Nat.dvd_prime hp).mp dq with h | h
    · exact h
    · exact absurd (h ▸ mq) (not_one_mod hp.one_lt hpq)
  have uq : Nat.card {H : Subgroup G // Nat.card H = q} = 1 := (sylow_count_eq hG c1).symm.trans nq
  obtain ⟨⟨sub⟩, ⟨⟨Q, hQ⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp uq
  have same (H : Subgroup G) (hH : Nat.card H = q) : H = Q :=
    congrArg Subtype.val (sub ⟨H, hH⟩ ⟨Q, hQ⟩)
  have nQ : Q.Normal := by
    obtain ⟨S⟩ : Nonempty (Sylow q G) := inferInstance
    have := (normal_iff_count S).mpr nq
    rwa [same S ((order_index (k := 1) (by rw [hG, pow_one]) c1 S).1.trans (pow_one q))] at this
  have cont (g : G) (hg : orderOf g = q) : g ∈ Q :=
    same (zpowers g) (by rw [Nat.card_zpowers, hg]) ▸ mem_zpowers g
  -- the count for p
  obtain ⟨dp, mp⟩ := counting (k := 1) (by rw [hG', pow_one]) c2
  have np : Nat.card (Sylow p G) = number G p := sylow_count_eq hG' c2
  rw [np] at dp mp
  have oP (S : Sylow p G) : Nat.card (S : Subgroup G) = p :=
    (order_index (k := 1) (by rw [hG', pow_one]) c2 S).1.trans (pow_one p)
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  have h23 (h : ∀ x y : G, x * y = y * x) : number G p = 1 := by
    rw [← np]
    refine (normal_iff_count S).mp ⟨fun n hn g => ?_⟩
    rwa [h g n, mul_inv_cancel_right]
  have h31 (h : number G p = 1) : IsCyclic G := by
    have nS := (normal_iff_count S).mpr (np.trans h)
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := cauchy hp hq hG
    have hb' : b ∈ (S : Subgroup G) := by
      have : Subsingleton {H : Subgroup G // Nat.card H = p} :=
        (Nat.card_eq_one_iff_unique.mp h).1
      have e : zpowers b = (S : Subgroup G) := congrArg Subtype.val
        (Subsingleton.elim (⟨zpowers b, by rw [Nat.card_zpowers, hb]⟩ :
          {H : Subgroup G // Nat.card H = p}) ⟨S, oP S⟩)
      exact e ▸ mem_zpowers b
    have k : a * b * a⁻¹ * b⁻¹ ∈ (S : Subgroup G) ⊓ Q := by
      refine ⟨(S : Subgroup G).mul_mem (nS.conj_mem b hb' a) ((S : Subgroup G).inv_mem hb'), ?_⟩
      have := Q.mul_mem (cont a ha) (nQ.conj_mem a⁻¹ (inv_mem (cont a ha)) b)
      simpa [mul_assoc] using this
    rw [meet hp hq hpq (oP S) hQ, mem_bot] at k
    refine cyclic_of_commute hp hq hpq hG ha hb ?_
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at k
    exact k
  have div (h : number G p = q) : p ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).mp (h ▸ mp).symm
  have two : number G p = 1 ∨ number G p = q := (Nat.dvd_prime hq).mp dp
  exact {
    one_q := ⟨Q, hQ, same⟩
    normal_q := fun H hH => same H hH ▸ nQ
    contains := fun H hH g hg => same H hH ▸ cont g hg
    exists_p := ⟨S, oP S⟩
    meet := fun P Q hP hQ => meet hp hq hpq hP hQ
    product := fun P Q hP hQ => (product hp hq hpq hG hP hQ).existsUnique
    generate := fun a b ha hb => generate hp hq hpq hG
      ((Nat.card_zpowers a).symm.trans ha) ((Nat.card_zpowers b).symm.trans hb)
    normal_form := fun a b ha hb => (normal_form hp hq hpq hG
      ((Nat.card_zpowers a).symm.trans ha) ((Nat.card_zpowers b).symm.trans hb)).existsUnique
    number_p := two
    cyclic_iff_abelian := ⟨abelian_of_cyclic, fun h => h31 (h23 h)⟩
    cyclic_iff_one := ⟨fun h => h23 (abelian_of_cyclic h), h31⟩
    outside := fun h H hH g hg => outside hp hq hG (same H hH ▸ cont)
      (fun hc => hq.one_lt.ne ((h23 (abelian_of_cyclic hc)).symm.trans h)) hg
    divides := div
    cyclic_of_not_dvd := fun h => h31 (two.resolve_right fun e => h (div e)) }

/-- Proof B: the smallest prime index, a count of the elements of order `p`, and the action of an
element of order `p` on `Q` by automorphisms. No Sylow theorem is used.
Atom: `grp.sylow.order-pq-structure.proof-smallest-prime-index`. -/
theorem by_smallest_prime (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q) :
    Structure G p q := by
  have := finite_of_order hp hq hG
  -- part 1
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := cauchy hp hq hG
  have hQ : Nat.card (zpowers a) = q := by rw [Nat.card_zpowers, ha]
  have idx : (zpowers a).index = p := by
    have e := (zpowers a).card_mul_index
    rw [hQ, hG, mul_comm p q] at e
    exact Nat.eq_of_mul_eq_mul_left hq.pos e
  have nQ : (zpowers a).Normal := by
    apply normal_of_index_eq_minFac_card
    have e := least_prime (k := 1) hp hq hpq
    rw [pow_one] at e
    rw [idx, hG, e]
  have cont (g : G) (hg : orderOf g = q) : g ∈ zpowers a := by
    have h1 : orderOf (g : G ⧸ zpowers a) ∣ q := by
      rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, ← hg, pow_orderOf_eq_one]
      rfl
    have h2 : orderOf (g : G ⧸ zpowers a) ∣ p := by
      have := orderOf_dvd_natCard (g : G ⧸ zpowers a)
      rwa [← index_eq_card, idx] at this
    exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp
      (Nat.dvd_one.mp ((coprime hp hq hpq) ▸ Nat.dvd_gcd h2 h1)))
  have same (H : Subgroup G) (hH : Nat.card H = q) : H = zpowers a := by
    obtain ⟨x, hx⟩ : ∃ x : H, x ≠ 1 := by
      have : Nontrivial H := (Finite.one_lt_card_iff_nontrivial).mp (hH ▸ hq.one_lt)
      exact exists_ne 1
    obtain ⟨h1, h2⟩ := generates hq hH x.2 (fun h => hx (Subtype.ext h))
    apply eq_of_le_of_card_ge
    · rw [← h2]
      exact zpowers_le.mpr (cont x h1)
    · rw [hH, hQ]
  -- part 3
  have cyc (h : IsCyclic G) : number G p = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun A B => Subtype.ext ?_⟩,
      ⟨⟨zpowers b, by rw [Nat.card_zpowers, hb]⟩⟩⟩
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr (A.2.trans B.2.symm)
  have ncyc (h : ¬ IsCyclic G) : number G p = q := by
    have e1 : {g : G | orderOf g = p} = ((zpowers a : Subgroup G) : Set G)ᶜ := by
      ext g
      constructor
      · intro (hg : orderOf g = p) hm
        have := hQ ▸ (zpowers a).orderOf_dvd_natCard hm
        rw [hg] at this
        exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp this)
      · exact fun hg => outside hp hq hG cont h hg
    have e2 := Set.ncard_add_ncard_compl ((zpowers a : Subgroup G) : Set G)
    have e3 : ((zpowers a : Subgroup G) : Set G).ncard = q := hQ
    have e4 : ({g : G | orderOf g = p}).ncard = number G p * (p - 1) := count_prime_order hp
    rw [← e1, e3, e4, hG] at e2
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
    have hr : 0 < r := by have := hp.one_lt; omega
    rw [Nat.add_sub_cancel] at e2
    apply Nat.eq_of_mul_eq_mul_right hr
    linarith
  have abel (h : ∀ x y : G, x * y = y * x) : IsCyclic G :=
    cyclic_of_commute hp hq hpq hG ha hb (h a b)
  -- part 4
  have div (h : number G p = q) : p ∣ q - 1 := by
    have nc : ¬ IsCyclic G := fun hc => hq.one_lt.ne ((cyc hc).symm.trans h)
    let θ : zpowers b →* MulAut (zpowers a) := (MulAut.conjNormal).comp (zpowers b).subtype
    have hne : θ ≠ 1 := by
      intro e
      have e1 := DFunLike.congr_fun (DFunLike.congr_fun e ⟨b, mem_zpowers b⟩) ⟨a, mem_zpowers a⟩
      have e2 : b * a * b⁻¹ = a := congrArg Subtype.val e1
      exact nc (cyclic_of_commute hp hq hpq hG ha hb (mul_inv_eq_iff_eq_mul.mp e2).symm)
    have ker : θ.ker = ⊥ := by
      have cb : Nat.card (zpowers b) = p := by rw [Nat.card_zpowers, hb]
      rcases (Nat.dvd_prime hp).mp (cb ▸ θ.ker.card_subgroup_dvd_card) with h1 | h1
      · exact card_eq_one.mp h1
      · exact absurd (MonoidHom.ker_eq_top_iff.mp (eq_top_of_card_eq _ (h1.trans cb.symm))) hne
    have c : Nat.card θ.range = p := by
      rw [← Nat.card_congr (MonoidHom.ofInjective ((MonoidHom.ker_eq_bot_iff θ).mp ker)).toEquiv,
        Nat.card_zpowers, hb]
    have d := θ.range.card_subgroup_dvd_card
    rwa [c, IsCyclic.card_mulAut, hQ, Nat.totient_prime hq] at d
  have two : number G p = 1 ∨ number G p = q := (em (IsCyclic G)).imp cyc ncyc
  have one (h : number G p = 1) : IsCyclic G := by
    by_contra hc
    exact hq.one_lt.ne (h.symm.trans (ncyc hc))
  exact {
    one_q := ⟨zpowers a, hQ, same⟩
    normal_q := fun H hH => same H hH ▸ nQ
    contains := fun H hH g hg => same H hH ▸ cont g hg
    exists_p := ⟨zpowers b, by rw [Nat.card_zpowers, hb]⟩
    meet := fun P Q hP hQ => meet hp hq hpq hP hQ
    product := fun P Q hP hQ => (product hp hq hpq hG hP hQ).existsUnique
    generate := fun a b ha hb => generate hp hq hpq hG
      ((Nat.card_zpowers a).symm.trans ha) ((Nat.card_zpowers b).symm.trans hb)
    normal_form := fun a b ha hb => (normal_form hp hq hpq hG
      ((Nat.card_zpowers a).symm.trans ha) ((Nat.card_zpowers b).symm.trans hb)).existsUnique
    number_p := two
    cyclic_iff_abelian := ⟨abelian_of_cyclic, abel⟩
    cyclic_iff_one := ⟨cyc, one⟩
    outside := fun h H hH g hg => outside hp hq hG (same H hH ▸ cont)
      (fun hc => hq.one_lt.ne ((cyc hc).symm.trans h)) hg
    divides := div
    cyclic_of_not_dvd := fun h => one (two.resolve_right fun e => h (div e)) }

/-- Part 2 of the relation, in any group: conjugating `j` times by `b`. -/
theorem conjugate_powers {a b : G} {s : ℤ} (h : b * a * b⁻¹ = a ^ s) (i : ℤ) (j : ℕ) :
    b ^ j * a ^ i * (b ^ j)⁻¹ = a ^ (i * s ^ j) := by
  have one (m : ℤ) : b * a ^ m * b⁻¹ = a ^ (s * m) := by
    rw [← conj_zpow, h, zpow_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    calc b ^ (j + 1) * a ^ i * (b ^ (j + 1))⁻¹ = b * (b ^ j * a ^ i * (b ^ j)⁻¹) * b⁻¹ := by
          rw [pow_succ']; group
      _ = a ^ (i * s ^ (j + 1)) := by rw [ih, one]; congr 1; ring

/-- The relation between a generator `a` of the subgroup of order `q` and an element `b` of
order `p`.
Atom: `grp.sylow.order-pq-relation.proof-conjugate-p-times`. -/
theorem relation (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hG : Nat.card G = p * q)
    {a b : G} (ha : orderOf a = q) (hb : orderOf b = p) :
    (∃! s : ℕ, (1 ≤ s ∧ s ≤ q - 1) ∧ b * a * b⁻¹ = a ^ s) ∧
    ∀ s : ℕ, 1 ≤ s → s ≤ q - 1 → b * a * b⁻¹ = a ^ s →
      (∀ (i : ℤ) (j : ℕ), b ^ j * a ^ i * (b ^ j)⁻¹ = a ^ (i * (s : ℤ) ^ j)) ∧
      s ^ p ≡ 1 [MOD q] ∧
      ((∀ x y : G, x * y = y * x) ↔ s = 1) ∧
      ((¬ ∀ x y : G, x * y = y * x) ↔ orderOf (s : ZMod q) = p) ∧
      (∀ k : ℕ, 1 ≤ k → ¬ p ∣ k → orderOf (b ^ k) = p ∧
        (1 ≤ s ^ k % q ∧ s ^ k % q ≤ q - 1) ∧ b ^ k * a * (b ^ k)⁻¹ = a ^ (s ^ k % q)) ∧
      (∀ y ∈ zpowers b, y ≠ 1 → ∃ k : ℕ, 1 ≤ k ∧ ¬ p ∣ k ∧ y = b ^ k) ∧
      (∀ k l : ℕ, k ≡ l [MOD p] → b ^ k = b ^ l) ∧
      ∀ a' : G, zpowers a' = zpowers a → b * a' * b⁻¹ = a' ^ s := by
  classical
  have := finite_of_order hp hq hG
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have T := by_sylow_counts hp hq hpq hG
  have cQ : Nat.card (zpowers a) = q := by rw [Nat.card_zpowers, ha]
  have nQ := T.normal_q _ cQ
  have a1 : a ≠ 1 := by rintro rfl; rw [orderOf_one] at ha; exact hq.one_lt.ne ha
  -- part 1, for any element `c`
  have exist (c : G) : ∃ s : ℕ, (1 ≤ s ∧ s ≤ q - 1) ∧ c * a * c⁻¹ = a ^ s := by
    obtain ⟨s, hs, e⟩ := (mem_zpowers_iff_mem_range_orderOf.mp
      (nQ.conj_mem a (mem_zpowers a) c)) |> Finset.mem_image.mp
    rw [Finset.mem_range, ha] at hs
    refine ⟨s, ⟨Nat.one_le_iff_ne_zero.mpr ?_, by omega⟩, e.symm⟩
    rintro rfl
    rw [pow_zero] at e
    exact a1 (conj_eq_one_iff.mp e.symm)
  have uniq {s t : ℕ} (hs : s ≤ q - 1) (ht : t ≤ q - 1) (h : a ^ s = a ^ t) : s = t := by
    have := hq.one_lt
    exact pow_injOn_Iio_orderOf (x := a) (by rw [ha]; exact Set.mem_Iio.mpr (by omega))
      (by rw [ha]; exact Set.mem_Iio.mpr (by omega)) h
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, e⟩ := exist b
    exact ⟨s, ⟨hs, e⟩, fun t ht => uniq ht.1.2 hs.2 (ht.2.symm.trans e)⟩
  intro s s1 s2 hs
  have hs' : b * a * b⁻¹ = a ^ (s : ℤ) := by rw [hs, zpow_natCast]
  have h2 := conjugate_powers hs'
  have h2' (j : ℕ) : b ^ j * a * (b ^ j)⁻¹ = a ^ (s ^ j) := by
    have := h2 1 j
    rw [zpow_one, one_mul] at this
    rw [this, ← zpow_natCast, Nat.cast_pow]
  have h3 : s ^ p ≡ 1 [MOD q] := by
    have e := h2' p
    rw [← hb, pow_orderOf_eq_one, one_mul, inv_one, mul_one, hb] at e
    have := (pow_eq_pow_iff_modEq (x := a) (n := s ^ p) (m := 1)).mp (by rw [pow_one]; exact e.symm)
    rwa [ha] at this
  have h4 : (∀ x y : G, x * y = y * x) ↔ s = 1 := by
    constructor
    · intro h
      apply uniq s2 (by have := hq.two_le; omega)
      rw [← hs, h b a, mul_inv_cancel_right, pow_one]
    · intro h
      rw [h, pow_one] at hs
      have e : a * b = b * a := (mul_inv_eq_iff_eq_mul.mp hs).symm
      have cent : (⊤ : Subgroup G) ≤ centralizer {a, b} := by
        rw [← generate hp hq hpq hG ha hb, closure_le]
        rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, mem_centralizer_iff] <;>
          rintro y (rfl | rfl) <;> simp [e]
      have cent2 : (⊤ : Subgroup G) ≤ center G := by
        rw [← generate hp hq hpq hG ha hb, closure_le]
        intro x hx
        rw [SetLike.mem_coe, mem_center_iff]
        intro g
        exact (mem_centralizer_iff.mp (cent (mem_top g)) x hx).symm
      exact fun x y => (mem_center_iff.mp (cent2 (mem_top y)) x)
  have h3' : (s : ZMod q) ^ p = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h3
    simpa using this
  have s_one : (s : ZMod q) = 1 ↔ s = 1 := by
    constructor
    · intro h
      have h : ((s : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using h
      have := hq.one_lt
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) this
    · rintro rfl; simp
  have h4' : (¬ ∀ x y : G, x * y = y * x) ↔ orderOf (s : ZMod q) = p := by
    rw [h4, ← s_one]
    constructor
    · exact fun h => orderOf_eq_prime h3' h
    · intro h e
      rw [e, orderOf_one] at h
      exact hp.one_lt.ne h
  refine ⟨h2, h3, h4, h4', ?_, ?_, ?_, ?_⟩
  · intro k _ hk
    have o : orderOf (b ^ k) = p := by
      refine orderOf_eq_prime ?_ ?_
      · rw [← pow_mul, mul_comm, pow_mul, ← hb, pow_orderOf_eq_one, one_pow]
      · exact fun h => hk (hb ▸ orderOf_dvd_of_pow_eq_one h)
    refine ⟨o, ⟨Nat.one_le_iff_ne_zero.mpr fun h => ?_, by have := Nat.mod_lt (s ^ k) hq.pos; omega⟩, ?_⟩
    · have := Nat.le_of_dvd s1 (hq.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
      omega
    · rw [h2' k, pow_eq_pow_iff_modEq, ha]
      exact (Nat.mod_modEq _ _).symm
  · intro y hy h1
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hy)
    refine ⟨k, Nat.one_le_iff_ne_zero.mpr fun h => h1 (by simp [h]), fun h => h1 ?_, rfl⟩
    exact orderOf_dvd_iff_pow_eq_one.mp (hb.symm ▸ h)
  · intro k l h
    exact pow_eq_pow_iff_modEq.mpr (hb.symm ▸ h)
  · intro a' h
    obtain ⟨r, rfl⟩ := mem_zpowers_iff.mp (h ▸ mem_zpowers a')
    rw [← conj_zpow, hs, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

end Arche.Lessons.Catalogue.Sylow.OrderPQ
