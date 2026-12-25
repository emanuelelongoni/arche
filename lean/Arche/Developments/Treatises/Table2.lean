import Arche.Developments.Treatises.Table
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.GroupTheory.Subgroup.Simple

namespace Arche.Developments.Treatises.Table2
universe u v
open MulAction Pointwise Matrix Table
open scoped Nat

section General
variable {G : Type*} [Group G]

/-- "So each collection is as large as the group `H` of turns that leave `x` alone", for every finite
group and every set in which each thing can be brought to each: the elements that carry `x` to `y` are
the products `g h`, there are as many of them as elements that leave `x` alone, the number of things
times that number is the order of the group, and at another thing `H` is replaced by `g H g⁻¹`. -/
theorem fibres [Finite G] {X : Type*} [MulAction G X] [IsPretransitive G X] (x y : X) :
    (∀ g : G, g • x = y → {h : G | h • x = y} = {k | ∃ h ∈ stabilizer G x, k = g * h}) ∧
    Nat.card {g : G // g • x = y} = Nat.card (stabilizer G x) ∧
    Nat.card X * Nat.card (stabilizer G x) = Nat.card G ∧
    ∀ g : G, stabilizer G (g • x) = MulAut.conj g • stabilizer G x := by
  have h1 : ∀ g : G, g • x = y → {h : G | h • x = y} = {k | ∃ h ∈ stabilizer G x, k = g * h} := by
    rintro g rfl
    ext k
    constructor
    · intro hk
      exact ⟨g⁻¹ * k, by rw [mem_stabilizer_iff, mul_smul, show k • x = g • x from hk,
        inv_smul_smul], by simp⟩
    · rintro ⟨h, hh, rfl⟩
      change (g * h) • x = g • x
      rw [mul_smul, hh]
  refine ⟨h1, ?_, ?_, fun g => stabilizer_smul_eq_stabilizer_map_conj g x⟩
  · obtain ⟨g, hg⟩ := exists_smul_eq G x y
    refine (Nat.card_congr ((Equiv.mulLeft g).subtypeEquiv fun h => ?_)).symm
    rw [Equiv.coe_mulLeft, mul_smul, ← hg, smul_left_cancel_iff]; rfl
  · rw [← index_stabilizer_of_transitive G x, mul_comm, Subgroup.card_mul_index]

/-- How many cosets of `H` are left alone by `K`, counted through the elements of the group. -/
theorem mark_count [Finite G] (K H : Subgroup G) :
    mark K (G ⧸ H) * Nat.card H = Nat.card {g : G // K ≤ MulAut.conj g • H} := by
  have e := QuotientGroup.preimageMkEquivSubgroupProdSet H {q : G ⧸ H | ∀ k ∈ K, k • q = q}
  rw [mul_comm]
  unfold mark
  refine Eq.trans ?_ ((Nat.card_congr e).symm.trans (Nat.card_congr (Equiv.subtypeEquivRight
    fun g => coset_alone K H g)))
  rw [Nat.card_prod]; rfl

/-- "A finite set on which the group acts is determined by its marks", for every finite group. -/
theorem marks_every_group [Finite G] (X : Type u) (Y : Type v) [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] : Alike G X Y ↔ ∀ K : Subgroup G, mark K X = mark K Y :=
  ⟨fun h K => h.mark K, fun h => marks_aux _ X Y rfl h⟩

/-- "If two sets stand side by side, their marks are added. If one takes all pairs of a thing here
and a thing there, their marks are multiplied." -/
theorem pairs (K : Subgroup G) (X Y : Type*) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y] :
    mark K (X ⊕ Y) = mark K X + mark K Y ∧ mark K (X × Y) = mark K X * mark K Y :=
  ⟨mark_sum K X Y, mark_prod K X Y⟩

/-- "Each row is divisible by its number on the diagonal", for every finite group: the mark of `H` in
the row of `H` divides the mark of every `K` in that row. And that number is the number of elements
which carry `H` to itself by conjugation, divided by the number of elements of `H`. -/
theorem diagonal [Finite G] (H K : Subgroup G) :
    mark H (G ⧸ H) ∣ mark K (G ⧸ H) ∧
    mark H (G ⧸ H) * Nat.card H = Nat.card (Subgroup.normalizer (H : Set G)) := by
  have pos : 0 < Nat.card H := Nat.card_pos
  set N := Subgroup.normalizer (H : Set G) with hN
  have norm : ∀ n : G, n ∈ N ↔ MulAut.conj n • H = H := fun n =>
    Subgroup.mem_normalizer_iff_map_conj_eq
  have key : ∀ K : Subgroup G, Nat.card N ∣ Nat.card {g : G // K ≤ MulAut.conj g • H} := by
    intro K
    have e : {g : G | K ≤ MulAut.conj g • H} =
        QuotientGroup.mk ⁻¹' ((QuotientGroup.mk : G → G ⧸ N) '' {g : G | K ≤ MulAut.conj g • H}) := by
      ext g
      refine ⟨fun h => ⟨g, h, rfl⟩, ?_⟩
      rintro ⟨a, ha, hag⟩
      have hn := (norm _).mp (QuotientGroup.eq.mp hag)
      change K ≤ MulAut.conj g • H
      have : MulAut.conj g • H = MulAut.conj a • H := by
        conv_rhs => rw [← hn]
        rw [← mul_smul, ← map_mul, mul_inv_cancel_left]
      rwa [this]
    change Nat.card N ∣ Nat.card ({g : G | K ≤ MulAut.conj g • H} : Set G)
    rw [e, Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet N _), Nat.card_prod]
    exact dvd_mul_right _ _
  have self : mark H (G ⧸ H) * Nat.card H = Nat.card N := by
    rw [mark_count]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
    rw [norm]
    refine ⟨fun h => (Subgroup.eq_of_le_of_card_ge h ?_).symm, fun h => h.ge⟩
    exact (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) H).toEquiv).symm.le
  refine ⟨Nat.dvd_of_mul_dvd_mul_right pos ?_, self⟩
  rw [self, mark_count]
  exact key K

/-- "Number of families = 1/|G| times the sum of the numbers of things left alone", for every finite
group and every finite set. -/
theorem orbits [Fintype G] (X : Type*) [MulAction G X] [Finite X] :
    (Nat.card (orbitRel.Quotient G X) : ℚ) =
      1 / Nat.card G * ∑ g : G, (Nat.card {x : X // g • x = x} : ℚ) := by
  classical
  have := Fintype.ofFinite X
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have h' : ∑ g : G, Nat.card {x : X // g • x = x} =
      Nat.card (orbitRel.Quotient G X) * Nat.card G := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← h]
    exact Finset.sum_congr rfl fun g _ => Nat.card_eq_fintype_card (α := fixedBy X g)
  have pos : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  field_simp
  exact_mod_cast h'.symm

/-- "A simple group that moves `n` things in earnest has at most `n!` elements." In earnest: at least
one element moves at least one thing. -/
theorem factorial_bound [IsSimpleGroup G] {X : Type*} [MulAction G X] [Finite X]
    (moves : ∃ (g : G) (x : X), g • x ≠ x) : Finite G ∧ Nat.card G ≤ (Nat.card X)! := by
  have bot : (toPermHom G X).ker = ⊥ := by
    refine ((inferInstance : (toPermHom G X).ker.Normal).eq_bot_or_eq_top).resolve_right
      fun top => ?_
    obtain ⟨g, x, h⟩ := moves
    have : g ∈ (toPermHom G X).ker := top ▸ Subgroup.mem_top g
    exact h (Equiv.Perm.congr_fun this x)
  have inj := (MonoidHom.ker_eq_bot_iff _).mp bot
  exact ⟨Finite.of_injective _ inj, Nat.card_perm (α := X) ▸ Nat.card_le_card_of_injective _ inj⟩

/-- "So no group of order 36 that can act like this is simple", with the steps before it: there are 24
ways to rearrange four things, two different elements do the same, and the elements that do nothing
form a normal subgroup which is neither the identity alone nor the whole group. -/
theorem thirtysix (hG : Nat.card G = 36) {X : Type*} [MulAction G X] [IsPretransitive G X]
    (hX : Nat.card X = 4) :
    Nat.card (Equiv.Perm X) = 24 ∧
    (∃ g g' : G, g ≠ g' ∧ ∀ x : X, g • x = g' • x) ∧
    (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ∀ g, g ∈ N ↔ ∀ x : X, g • x = x) ∧
    ¬ IsSimpleGroup G := by
  have fX : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; norm_num)
  have fG : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have h24 : Nat.card (Equiv.Perm X) = 24 := by rw [Nat.card_perm, hX]; rfl
  have ninj : ¬ Function.Injective (toPermHom G X) := fun inj => by
    have := Nat.card_le_card_of_injective _ inj
    rw [hG, h24] at this
    omega
  have hN : ∀ g, g ∈ (toPermHom G X).ker ↔ ∀ x : X, g • x = x := fun g => by
    rw [MonoidHom.mem_ker, Equiv.ext_iff]; rfl
  have nb : (toPermHom G X).ker ≠ ⊥ := fun h => ninj ((MonoidHom.ker_eq_bot_iff _).mp h)
  have nt : (toPermHom G X).ker ≠ ⊤ := fun h => by
    have : Nontrivial X := (Finite.one_lt_card_iff_nontrivial).mp (by omega)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact hxy (((hN g).mp (h ▸ Subgroup.mem_top g) x).symm.trans hg)
  refine ⟨h24, ?_, ⟨_, inferInstance, nb, nt, hN⟩, fun s => ?_⟩
  · simp only [Function.Injective, not_forall] at ninj
    obtain ⟨g, g', h, hne⟩ := ninj
    exact ⟨g, g', hne, fun x => Equiv.Perm.congr_fun h x⟩
  · exact ((inferInstance : (toPermHom G X).ker.Normal).eq_bot_or_eq_top).elim nb nt

/-- "The number of things left alone by `K` is congruent to the number of all things modulo `p`", if
`K` has `p ^ k` elements. -/
theorem congruence {p k : ℕ} (hp : p.Prime) (K : Subgroup G) (hK : Nat.card K = p ^ k)
    (X : Type*) [MulAction G X] [Finite X] : mark K X ≡ Nat.card X [MOD p] := by
  have := Fact.mk hp
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; exact (pow_pos hp.pos _).ne')
  have e : mark K X = Nat.card (fixedPoints K X) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    exact ⟨fun h k => h k k.2, fun h k hk => h ⟨k, hk⟩⟩
  rw [e]
  exact ((IsPGroup.of_card hK).card_modEq_card_fixedPoints X).symm

/-- "All such `P` are conjugate, and every such `Q` lies in one of them." With the step before it: the
number of cosets of `P` that `Q` leaves alone is not a multiple of `p`. -/
theorem sylow [Finite G] {p k m : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m)
    (P : Subgroup G) (hP : Nat.card P = p ^ k) :
    (∀ (Q : Subgroup G) (j : ℕ), Nat.card Q = p ^ j →
      ¬ p ∣ mark Q (G ⧸ P) ∧ ∃ g : G, Q ≤ MulAut.conj g • P) ∧
    ∀ P' : Subgroup G, Nat.card P' = p ^ k → ∃ g : G, P' = MulAut.conj g • P := by
  have hi : Nat.card (G ⧸ P) = m := by
    have := P.card_mul_index
    rw [hP, hG] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
  have one : ∀ (Q : Subgroup G) (j : ℕ), Nat.card Q = p ^ j →
      ¬ p ∣ mark Q (G ⧸ P) ∧ ∃ g : G, Q ≤ MulAut.conj g • P := by
    intro Q j hQ
    have h := congruence hp Q hQ (G ⧸ P)
    rw [hi] at h
    have nd : ¬ p ∣ mark Q (G ⧸ P) := fun d => hm ((h.dvd_iff dvd_rfl).mp d)
    refine ⟨nd, ?_⟩
    have pos : 0 < mark Q (G ⧸ P) := Nat.pos_of_ne_zero fun h0 => nd (h0 ▸ dvd_zero p)
    obtain ⟨⟨q, hq⟩⟩ := (Nat.card_pos_iff.mp pos).1
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨g, (coset_alone Q P g).mp hq⟩
  refine ⟨one, fun P' hP' => ?_⟩
  obtain ⟨g, hg⟩ := (one P' k hP').2
  refine ⟨g, Subgroup.eq_of_le_of_card_ge hg ?_⟩
  rw [hP', ← hP]
  exact (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) P).toEquiv).symm.le

/-- "That there is such a `P` at all", the binomial coefficient behind it, and "their number is 1 more
than a multiple of `p`, and it divides `m`". -/
theorem sylow_exists [Finite G] {p k m : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ k * m)
    (hm : ¬ p ∣ m) :
    ¬ p ∣ (p ^ k * m).choose (p ^ k) ∧
    (∃ P : Subgroup G, Nat.card P = p ^ k) ∧
    Nat.card {P : Subgroup G // Nat.card P = p ^ k} ≡ 1 [MOD p] ∧
    Nat.card {P : Subgroup G // Nat.card P = p ^ k} ∣ m := by
  have := Fact.mk hp
  have m0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have fac : (Nat.card G).factorization p = k := by
    rw [hG, Nat.factorization_mul (pow_pos hp.pos _).ne' m0, add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  have ch : ¬ p ∣ (p ^ k * m).choose (p ^ k) := by
    have h := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := k) (a := m) (b := 1)
    rw [mul_one, Nat.choose_one_right] at h
    exact fun d => hm ((h.dvd_iff dvd_rfl).mp d)
  have e : Sylow p G ≃ {P : Subgroup G // Nat.card P = p ^ k} :=
    { toFun := fun P => ⟨P, by rw [P.card_eq_multiplicity, fac]⟩
      invFun := fun P => Sylow.ofCard P.1 (by rw [P.2, fac])
      left_inv := fun P => by ext; rfl
      right_inv := fun P => rfl }
  refine ⟨ch, ?_, ?_, ?_⟩
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    exact ⟨e P, (e P).2⟩
  · rw [← Nat.card_congr e]; exact card_sylow_modEq_one p G
  · rw [← Nat.card_congr e]
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have h := P.card_dvd_index
    have hi := (P : Subgroup G).card_mul_index
    have hp' : Nat.card (P : Subgroup G) = p ^ k := by rw [P.card_eq_multiplicity, fac]
    rw [hp', hG] at hi
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hi ▸ h

/-- "For order 36 and `p = 3` it is 1 or 4", and "in either case no group of order 36 is simple". -/
theorem simple (hG : Nat.card G = 36) :
    (Nat.card {P : Subgroup G // Nat.card P = 9} = 1 ∨
      Nat.card {P : Subgroup G // Nat.card P = 9} = 4) ∧ ¬ IsSimpleGroup G := by
  have fG : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  obtain ⟨-, ⟨P, hP⟩, h1, h2⟩ := sylow_exists (G := G) (p := 3) (k := 2) (m := 4) (by norm_num)
    (by rw [hG]; norm_num) (by norm_num)
  norm_num at h1 h2 hP
  have conj := (sylow (G := G) (p := 3) (k := 2) (m := 4) (by norm_num) (by rw [hG]; norm_num)
    (by norm_num) P (by rw [hP]; norm_num)).2
  norm_num at conj
  have cases' : Nat.card {P : Subgroup G // Nat.card P = 9} = 1 ∨
      Nat.card {P : Subgroup G // Nat.card P = 9} = 4 := by
    generalize Nat.card {P : Subgroup G // Nat.card P = 9} = n at h1 h2
    have : n ≤ 4 := Nat.le_of_dvd (by norm_num) h2
    interval_cases n <;> revert h1 h2 <;> decide
  refine ⟨cases', ?_⟩
  have card_conj : ∀ (g : G) (Q : Subgroup G), Nat.card (MulAut.conj g • Q : Subgroup G) = Nat.card Q :=
    fun g Q => (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) Q).toEquiv).symm
  rcases cases' with h | h
  · intro s
    have n : P.Normal := ⟨fun x hx g => by
      have := (Nat.card_eq_one_iff_unique.mp h).1
      have e : MulAut.conj g • P = P := congrArg Subtype.val (Subsingleton.elim
        (⟨_, (card_conj g P).trans hP⟩ : {P : Subgroup G // Nat.card P = 9}) ⟨P, hP⟩)
      rw [← e]
      exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) P hx⟩
    rcases n.eq_bot_or_eq_top with e | e
    · rw [e, Subgroup.card_bot] at hP; omega
    · rw [e, Subgroup.card_top, hG] at hP; omega
  · let _ : MulAction G {P : Subgroup G // Nat.card P = 9} :=
      { smul := fun g Q => ⟨MulAut.conj g • Q.1, (card_conj g Q.1).trans Q.2⟩
        one_smul := fun Q => Subtype.ext (by
          change MulAut.conj (1 : G) • Q.1 = Q.1; rw [map_one, one_smul])
        mul_smul := fun a b Q => Subtype.ext (by
          change MulAut.conj (a * b) • Q.1 = MulAut.conj a • MulAut.conj b • Q.1
          rw [map_mul, mul_smul]) }
    have : IsPretransitive G {P : Subgroup G // Nat.card P = 9} := by
      refine ⟨fun A B => ?_⟩
      obtain ⟨a, ha⟩ := conj A.1 A.2
      obtain ⟨b, hb⟩ := conj B.1 B.2
      refine ⟨b * a⁻¹, Subtype.ext ?_⟩
      change MulAut.conj (b * a⁻¹) • A.1 = B.1
      rw [ha, hb, ← mul_smul, ← map_mul, inv_mul_cancel_right]
    exact (thirtysix hG h).2.2.2

end General
end Arche.Developments.Treatises.Table2
