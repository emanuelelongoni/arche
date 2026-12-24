import Arche.Lessons.SmallSimple.Mathieu
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Transfer

/-!
# The Mathieu groups `M₁₁` and `M₁₂` are simple

The argument uses only the order and the transitivity of the two groups. So steps 1 and 2 are
stated for a group of order `7920` that acts faithfully and 2-transitively on eleven points, and
step 3 for a 4-transitive group on twelve points with a simple point stabiliser.
-/

namespace Arche.Lessons.SmallSimple.MathieuSimple

open MulAction Subgroup

section Actions
variable {G X : Type*} [Group G] [MulAction G X]

/-- A normal subgroup `N ≠ 1` of a doubly transitive group is transitive: some orbit of `N` has
two points `v ≠ w`, and an element that fixes `v` and sends `w` to `w'` maps orbits to orbits. -/
theorem normal_transitive [FaithfulSMul G X] [IsMultiplyPretransitive G X 2] (N : Subgroup G)
    [hN : N.Normal] (h : N ≠ ⊥) : IsPretransitive N X := by
  obtain ⟨n, hn, h1⟩ := N.bot_or_exists_ne_one.resolve_left h
  obtain ⟨v, hv⟩ : ∃ v : X, n • v ≠ v := by
    by_contra hc
    push Not at hc
    exact h1 (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun v => by rw [hc v, one_smul])
  have key : ∀ w' : X, ∃ m : N, m • v = w' := by
    intro w'
    by_cases hw : w' = v
    · exact ⟨1, by rw [hw, one_smul]⟩
    · obtain ⟨g, g1, g2⟩ := is_two_pretransitive_iff.1 ‹IsMultiplyPretransitive G X 2›
        hv.symm (Ne.symm hw)
      refine ⟨⟨g * n * g⁻¹, hN.conj_mem n hn g⟩, ?_⟩
      change (g * n * g⁻¹) • v = w'
      rw [mul_smul, mul_smul, inv_smul_eq_iff.2 g1.symm, g2]
  refine ⟨fun a b => ?_⟩
  obtain ⟨m, rfl⟩ := key a
  obtain ⟨m', rfl⟩ := key b
  exact ⟨m' * m⁻¹, by rw [mul_smul, inv_smul_smul]⟩

theorem card_dvd [IsPretransitive G X] [Nonempty X] : Nat.card X ∣ Nat.card G := by
  obtain ⟨v⟩ := ‹Nonempty X›
  rw [← index_stabilizer_of_transitive G v]
  exact index_dvd_card _

end Actions

/-! ### Step 1: the normaliser of a Sylow 11-subgroup -/

section Eleven
variable {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- A group of order `11` acts on the `11` points as a cycle of all points. -/
theorem cycle (hX : Nat.card X = 11) (P : Subgroup G) (hP : Nat.card P = 11) :
    IsPretransitive P X := by
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨v, hv⟩ : ∃ v : X, ¬ ∀ p : P, p • v = v := by
    by_contra hc
    push Not at hc
    have : Subsingleton P := ⟨fun p q => FaithfulSMul.eq_of_smul_eq_smul (α := X) fun v => by
      rw [hc v p, hc v q]⟩
    have := Nat.card_of_subsingleton (1 : P)
    omega
  have hdvd : (orbit P v).ncard ∣ 11 := by
    rw [← hP, ← index_stabilizer]
    exact index_dvd_card _
  rcases (Nat.dvd_prime (by norm_num)).1 hdvd with h | h
  · exfalso
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.1 h
    have hvw : v = w := by simpa [hw] using mem_orbit_self (M := P) v
    refine hv fun p => ?_
    have : p • v ∈ orbit P v := mem_orbit v p
    rw [hw] at this
    exact this.trans hvw.symm
  · have : orbit P v = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ, hX, h])
    exact isPretransitive_iff_orbit_eq_univ v |>.2 this

theorem comm_of_card {P : Subgroup G} (hP : Nat.card P = 11) {p q : G} (hp : p ∈ P)
    (hq : q ∈ P) : p * q = q * p := by
  have : IsCyclic P := isCyclic_of_prime_card hP
  let := IsCyclic.commGroup (α := P)
  exact congrArg Subtype.val (mul_comm (⟨p, hp⟩ : P) ⟨q, hq⟩)

/-- A permutation that commutes with the cycle is a power of it. In the notation of the prose:
the maps `z ↦ az + b` with `a = 1` are the elements of `P`. -/
theorem centraliser (hX : Nat.card X = 11) {P : Subgroup G} (hP : Nat.card P = 11) :
    centralizer (P : Set G) = P := by
  have := cycle hX P hP
  have : Nonempty X := (Nat.card_pos_iff.1 (by omega)).1
  refine le_antisymm (fun g hg => ?_) (fun g hg q hq => comm_of_card hP hq hg)
  obtain ⟨v⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := exists_smul_eq P v (g • v)
  have : g = p := FaithfulSMul.eq_of_smul_eq_smul (α := X) fun w => by
    obtain ⟨q, rfl⟩ := exists_smul_eq P v w
    change g • (q : G) • v = (p : G) • (q : G) • v
    change (p : G) • v = g • v at hp
    rw [smul_smul, ← mem_centralizer_iff.1 hg q q.2, mul_smul, ← hp, smul_smul, smul_smul,
      comm_of_card hP q.2 p.2]
  exact this ▸ p.2

variable [Finite G]

/-- The order of the normaliser of `P` is `11m` with `m ∣ 10`: an element `z ↦ az + b` of it acts
on `P` by the automorphism `a`, and the kernel of this action is `P`. -/
theorem normaliser_card (hX : Nat.card X = 11) {P : Subgroup G} (hP : Nat.card P = 11) :
    ∃ m, m ∣ 10 ∧ Nat.card (normalizer (P : Set G)) = 11 * m := by
  have hc : IsCyclic P := isCyclic_of_prime_card hP
  have hk : Nat.card P.normalizerMonoidHom.ker = 11 := by
    rw [normalizerMonoidHom_ker, centraliser hX hP,
      Nat.card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv, hP]
  refine ⟨P.normalizerMonoidHom.ker.index, ?_, ?_⟩
  · have := Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [hc.card_mulAut, hP, Nat.totient_prime (by norm_num)] at this
  · rw [← hk, card_mul_index]

theorem sylow_card (hG : Nat.card G = 7920) (P : Sylow 11 G) : Nat.card P = 11 := by
  have h : (7920 : ℕ).factorization 11 = 1 := by
    rw [show 7920 = 11 * 720 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_self (by norm_num),
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  rw [P.card_eq_multiplicity, hG, h, pow_one]

/-- Step 1: the normaliser of a Sylow `11`-subgroup has `55` elements. -/
theorem normaliser_55 (hG : Nat.card G = 7920) (hX : Nat.card X = 11) (P : Sylow 11 G) :
    Nat.card (normalizer (P : Set G)) = 55 := by
  obtain ⟨m, hm, h⟩ := normaliser_card hX (sylow_card hG P)
  have h1 := card_sylow_modEq_one 11 G
  have h2 := card_mul_index (normalizer (P : Set G))
  rw [← P.card_eq_index_normalizer, hG] at h2
  have h' : Nat.card (normalizer (P : Set G)) = 11 * m := h
  rw [h'] at h2 ⊢
  generalize Nat.card (Sylow 11 G) = s at h1 h2
  have h3 : m * s = 720 := by nlinarith
  have : m ≤ 10 := Nat.le_of_dvd (by norm_num) hm
  unfold Nat.ModEq at h1
  interval_cases m <;> omega

/-! ### Step 2: the group of degree eleven -/

/-- If `P` is its own normaliser in `N`, then `N` has a normal complement `K` of `P`; it consists
of the elements of order prime to `11` and so it is normal in `G`. As `K` is not transitive,
`K = 1`, and `|N| = 11`. -/
theorem card_of_self_normalising [IsMultiplyPretransitive G X 2] (hX : Nat.card X = 11)
    (P : Sylow 11 G) (hP : Nat.card P = 11) (N : Subgroup G) [hN : N.Normal]
    (hPN : (P : Subgroup G) ≤ N) (hself : N ⊓ normalizer (P : Set G) ≤ P) :
    Nat.card N = 11 := by
  have : Nonempty X := (Nat.card_pos_iff.1 (by omega)).1
  let R : Sylow 11 N := P.subtype hPN
  have hRP : (R : Subgroup N) = (P : Subgroup G).subgroupOf N := rfl
  have hR : normalizer (R : Set N) ≤ centralizer (R : Set N) := by
    intro g hg q hq
    have hgP : (g : G) ∈ (P : Subgroup G) := by
      refine hself ⟨g.2, mem_normalizer_iff.2 fun h => ?_⟩
      constructor
      · intro hh
        exact (mem_normalizer_iff.1 hg ⟨h, hPN hh⟩).1 hh
      · intro hh
        have hhN : h ∈ N := by
          have := hN.conj_mem _ (hPN hh) (g : G)⁻¹
          simpa [mul_assoc] using this
        exact (mem_normalizer_iff.1 hg ⟨h, hhN⟩).2 hh
    exact Subtype.ext (comm_of_card hP hq hgP)
  let K : Subgroup N := (MonoidHom.transferSylow R hR).ker
  have hRc : Nat.card R = 11 :=
    (Nat.card_congr (subgroupOfEquivOfLe hPN).toEquiv).trans hP
  have hK : ¬ 11 ∣ Nat.card K := MonoidHom.not_dvd_card_ker_transferSylow R hR
  have hmem : ∀ g : N, g ∈ K ↔ ¬ 11 ∣ orderOf g := by
    intro g
    constructor
    · intro hg h
      exact hK (h.trans (by simpa using orderOf_dvd_natCard (⟨g, hg⟩ : K)))
    · intro hg
      have h1 : orderOf (MonoidHom.transferSylow R hR g) ∣ 11 := by
        have := orderOf_dvd_natCard (MonoidHom.transferSylow R hR g)
        rwa [hRc] at this
      rcases (Nat.dvd_prime (by norm_num)).1 h1 with h | h
      · exact orderOf_eq_one_iff.1 h
      · exact absurd (h ▸ orderOf_map_dvd _ g) hg
  have hKn : (K.map N.subtype).Normal := by
    refine ⟨?_⟩
    rintro _ ⟨k, hk, rfl⟩ g
    refine ⟨⟨g * k * g⁻¹, hN.conj_mem _ k.2 g⟩, (hmem _).2 fun h => (hmem k).1 hk ?_, rfl⟩
    rw [← Subgroup.orderOf_coe] at h ⊢
    have e : orderOf (g * (k : G) * g⁻¹) = orderOf (k : G) :=
      orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective (k : G)
    exact e ▸ h
  have hbot : K = ⊥ := by
    by_contra hne
    have := normal_transitive (X := X) (K.map N.subtype)
      (fun h => hne ((map_eq_bot_iff_of_injective _ N.subtype_injective).1 h))
    have h := card_dvd (G := K.map N.subtype) (X := X)
    rw [hX, Nat.card_congr (K.equivMapOfInjective _ N.subtype_injective).toEquiv.symm] at h
    exact hK h
  have := (MonoidHom.ker_transferSylow_isComplement' R hR).card_mul_card
  change Nat.card K * Nat.card R = _ at this
  rw [← this, hbot, hRc, card_bot, one_mul]

/-- Steps 1 and 2: a group of order `7920` that is doubly transitive on eleven points is simple. -/
theorem simple_eleven [IsMultiplyPretransitive G X 2] (hG : Nat.card G = 7920)
    (hX : Nat.card X = 11) : IsSimpleGroup G := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have : Nonempty X := (Nat.card_pos_iff.1 (by omega)).1
  refine ⟨fun N hN => or_iff_not_imp_left.2 fun hne => ?_⟩
  have := normal_transitive (X := X) N hne
  have h11 : 11 ∣ Nat.card N := hX ▸ card_dvd (G := N) (X := X)
  -- `N` contains a Sylow 11-subgroup of `G`
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 11 h11
  have hzc : Nat.card (zpowers (z : G)) = 11 := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
  obtain ⟨P, hzP⟩ := (IsPGroup.of_card (p := 11) (n := 1) (by rw [hzc, pow_one])).exists_le_sylow
  have hP := sylow_card hG P
  have hPN : (P : Subgroup G) ≤ N := by
    rw [← Subgroup.eq_of_le_of_card_ge hzP (by rw [hzc]; exact hP.le), zpowers_le]
    exact z.2
  have h55 := normaliser_55 hG hX P
  -- the argument of Frattini
  have hF : normalizer (P : Set G) ⊔ N = ⊤ := P.normalizer_sup_eq_top' hPN
  let D : Subgroup G := N ⊓ normalizer (P : Set G)
  have hPD : (P : Subgroup G) ≤ D := le_inf hPN le_normalizer
  have hD : Nat.card D ∣ 55 := h55 ▸ card_dvd_of_le inf_le_right
  obtain ⟨k, hk⟩ : 11 ∣ Nat.card D := hP ▸ card_dvd_of_le hPD
  have hk5 : k ∣ 5 := by
    rw [hk] at hD
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) (show 11 * k ∣ 11 * 5 from hD)
  rcases (Nat.dvd_prime (by norm_num)).1 hk5 with rfl | rfl
  · -- `P` is its own normaliser in `N`
    exfalso
    have hDP : D = P :=
      (Subgroup.eq_of_le_of_card_ge hPD (by rw [hk]; exact hP.ge)).symm
    have hN11 := card_of_self_normalising hX P hP N hPN hDP.le
    have hNP : (P : Subgroup G) = N :=
      Subgroup.eq_of_le_of_card_ge hPN (by rw [hN11]; exact hP.ge)
    have : (P : Subgroup G).Normal := hNP ▸ hN
    have htop : normalizer (P : Set G) = ⊤ := normalizer_eq_top_iff.2 this
    rw [htop, card_top, hG] at h55
    omega
  · have hDn : D = normalizer (P : Set G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hk, h55])
    have hle : normalizer (P : Set G) ≤ N := hDn ▸ inf_le_left
    rwa [sup_eq_right.2 hle] at hF

end Eleven

/-! ### Step 3: the group of degree twelve -/

theorem exists_new {N : Type*} [Finite N] (h : Nat.card N = 12) (s : Finset N)
    (hs : s.card ≤ 4) : ∃ c, c ∉ s := by
  classical
  have := Fintype.ofFinite N
  by_contra hc
  push Not at hc
  have := Finset.card_le_card (fun c _ => hc c : Finset.univ ⊆ s)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h] at this
  omega

/-- Step 3: a 4-transitive group on twelve points whose point stabiliser is simple is simple. -/
theorem simple_twelve {G X : Type*} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [h4 : IsMultiplyPretransitive G X 4] (hX : Nat.card X = 12) (v : X)
    [hS : IsSimpleGroup (stabilizer G v)] : IsSimpleGroup G := by
  classical
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have : IsMultiplyPretransitive G X 2 := isMultiplyPretransitive_of_le (n := 4) (by norm_num)
    (by rw [hX]; norm_num)
  have : Nontrivial G := (stabilizer G v).subtype_injective.nontrivial
  refine ⟨fun N hN => or_iff_not_imp_left.2 fun hne => ?_⟩
  have := normal_transitive (X := X) N hne
  rcases (inferInstance : (N.subgroupOf (stabilizer G v)).Normal).eq_bot_or_eq_top with h | h
  · -- `N` meets the stabiliser in `1`: `n ↦ n(v)` is a bijection from `N` to the points
    exfalso
    have hinj : ∀ n ∈ N, ∀ m ∈ N, n • v = m • v → n = m := by
      intro n hn m hm e
      have hs : m⁻¹ * n ∈ stabilizer G v := by
        rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul]
      have : (⟨m⁻¹ * n, hs⟩ : stabilizer G v) ∈ N.subgroupOf (stabilizer G v) :=
        mul_mem (inv_mem hm) hn
      rw [h, mem_bot] at this
      exact (inv_mul_eq_one.1 (congrArg Subtype.val this)).symm
    have hbij : Function.Bijective (fun n : N => n • v) :=
      ⟨fun n m e => Subtype.ext (hinj n n.2 m m.2 e), exists_smul_eq N v⟩
    have hcard : Nat.card N = 12 := by rw [Nat.card_congr (Equiv.ofBijective _ hbij), hX]
    obtain ⟨a, ha⟩ := exists_new hcard {1} (by simp)
    obtain ⟨b, hb⟩ := exists_new hcard {1, a, a⁻¹} (Finset.card_le_three.trans (by norm_num))
    obtain ⟨c, hc⟩ := exists_new hcard {1, a, b, a * b} Finset.card_le_four
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hc
    have hab : a * b ≠ 1 := fun e => hb.2.2 (eq_inv_of_mul_eq_one_right e)
    have emb : ∀ d : N, d ≠ 1 → d ≠ a → d ≠ b →
        Function.Injective (fun i : Fin 4 => (![1, a, b, d] i) • v) := by
      intro d d1 d2 d3
      refine hbij.1.comp ?_
      intro i k e
      fin_cases i <;> fin_cases k <;> simp_all [eq_comm]
    obtain ⟨s, hs⟩ := exists_smul_eq G
      (⟨_, emb (a * b) hab (by simpa using hb.1) (by simpa using ha)⟩ : Fin 4 ↪ X)
      (⟨_, emb c hc.1 hc.2.1 hc.2.2.1⟩ : Fin 4 ↪ X)
    have hs' : ∀ i : Fin 4, s • (![1, a, b, a * b] i) • v = (![1, a, b, c] i) • v :=
      fun i => DFunLike.congr_fun hs i
    have s0 : s • v = v := by simpa using hs' 0
    have s1 : s • (a : G) • v = (a : G) • v := hs' 1
    have s2 : s • (b : G) • v = (b : G) • v := hs' 2
    have s3 : s • ((a : G) * b) • v = (c : G) • v := hs' 3
    -- the action of `s` on the points is its conjugation on `N`
    have conj : ∀ n ∈ N, ∀ m ∈ N, s • n • v = m • v → s * n * s⁻¹ = m := by
      intro n hn m hm e
      refine hinj _ (hN.conj_mem n hn s) m hm ?_
      rw [mul_smul, mul_smul, inv_smul_eq_iff.2 s0.symm, e]
    have ca := conj a a.2 a a.2 s1
    have cb := conj b b.2 b b.2 s2
    have cc := conj (a * b) (mul_mem a.2 b.2) c c.2 s3
    have : s * ((a : G) * b) * s⁻¹ = a * b := by
      calc s * ((a : G) * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
        _ = a * b := by rw [ca, cb]
    exact hc.2.2.2 (Subtype.ext (cc.symm.trans this))
  · -- `N` contains the stabiliser and is transitive
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨n, hn⟩ := exists_smul_eq N v (g • v)
    have hs : (n : G)⁻¹ * g ∈ stabilizer G v := by
      rw [mem_stabilizer_iff, mul_smul, ← hn]
      exact inv_smul_smul (n : G) v
    have : (⟨_, hs⟩ : stabilizer G v) ∈ N.subgroupOf (stabilizer G v) := h ▸ mem_top _
    have := mul_mem n.2 (show (n : G)⁻¹ * g ∈ N from this)
    rwa [mul_inv_cancel_left] at this

/-! ### The two groups -/

open Mathieu Extension

/-- `M₁₁` acts on its eleven points. -/
instance : MulAction M11 Ω11 where
  smul g p := ⟨(g : Equiv.Perm Pt) p, by
    by_contra h
    exact h (by rw [g.1.injective (M11_fixes g g.2 _ h)]; exact p.2)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : FaithfulSMul M11 Ω11 where
  eq_of_smul_eq_smul {g h} e := by
    refine Subtype.ext (Equiv.ext fun p => ?_)
    by_cases hp : p ∈ Ω11
    · exact congrArg Subtype.val (e ⟨p, hp⟩)
    · rw [M11_fixes g g.2 p hp, M11_fixes h h.2 p hp]

instance : IsMultiplyPretransitive M11 Ω11 4 := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨g, hg, h⟩ := M11_four.2 (fun i => (a i : Pt)) (fun i => (b i : Pt))
    (fun i k e => a.injective (Subtype.ext e)) (fun i k e => b.injective (Subtype.ext e))
    (fun i => (a i).2) (fun i => (b i).2)
  exact ⟨⟨g, hg⟩, DFunLike.ext _ _ fun i => Subtype.ext (h i)⟩

instance : IsMultiplyPretransitive M12 Pt 5 := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨g, hg, h⟩ := M12_five.2 a b a.injective b.injective (fun _ => trivial) (fun _ => trivial)
  exact ⟨⟨g, hg⟩, DFunLike.ext _ _ h⟩

theorem card_Pt : Nat.card Pt = 12 := by rw [Nat.card_eq_fintype_card, card_pt]

theorem simple_M11 : IsSimpleGroup M11 := by
  have hX : Nat.card Ω11 = 11 := by rw [Nat.card_coe_set_eq, ncard_Ω11]
  have : IsMultiplyPretransitive M11 Ω11 2 := isMultiplyPretransitive_of_le (n := 4)
    (by norm_num) (by rw [hX]; norm_num)
  exact simple_eleven (X := Ω11) card_M11 hX

theorem simple_M12 : IsSimpleGroup M12 := by
  have : IsMultiplyPretransitive M12 Pt 4 := isMultiplyPretransitive_of_le (n := 5)
    (by norm_num) (by rw [card_Pt]; norm_num)
  have hst : stabilizer M12 Pt.om' = M11.subgroupOf M12 := by
    ext g
    exact M12_stab g.2
  have := simple_M11
  have : IsSimpleGroup (stabilizer M12 Pt.om') := by
    rw [hst]
    exact (subgroupOfEquivOfLe M11_le).isSimpleGroup
  exact simple_twelve (X := Pt) card_Pt Pt.om'

/-- `grp.small-simple.mathieu-simple.proof`: the groups `M₁₁` and `M₁₂`, of the orders
`7920 = 2⁴·3²·5·11` and `95040 = 2⁶·3³·5·11`, are simple. -/
theorem mathieu_simple :
    (Nat.card M11 = 2 ^ 4 * 3 ^ 2 * 5 * 11 ∧ IsSimpleGroup M11) ∧
      (Nat.card M12 = 2 ^ 6 * 3 ^ 3 * 5 * 11 ∧ IsSimpleGroup M12) :=
  ⟨⟨card_M11, simple_M11⟩, ⟨card_M12, simple_M12⟩⟩

end Arche.Lessons.SmallSimple.MathieuSimple
