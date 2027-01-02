import Arche.Lessons.Nilpotent.FrattiniOfNormalSubgroups
import Arche.Lessons.Nilpotent.SevenCharacterisations
import Arche.Lessons.PGroups.FrattiniQuotient
import Mathlib.GroupTheory.Frattini
import Mathlib.Tactic

/-! The Frattini subgroup of a finite group is nilpotent, and the Frattini subgroup of a finite
nilpotent group is the product of those of its Sylow subgroups. -/

set_option autoImplicit false

namespace Arche.Lessons.Nilpotent.FrattiniOfFiniteGroups

open Subgroup SevenCharacterisations FrattiniOfNormalSubgroups

/-- grp.nilpotent.frattini-nilpotent.proof-frattini-argument-on-a-sylow-subgroup.
The Frattini subgroup of a finite group is nilpotent. -/
theorem frattiniArgumentOnASylowSubgroup (G : Type*) [Group G] [Finite G] :
    Group.IsNilpotent (frattini G) := by
  obtain ⟨k, p, hp⟩ := exists_listsPrimes (frattini G)
  -- it is enough that the Sylow subgroups of `F = Φ(G)` are normal
  refine ((cycleThroughSylowNormalisers (frattini G) p hp).1.out 5 1).1 ?_
  intro q hq P
  have : Fact q.Prime := ⟨hq⟩
  -- the Frattini argument: `G = N_G(P) F`; and `F` has no proper supplement
  have factor := P.normalizer_sup_eq_top
  have full := frattini_nongenerating factor
  have : ((P : Subgroup (frattini G)).map (frattini G).subtype).Normal :=
    normalizer_eq_top_iff.1 full
  exact this.of_map_subtype

section Product

variable {ι : Type*} [Finite ι] {K : ι → Type*} [∀ i, Group (K i)]

/-- A homomorphism with normal image carries `Φ(K)` into `Φ(G)`, for finite `K`. -/
theorem map_frattini_le {K G : Type*} [Group K] [Finite K] [Group G] (f : K →* G)
    [f.range.Normal] : (frattini K).map f ≤ frattini G := by
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  refine le_trans ?_ (frattini_normal_le f.range)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f.rangeRestrict x,
    frattini_le_comap_frattini_of_surjective f.rangeRestrict_surjective hx, rfl⟩

/-- The Frattini subgroup of a product of finitely many finite groups, coordinate by coordinate. -/
theorem mem_frattini_pi [∀ i, Finite (K i)] (x : ∀ i, K i) :
    x ∈ frattini (∀ i, K i) ↔ ∀ i, x i ∈ frattini (K i) := by
  classical
  constructor
  · intro hx i
    exact frattini_le_comap_frattini_of_surjective (φ := Pi.evalMonoidHom K i)
      (Function.surjective_eval i) hx
  · intro hx
    refine (pi_le_iff (H := fun i => frattini (K i)) (J := frattini (∀ i, K i))).2
      (fun i => ?_) ((mem_pi _).2 fun i _ => hx i)
    have : (MonoidHom.mulSingle K i).range.Normal := by
      refine ⟨?_⟩
      rintro _ ⟨a, rfl⟩ g
      refine ⟨g i * a * (g i)⁻¹, ?_⟩
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    exact map_frattini_le _

end Product

/-- The product of the quotient maps is onto with kernel `Φ(G)`. -/
theorem exists_quotient_equiv {k : ℕ} {G : Type*} [Group G] {K : Fin k → Type*}
    [∀ i, Group (K i)] (e : (∀ i, K i) ≃* G)
    (h : ∀ x, e x ∈ frattini G ↔ ∀ i, x i ∈ frattini (K i)) :
    Nonempty (G ⧸ frattini G ≃* ∀ i, K i ⧸ frattini (K i)) := by
  let f : G →* ∀ i, K i ⧸ frattini (K i) :=
    (MonoidHom.pi fun i => (QuotientGroup.mk' (frattini (K i))).comp (Pi.evalMonoidHom K i)).comp
      e.symm.toMonoidHom
  have onto : Function.Surjective f := fun y => by
    choose x hx using fun i => QuotientGroup.mk'_surjective (frattini (K i)) (y i)
    refine ⟨e x, funext fun i => ?_⟩
    change QuotientGroup.mk' _ (e.symm (e x) i) = _
    rw [e.symm_apply_apply, hx]
  have ker : f.ker = frattini G := by
    ext g
    obtain ⟨x, rfl⟩ := e.surjective g
    rw [h, MonoidHom.mem_ker, funext_iff]
    refine forall_congr' fun i => ?_
    change QuotientGroup.mk (e.symm (e x) i) = 1 ↔ _
    rw [e.symm_apply_apply, QuotientGroup.eq_one_iff]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)⟩

/-- grp.nilpotent.frattini-of-nilpotent.proof-split-over-the-sylow-subgroups.
`G` is finite and nilpotent, `p` lists the distinct primes that divide `|G|`, and `P i` is a Sylow
`p i`-subgroup. The Frattini subgroup is the product of the `Φ(P i)`, as an internal direct product;
`G/Φ(G)` is the direct product of the elementary abelian groups `P i/Φ(P i)`; and `Φ(G) = 1` exactly
if `G` is abelian of squarefree exponent. -/
theorem splitOverTheSylowSubgroups (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] {k : ℕ}
    (p : Fin k → ℕ) (hp : ListsPrimes G p) (P : ∀ i, Sylow (p i) G) :
    (∃ e : (∀ i, (P i : Subgroup G)) ≃* G,
      (∀ x, e x = (List.ofFn fun i => (x i : G)).prod) ∧
      ∀ x, e x ∈ frattini G ↔ ∀ i, x i ∈ frattini (P i : Subgroup G)) ∧
    (frattini G : Set G) = {g | ∃ x : ∀ i, (P i : Subgroup G),
      (∀ i, x i ∈ frattini (P i : Subgroup G)) ∧ g = (List.ofFn fun i => (x i : G)).prod} ∧
    (Nonempty (G ⧸ frattini G ≃* ∀ i, (P i : Subgroup G) ⧸ frattini (P i : Subgroup G)) ∧
      ∀ i, (∀ a b : (P i : Subgroup G) ⧸ frattini (P i : Subgroup G), a * b = b * a) ∧
        ∀ a : (P i : Subgroup G) ⧸ frattini (P i : Subgroup G), a ^ p i = 1) ∧
    (frattini G = ⊥ ↔ (∀ a b : G, a * b = b * a) ∧ Squarefree (Monoid.exponent G)) := by
  have (i : Fin k) : Fact (p i).Prime := ⟨hp.prime i⟩
  obtain ⟨-, -, e, he⟩ := (cycleThroughSylowNormalisers G p hp).2 inferInstance P
  -- `Φ` of the product is the product of the `Φ(P i)`
  have split (x : ∀ i, (P i : Subgroup G)) :
      e x ∈ frattini G ↔ ∀ i, x i ∈ frattini (P i : Subgroup G) := by
    rw [← mem_frattini_pi]
    constructor
    · intro h
      have := frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective h
      simpa using this
    · exact fun h => frattini_le_comap_frattini_of_surjective (φ := e.toMonoidHom) e.surjective h
  obtain ⟨q⟩ := exists_quotient_equiv e split
  -- each factor is elementary abelian
  have elem (i : Fin k) : (∀ a b : (P i : Subgroup G) ⧸ frattini (P i : Subgroup G),
      a * b = b * a) ∧ ∀ a : (P i : Subgroup G) ⧸ frattini (P i : Subgroup G), a ^ p i = 1 := by
    refine ⟨(PGroups.FrattiniQuotient.commGroup (P i).isPGroup).mul_comm, fun a => ?_⟩
    induction a using QuotientGroup.induction_on with | H g =>
    exact (QuotientGroup.eq_one_iff (g ^ p i)).2
      (PGroups.FrattiniQuotient.pow_mem_frattini (P i).isPGroup g)
  -- `Φ(G) = 1` exactly if every `Φ(P i)` is trivial
  have trivial_iff : frattini G = ⊥ ↔ ∀ i, frattini (P i : Subgroup G) = ⊥ := by
    classical
    constructor
    · intro h i
      refine (eq_bot_iff_forall _).2 fun a ha => ?_
      have := (split (Pi.mulSingle i a)).2 fun j => by
        by_cases hj : j = i
        · subst hj; simpa using ha
        · simp [hj, one_mem]
      rw [h, mem_bot, map_eq_one_iff e e.injective, Pi.mulSingle_eq_one_iff] at this
      exact this
    · intro h
      refine (eq_bot_iff_forall _).2 fun g hg => ?_
      obtain ⟨x, rfl⟩ := e.surjective g
      have := (split x).1 hg
      rw [map_eq_one_iff e e.injective]
      exact funext fun i => mem_bot.1 (h i ▸ this i)
  refine ⟨⟨e, he, split⟩, ?_, ⟨⟨q⟩, elem⟩, trivial_iff.trans ⟨fun h => ?_, fun h i => ?_⟩⟩
  · ext g
    constructor
    · intro hg
      obtain ⟨x, rfl⟩ := e.surjective g
      exact ⟨x, (split x).1 hg, he x⟩
    · rintro ⟨x, hx, rfl⟩
      exact he x ▸ (split x).2 hx
  · -- then each `P i` is elementary abelian
    have ab (i : Fin k) (a b : (P i : Subgroup G)) : a * b = b * a := by
      have := QuotientGroup.eq.1 ((elem i).1 a b)
      rw [h i, mem_bot, inv_mul_eq_one] at this
      exact this
    have ex (i : Fin k) (a : (P i : Subgroup G)) : a ^ p i = 1 := by
      have := (QuotientGroup.eq_one_iff (a ^ p i)).1 ((elem i).2 a)
      rwa [h i, mem_bot] at this
    constructor
    · intro a b
      obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      rw [← map_mul, ← map_mul]
      exact congrArg e (funext fun i => ab i _ _)
    · have sq : Squarefree (∏ i, p i) :=
        Finset.squarefree_prod_of_pairwise_isCoprime
          (fun i _ j _ hij => Nat.coprime_iff_isRelPrime.1
            ((Nat.coprime_primes (hp.prime i) (hp.prime j)).2 (hp.1.ne hij)))
          fun i _ => (hp.prime i).squarefree
      refine sq.squarefree_of_dvd (Monoid.exponent_dvd_of_forall_pow_eq_one fun g => ?_)
      obtain ⟨x, rfl⟩ := e.surjective g
      rw [← map_pow, map_eq_one_iff e e.injective]
      funext i
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
      change x i ^ _ = 1
      rw [hc, pow_mul, ex, one_pow]
  · -- conversely each `P i` is abelian of exponent dividing `p i`
    have ex (a : (P i : Subgroup G)) : a ^ p i = 1 := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.1 (P i).isPGroup a
      have dvd : p i ^ n ∣ Monoid.exponent G := by
        rw [← hn, ← Subgroup.orderOf_coe]; exact Monoid.order_dvd_exponent _
      have sq := h.2.squarefree_of_dvd dvd
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [orderOf_eq_one_iff.1 (hn.trans (pow_zero _)), one_pow]
      · rw [((Nat.squarefree_pow_iff (hp.prime i).ne_one hn0).1 sq).2, pow_one] at hn
        exact orderOf_dvd_iff_pow_eq_one.1 hn.dvd
    refine le_bot_iff.1 (PGroups.FrattiniQuotient.frattini_le (p := p i) ⊥
      (fun a => mem_bot.2 (ex a)) ?_)
    rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    exact mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (Subtype.ext (h.1 a b)))

end Arche.Lessons.Nilpotent.FrattiniOfFiniteGroups
