import Arche.Lessons.Catalogue.Sylow.OrderSixtySeveralSylowFive
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-! Certificates for worked solutions on normalisers of Sylow subgroups and on groups of
order 45 and 60. -/

namespace Arche.Lessons.Sol.L5.C9

universe u

open Subgroup Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Arche.Lessons.Catalogue.Sylow
open scoped Pointwise

local notation "S3" => Equiv.Perm (Fin 3)
local notation "A5" => alternatingGroup (Fin 5)

/-! ### Intersections with a subgroup -/

section Product
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- The product formula for two subgroups. -/
lemma card_product (P H : Subgroup G) :
    Nat.card ((P : Set G) * (H : Set G) : Set G) * Nat.card (P ⊓ H : Subgroup G) =
      Nat.card P * Nat.card H := by
  have horb : (QuotientGroup.mk '' (P : Set G) : Set (G ⧸ H)) =
      MulAction.orbit P ((1 : G) : G ⧸ H) := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨⟨g, hg⟩, ?_⟩
      change ((g * 1 : G) : G ⧸ H) = _
      rw [mul_one]
    · rintro ⟨g, rfl⟩
      refine ⟨g.1, g.2, ?_⟩
      change _ = ((g.1 * 1 : G) : G ⧸ H)
      rw [mul_one]
  have hstab : MulAction.stabilizer P ((1 : G) : G ⧸ H) = H.subgroupOf P := by
    ext g
    rw [MulAction.mem_stabilizer_iff, mem_subgroupOf]
    change ((g.1 * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) ↔ _
    rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
  have horbit : Nat.card (MulAction.orbit P ((1 : G) : G ⧸ H)) = H.relIndex P := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, hstab]; rfl
  have h1 := card_mul_eq_card_subgroup_mul_card_quotient H (P : Set G)
  rw [horb, horbit] at h1
  have h2 : Nat.card (P ⊓ H : Subgroup G) * H.relIndex P = Nat.card P := by
    have e : Nat.card (P ⊓ H : Subgroup G) = Nat.card (H.subgroupOf P) := by
      rw [inf_comm, ← subgroupOf_map_subtype,
        card_map_of_injective P.subtype_injective]
    rw [e]; exact card_mul_index (H.subgroupOf P)
  rw [h1, ← h2]; ring

/-- Step (3). -/
lemma index_eq (P H : Subgroup G) :
    (P.subgroupOf H).index * Nat.card P = Nat.card ((P : Set G) * (H : Set G) : Set G) := by
  have h := card_product P H
  have e : Nat.card (P ⊓ H : Subgroup G) = Nat.card (P.subgroupOf H) := by
    rw [← subgroupOf_map_subtype, card_map_of_injective H.subtype_injective]
  have m : Nat.card (P.subgroupOf H) * (P.subgroupOf H).index = Nat.card H := card_mul_index _
  rw [e, ← m] at h
  have pos : 0 < Nat.card (P.subgroupOf H) := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right pos ?_
  rw [h]; ring

end Product

/-- The order of a cyclic subgroup. -/
lemma card_zpowers_of_order {G : Type*} [Group G] (a : G) (n : ℕ) (h : orderOf a = n) :
    Nat.card (zpowers a) = n := by rw [Nat.card_zpowers, h]

/-- Atom `x.grp.sylow.normalisers-and-inheritance.11.solution`. -/
theorem intersection_argument :
    -- steps (1), (2), (3), (5), and the case of a normal `H`
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) (H : Subgroup G),
      IsPGroup p (P.toSubgroup ⊓ H : Subgroup G) ∧
      Nat.card ((P.toSubgroup : Set G) * (H : Set G) : Set G) *
          Nat.card (P.toSubgroup ⊓ H : Subgroup G) =
        Nat.card P.toSubgroup * Nat.card H ∧
      (P.toSubgroup.subgroupOf H).index * Nat.card P.toSubgroup =
        Nat.card ((P.toSubgroup : Set G) * (H : Set G) : Set G) ∧
      (¬ p ∣ (P.toSubgroup.subgroupOf H).index →
        ∃ Q : Sylow p H, Q.toSubgroup = P.toSubgroup.subgroupOf H) ∧
      (H.Normal → ((P.toSubgroup ⊔ H : Subgroup G) : Set G) = (P.toSubgroup : Set G) * (H : Set G) ∧
        ∃ Q : Sylow p H, Q.toSubgroup = P.toSubgroup.subgroupOf H)) ∧
    -- step (4) fails in `S₃`
    (∃ P : Sylow 2 S3, P.toSubgroup = zpowers (Equiv.swap 0 1) ∧
      (let H : Subgroup S3 := zpowers (Equiv.swap 0 2)
       Nat.card ((P.toSubgroup : Set S3) * (H : Set S3) : Set S3) = 4 ∧
       ¬ 4 ∣ Nat.card S3 ∧
       ¬ (Nat.card ((P.toSubgroup : Set S3) * (H : Set S3) : Set S3) / Nat.card P.toSubgroup ∣ 3) ∧
       P.toSubgroup ⊓ H = ⊥ ∧
       (¬ ∃ Q : Sylow 2 H, Q.toSubgroup = P.toSubgroup.subgroupOf H) ∧
       ¬ P.toSubgroup ≤ normalizer (H : Set S3) ∧ ¬ H ≤ normalizer (P.toSubgroup : Set S3))) := by
  constructor
  · intro G _ _ p _ P H
    have pg : IsPGroup p (P.toSubgroup ⊓ H : Subgroup G) := P.isPGroup.to_le inf_le_left
    have pg' : IsPGroup p (P.toSubgroup.subgroupOf H) :=
      P.isPGroup.comap_of_injective H.subtype H.subtype_injective
    have sy : ¬ p ∣ (P.toSubgroup.subgroupOf H).index →
        ∃ Q : Sylow p H, Q.toSubgroup = P.toSubgroup.subgroupOf H :=
      fun h => ⟨pg'.toSylow h, rfl⟩
    refine ⟨pg, card_product _ _, index_eq _ _, sy, fun hn => ⟨mul_normal _ _, sy ?_⟩⟩
    intro h
    have : H.Normal := hn
    have s : Nat.card ((P.toSubgroup : Set G) * (H : Set G) : Set G) =
        Nat.card (P.toSubgroup ⊔ H : Subgroup G) := by
      rw [← mul_normal]; rfl
    have i := index_eq P.toSubgroup H
    rw [s] at i
    have k := card_mul_index (P.toSubgroup.subgroupOf (P.toSubgroup ⊔ H))
    have l : Nat.card (P.toSubgroup.subgroupOf (P.toSubgroup ⊔ H)) = Nat.card P.toSubgroup :=
      Nat.card_congr (subgroupOfEquivOfLe le_sup_left).toEquiv
    rw [l, ← i, mul_comm] at k
    have e : (P.toSubgroup.subgroupOf (P.toSubgroup ⊔ H)).index =
        (P.toSubgroup.subgroupOf H).index := Nat.eq_of_mul_eq_mul_right Nat.card_pos k
    have dv : P.toSubgroup.relIndex (P.toSubgroup ⊔ H) ∣ P.toSubgroup.index :=
      relIndex_dvd_index_of_le le_sup_left
    change (P.toSubgroup.subgroupOf (P.toSubgroup ⊔ H)).index ∣ P.toSubgroup.index at dv
    rw [e] at dv
    exact P.not_dvd_index (h.trans dv)
  · have o1 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have o2 : orderOf (Equiv.swap (0 : Fin 3) 2) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have c1 := card_zpowers_of_order _ _ o1
    have c2 := card_zpowers_of_order _ _ o2
    have cS : Nat.card S3 = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    have pg : IsPGroup 2 (zpowers (Equiv.swap (0 : Fin 3) 1)) :=
      IsPGroup.of_card (n := 1) c1
    have nd : ¬ 2 ∣ (zpowers (Equiv.swap (0 : Fin 3) 1)).index := by
      have := card_mul_index (zpowers (Equiv.swap (0 : Fin 3) 1))
      rw [c1, cS] at this
      omega
    refine ⟨pg.toSylow nd, rfl, ?_⟩
    intro H
    change Nat.card ((zpowers (Equiv.swap (0 : Fin 3) 1) : Set S3) * (H : Set S3) : Set S3) = 4 ∧
      _ ∧ ¬ (Nat.card ((zpowers (Equiv.swap (0 : Fin 3) 1) : Set S3) * (H : Set S3) : Set S3) /
        Nat.card (zpowers (Equiv.swap (0 : Fin 3) 1)) ∣ 3) ∧
      zpowers (Equiv.swap (0 : Fin 3) 1) ⊓ H = ⊥ ∧
      (¬ ∃ Q : Sylow 2 H, Q.toSubgroup = (zpowers (Equiv.swap (0 : Fin 3) 1)).subgroupOf H) ∧
      ¬ zpowers (Equiv.swap (0 : Fin 3) 1) ≤ normalizer (H : Set S3) ∧
      ¬ H ≤ normalizer (zpowers (Equiv.swap (0 : Fin 3) 1) : Set S3)
    have mem2 : ∀ (a x : S3), orderOf a = 2 → x ∈ zpowers a → x = 1 ∨ x = a := by
      intro a x ha hx
      have hf : IsOfFinOrder a := isOfFinOrder_of_finite a
      rw [← hf.mem_powers_iff_mem_zpowers, hf.mem_powers_iff_mem_range_orderOf, ha] at hx
      rw [Finset.mem_image] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      rw [Finset.mem_range] at hn
      interval_cases n
      · exact Or.inl (pow_zero a)
      · exact Or.inr (pow_one a)
    have bot : zpowers (Equiv.swap (0 : Fin 3) 1) ⊓ H = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [mem_bot]
      rcases mem2 _ x o1 hx.1 with h | h
      · exact h
      rcases mem2 _ x o2 hx.2 with h' | h'
      · exact h'
      exact absurd (h.symm.trans h') (by decide)
    have four : Nat.card ((zpowers (Equiv.swap (0 : Fin 3) 1) : Set S3) * (H : Set S3) : Set S3)
        = 4 := by
      have f := card_product (zpowers (Equiv.swap (0 : Fin 3) 1)) H
      rw [bot, card_bot, mul_one, c1, c2] at f
      exact f
    refine ⟨four, by rw [cS]; decide, by rw [four, c1]; decide, bot, ?_, ?_, ?_⟩
    · rintro ⟨Q, hQ⟩
      have b : (zpowers (Equiv.swap (0 : Fin 3) 1)).subgroupOf H = ⊥ := by
        rw [← inf_subgroupOf_right, bot, bot_subgroupOf]
      have i : Q.toSubgroup.index = 2 := by
        rw [hQ, b, index_bot]; exact c2
      exact Q.not_dvd_index (by rw [i])
    · intro h
      have m := (mem_normalizer_iff.mp (h (mem_zpowers (Equiv.swap (0 : Fin 3) 1))))
        (Equiv.swap 0 2) |>.mp (mem_zpowers _)
      rcases mem2 _ _ o2 m with h' | h' <;> exact absurd h' (by decide)
    · intro h
      have m := (mem_normalizer_iff.mp (h (mem_zpowers (Equiv.swap (0 : Fin 3) 2))))
        (Equiv.swap 0 1) |>.mp (mem_zpowers _)
      rcases mem2 _ _ o1 m with h' | h' <;> exact absurd h' (by decide)

/-! ### The Frattini argument, line by line -/

lemma noNormalOfOrderTwo (K : Subgroup S3) (hK : Nat.card K = 2) : ¬ K.Normal := by
  intro n
  have h : ∀ a : S3, a * a = 1 → a ≠ 1 → ∃ g : S3, g * a * g⁻¹ ≠ a ∧ g * a * g⁻¹ ≠ 1 := by
    decide
  obtain ⟨⟨x, y, xy, hu⟩⟩ : Nonempty (∃ x y : K, x ≠ y ∧ {x, y} = (Set.univ : Set K)) :=
    ⟨Nat.card_eq_two_iff.mp hK⟩
  obtain ⟨a, ha⟩ : ∃ a : K, a ≠ 1 := by
    rcases eq_or_ne x 1 with h1 | h1
    · exact ⟨y, fun h2 => xy (h1.trans h2.symm)⟩
    · exact ⟨x, h1⟩
  have two : ∀ b : K, b = 1 ∨ b = a := by
    intro b
    have m : ∀ c : K, c = x ∨ c = y := fun c => by
      have : c ∈ ({x, y} : Set K) := by rw [hu]; trivial
      simpa using this
    rcases m b with hb | hb <;> rcases m a with ha' | ha' <;> rcases m 1 with h1 | h1 <;>
      simp_all
  have a1 : (a : S3) ≠ 1 := fun h' => ha (Subtype.ext h')
  have sq : (a : S3) * a = 1 := by
    have : orderOf a ∣ 2 := hK ▸ orderOf_dvd_natCard a
    have p := orderOf_dvd_iff_pow_eq_one.mp this
    rw [pow_two] at p
    exact congrArg Subtype.val p
  obtain ⟨g, g1, g2⟩ := h _ sq a1
  rcases two ⟨_, n.conj_mem _ a.2 g⟩ with e | e
  · exact g2 (congrArg Subtype.val e)
  · exact g1 (congrArg Subtype.val e)

/-- Atom `x.grp.sylow.normalisers-and-inheritance.12.solution`. -/
theorem frattini_lines :
    -- lines B, E, G, A, D
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G) [N.Normal]
      (P : Sylow p N),
      let P' : Subgroup G := P.toSubgroup.map N.subtype
      (∀ g : G, P'.map (MulAut.conj g).toMonoidHom ≤ N ∧
        Nat.card (P'.map (MulAut.conj g).toMonoidHom) = Nat.card P' ∧
        ∃ Q : Sylow p N, Q.toSubgroup.map N.subtype = P'.map (MulAut.conj g).toMonoidHom) ∧
      (∀ g : G, ∃ x ∈ N, P'.map (MulAut.conj g).toMonoidHom = P'.map (MulAut.conj x).toMonoidHom) ∧
      (∀ g x : G, P'.map (MulAut.conj g).toMonoidHom = P'.map (MulAut.conj x).toMonoidHom →
        x⁻¹ * g ∈ normalizer (P' : Set G)) ∧
      (∀ g : G, ∃ x ∈ N, ∃ y ∈ normalizer (P' : Set G), g = x * y) ∧
      (N : Set G) * (normalizer (P' : Set G) : Set G) = Set.univ ∧
      -- if `P` were normal in `G`, there would be nothing to prove
      (P'.Normal → normalizer (P' : Set G) = ⊤)) ∧
    -- line C: `P` need not be normal in `G`
    (∃ (N : Subgroup S3) (_ : N.Normal) (P : Sylow 2 N), ¬ (P.toSubgroup.map N.subtype).Normal) ∧
    -- line F: `P` need not be a Sylow subgroup of `G`
    (∃ (N : Subgroup (Multiplicative (ZMod 2))) (_ : N.Normal) (P : Sylow 2 N),
      ¬ ∃ Q : Sylow 2 (Multiplicative (ZMod 2)), Q.toSubgroup = P.toSubgroup.map N.subtype) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ p _ N _ P P'
    have le : P' ≤ N := map_subtype_le _
    have cl : ∀ g : G, P'.map (MulAut.conj g).toMonoidHom ≤ N := by
      intro g y hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact (inferInstance : N.Normal).conj_mem z (le hz) g
    have cc : ∀ g : G, Nat.card (P'.map (MulAut.conj g).toMonoidHom) = Nat.card P' :=
      fun g => card_map_of_injective (MulAut.conj g).injective
    have cP : Nat.card P' = Nat.card P := card_map_of_injective N.subtype_injective
    have E : ∀ g : G, ∃ Q : Sylow p N,
        Q.toSubgroup.map N.subtype = P'.map (MulAut.conj g).toMonoidHom := by
      intro g
      set R := P'.map (MulAut.conj g).toMonoidHom with hR
      have cR : Nat.card (R.subgroupOf N) = Nat.card P := by
        rw [Nat.card_congr (subgroupOfEquivOfLe (cl g)).toEquiv, cc, cP]
      have pg : IsPGroup p (R.subgroupOf N) :=
        ((P.isPGroup.map N.subtype).map _).comap_of_injective N.subtype N.subtype_injective
      obtain ⟨Q, hQ⟩ := pg.exists_le_sylow
      have e : R.subgroupOf N = Q.toSubgroup := by
        refine eq_of_le_of_card_ge hQ ?_
        have : Nat.card Q = Nat.card P := Nat.card_congr (Sylow.equiv Q P).toEquiv
        rw [cR]; exact this.le
      exact ⟨Q, by rw [← e, map_subgroupOf_eq_of_le (cl g)]⟩
    have Gl : ∀ g : G, ∃ x ∈ N,
        P'.map (MulAut.conj g).toMonoidHom = P'.map (MulAut.conj x).toMonoidHom := by
      intro g
      obtain ⟨Q, hQ⟩ := E g
      obtain ⟨x, hx⟩ := MulAction.exists_smul_eq N P Q
      refine ⟨x, x.2, ?_⟩
      rw [← hQ, ← hx]
      change (P.toSubgroup.map (MulAut.conj x).toMonoidHom).map N.subtype = _
      rw [map_map, map_map]
      rfl
    have Al : ∀ g x : G,
        P'.map (MulAut.conj g).toMonoidHom = P'.map (MulAut.conj x).toMonoidHom →
        x⁻¹ * g ∈ normalizer (P' : Set G) := by
      intro g x h
      have e : P'.map (MulAut.conj (x⁻¹ * g)).toMonoidHom = P' := by
        have : (MulAut.conj (x⁻¹ * g)).toMonoidHom =
            (MulAut.conj x⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom := by
          rw [map_mul]; rfl
        rw [this, ← map_map, h, map_map]
        have : (MulAut.conj x⁻¹).toMonoidHom.comp (MulAut.conj x).toMonoidHom = MonoidHom.id G := by
          ext y; simp [mul_assoc]
        rw [this, map_id]
      rw [mem_normalizer_iff]
      intro h'
      change h' ∈ P' ↔ (MulAut.conj (x⁻¹ * g)).toMonoidHom h' ∈ P'
      conv_rhs => rw [← e]
      exact (mem_map_iff_mem (f := (MulAut.conj (x⁻¹ * g)).toMonoidHom)
        (MulAut.conj (x⁻¹ * g)).injective).symm
    have D : ∀ g : G, ∃ x ∈ N, ∃ y ∈ normalizer (P' : Set G), g = x * y := by
      intro g
      obtain ⟨x, hx, h⟩ := Gl g
      exact ⟨x, hx, x⁻¹ * g, Al g x h, by group⟩
    refine ⟨fun g => ⟨cl g, cc g, E g⟩, Gl, Al, D, ?_, fun h => normalizer_eq_top_iff.mpr h⟩
    ext g
    simp only [Set.mem_univ, iff_true]
    obtain ⟨x, hx, y, hy, rfl⟩ := D g
    exact Set.mul_mem_mul hx hy
  · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := (⊤ : Subgroup S3))
    refine ⟨⊤, inferInstance, P, noNormalOfOrderTwo _ ?_⟩
    rw [card_map_of_injective (subtype_injective _)]
    have c : Nat.card (⊤ : Subgroup S3) = 2 ^ 1 * 3 := by
      rw [card_top, Nat.card_perm, Nat.card_fin]; rfl
    simpa using sylowCard (p := 2) (n := 1) (m := 3) c (by decide) P
  · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := (⊥ : Subgroup (Multiplicative (ZMod 2))))
    refine ⟨⊥, inferInstance, P, ?_⟩
    rintro ⟨Q, hQ⟩
    have b : P.toSubgroup.map (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype = ⊥ :=
      eq_bot_iff.mpr (map_subtype_le _)
    have i := Q.not_dvd_index
    rw [hQ, b, index_bot] at i
    exact i (by simp [Nat.card_eq_fintype_card])

/-- Atom `x.grp.sylow.normalisers-and-inheritance.13.solution`. -/
theorem missing_sentence (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) :
    let M : Subgroup G := normalizer (P.toSubgroup : Set G)
    (∀ Q : Sylow p G, Q.toSubgroup ≤ M →
      (∃ R : Sylow p M, R.toSubgroup = Q.toSubgroup.subgroupOf M) ∧ Q = P) ∧
    normalizer (M : Set G) = M := by
  intro M
  have PM : P.toSubgroup ≤ M := le_normalizer
  have only : ∀ Q : Sylow p G, Q.toSubgroup ≤ M → Q = P := by
    intro Q hQ
    have : (P.subtype PM).toSubgroup.Normal := by
      change (P.toSubgroup.subgroupOf M).Normal
      exact normal_in_normalizer
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq M (P.subtype PM) (Q.subtype hQ)
    have fix : x • P.subtype PM = P.subtype PM := by
      rw [Sylow.smul_eq_iff_mem_normalizer]
      have t : normalizer ((P.subtype PM).toSubgroup : Set M) = ⊤ := normalizer_eq_top_iff.mpr this
      change x ∈ normalizer ((P.subtype PM).toSubgroup : Set M)
      rw [t]; trivial
    exact Sylow.subtype_injective (hx.symm.trans fix)
  refine ⟨fun Q hQ => ⟨⟨Q.subtype hQ, rfl⟩, only Q hQ⟩, le_antisymm ?_ le_normalizer⟩
  intro g hg
  have le : (g • P).toSubgroup ≤ M := by
    intro y hy
    change y ∈ P.toSubgroup.map (MulAut.conj g).toMonoidHom at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (mem_normalizer_iff.mp hg z).mp (PM hz)
  exact Sylow.smul_eq_iff_mem_normalizer.mp (only _ le)

/-- Atom `x.grp.sylow.normalisers-and-inheritance.15.solution`. -/
theorem quotient_normaliser (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (N : Subgroup G) [N.Normal] (P : Sylow p G) :
    let f := QuotientGroup.mk' N
    normalizer ((P.toSubgroup.map f : Subgroup (G ⧸ N)) : Set (G ⧸ N)) =
        (normalizer (P.toSubgroup : Set G)).map f ∧
    (normalizer (P.toSubgroup : Set G) : Set G) * (N : Set G) =
      ((normalizer (P.toSubgroup : Set G) ⊔ N : Subgroup G) : Set G) ∧
    (normalizer (P.toSubgroup : Set G) ⊔ N).map f = (normalizer (P.toSubgroup : Set G)).map f ∧
    Nat.card (Sylow p (G ⧸ N)) = ((normalizer (P.toSubgroup : Set G)).map f).index ∧
    Nat.card (Sylow p (G ⧸ N)) = (normalizer (P.toSubgroup : Set G) ⊔ N).index := by
  intro f
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have ker : f.ker = N := QuotientGroup.ker_mk' N
  set K : Subgroup G := P.toSubgroup ⊔ N with hK
  have mapK : K.map f = P.toSubgroup.map f := by
    have : N.map f = ⊥ := by rw [Subgroup.map_eq_bot_iff, ker]
    rw [hK, Subgroup.map_sup, this, sup_bot_eq]
  have normal : normalizer ((P.toSubgroup.map f : Subgroup (G ⧸ N)) : Set (G ⧸ N)) =
      (normalizer (P.toSubgroup : Set G)).map f := by
    refine le_antisymm ?_ (le_normalizer_map f)
    intro y hy
    obtain ⟨g, rfl⟩ := hf y
    have conj : ∀ z ∈ P.toSubgroup, g * z * g⁻¹ ∈ K := by
      intro z hz
      have m : f (g * z * g⁻¹) ∈ P.toSubgroup.map f := by
        rw [map_mul, map_mul, map_inv]
        exact (mem_normalizer_iff.mp hy (f z)).mp (mem_map_of_mem f hz)
      rw [← mapK] at m
      have : g * z * g⁻¹ ∈ (K.map f).comap f := m
      rwa [comap_map_eq_self (by rw [ker]; exact le_sup_right)] at this
    have PK : P.toSubgroup ≤ K := le_sup_left
    have gPK : (g • P).toSubgroup ≤ K := by
      intro w hw
      change w ∈ P.toSubgroup.map (MulAut.conj g).toMonoidHom at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact conj z hz
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K (P.subtype PK) ((g • P).subtype gPK)
    rw [Sylow.smul_subtype] at hk
    have e : (k : G) • P = g • P := Sylow.subtype_injective hk
    have n : (k : G)⁻¹ * g ∈ normalizer (P.toSubgroup : Set G) := by
      have : ((k : G)⁻¹ * g) • P = P := by
        rw [mul_smul, ← e, inv_smul_smul]
      exact Sylow.smul_eq_iff_mem_normalizer.mp this
    have gm : g ∈ normalizer (P.toSubgroup : Set G) ⊔ N := by
      have km : (k : G) ∈ normalizer (P.toSubgroup : Set G) ⊔ N :=
        (sup_le (le_sup_of_le_left le_normalizer) le_sup_right :
          K ≤ normalizer (P.toSubgroup : Set G) ⊔ N) k.2
      have := mul_mem km (le_sup_left (b := N) n)
      rwa [mul_inv_cancel_left] at this
    have : f g ∈ (normalizer (P.toSubgroup : Set G) ⊔ N).map f := mem_map_of_mem f gm
    have nb : N.map f = ⊥ := by rw [Subgroup.map_eq_bot_iff, ker]
    rwa [Subgroup.map_sup, nb, sup_bot_eq] at this
  have nb : N.map f = ⊥ := by rw [Subgroup.map_eq_bot_iff, ker]
  have cnt : Nat.card (Sylow p (G ⧸ N)) = ((normalizer (P.toSubgroup : Set G)).map f).index := by
    rw [(P.mapSurjective hf).card_eq_index_normalizer]
    change (normalizer ((P.toSubgroup.map f : Subgroup (G ⧸ N)) : Set (G ⧸ N))).index = _
    rw [normal]
  refine ⟨normal, (mul_normal _ _).symm, by rw [Subgroup.map_sup, nb, sup_bot_eq], cnt, ?_⟩
  rw [cnt, index_map, ker, MonoidHom.range_eq_top.mpr hf, index_top, mul_one]

/-- Atom `x.grp.sylow.normalisers-and-inheritance.16.solution`. -/
theorem normaliser_and_normal (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (P : Sylow p G) :
    (∀ N : Subgroup G, N.Normal → normalizer (P.toSubgroup : Set G) ≤ N → N = ⊤) ∧
    (∀ N : Subgroup G, N.Normal → ¬ p ∣ N.index → P.toSubgroup ≤ N ∧
      (∃ Q : Sylow p N, Q.toSubgroup = P.toSubgroup.subgroupOf N) ∧
      (N : Set G) * (normalizer (P.toSubgroup : Set G) : Set G) = Set.univ) ∧
    (∀ H N : Subgroup G, normalizer (P.toSubgroup : Set G) ≤ H → N.Normal → H ≤ N → N = ⊤) := by
  have a : ∀ N : Subgroup G, N.Normal → normalizer (P.toSubgroup : Set G) ≤ N → N = ⊤ := by
    intro N _ h
    have e : normalizer (P.toSubgroup : Set G) ⊔ N = ⊤ :=
      Sylow.normalizer_sup_eq_top' P (le_normalizer.trans h)
    rwa [sup_eq_right.mpr h] at e
  refine ⟨a, fun N _ hN => ?_, fun H N h n le => a N n (h.trans le)⟩
  have le : P.toSubgroup ≤ N := by
    have pg : IsPGroup p (P.toSubgroup.map (QuotientGroup.mk' N)) := P.isPGroup.map _
    have c : Nat.card (P.toSubgroup.map (QuotientGroup.mk' N)) = 1 := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp pg
      have d := card_subgroup_dvd_card (P.toSubgroup.map (QuotientGroup.mk' N))
      rw [hk, ← index_eq_card] at d
      rcases k with _ | k
      · rw [hk, pow_zero]
      · exact absurd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans d) hN
    have := card_eq_one.mp c
    rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at this
  have e : normalizer (P.toSubgroup : Set G) ⊔ N = ⊤ := Sylow.normalizer_sup_eq_top' P le
  refine ⟨le, ⟨P.subtype le, rfl⟩, ?_⟩
  rw [← normal_mul, sup_comm, e, coe_top]

/-! ### Order 45 -/

lemma classify45 (G : Type*) [Group G] (hG : Nat.card G = 45) :
    (∀ a b : G, a * b = b * a) ∧
    (Nonempty (G ≃* Multiplicative (ZMod 45)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 15))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have n3 : Nat.card (Sylow 3 G) = 1 := SharedS04.values hG (by decide) (· = 1) (by decide)
  have n5 : Nat.card (Sylow 5 G) = 1 := SharedS04.values hG (by decide) (· = 1) (by decide)
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  obtain ⟨Q⟩ := Sylow.nonempty (p := 5) (G := G)
  have nP := normalOfOne n3 P
  have nQ := normalOfOne n5 Q
  have cP : Nat.card P.toSubgroup = 9 := by
    simpa using sylowCard (p := 3) (n := 2) (m := 5) (by rw [hG]; rfl) (by decide) P
  have cQ : Nat.card Q.toSubgroup = 5 := by
    simpa using sylowCard (p := 5) (n := 1) (m := 9) (by rw [hG]; rfl) (by decide) Q
  have dis : Disjoint P.toSubgroup Q.toSubgroup :=
    disjoint_of_coprime_natCard (by rw [cP, cQ]; decide)
  have comm : ∀ a b : G, a * b = b * a := by
    have pp : IsMulCommutative P.toSubgroup :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by rw [cP]; rfl)
    have qc : IsCyclic Q.toSubgroup := isCyclic_of_prime_card cQ
    have compl : P.toSubgroup.IsComplement' Q.toSubgroup :=
      isComplement'_of_card_mul_and_disjoint (by rw [cP, cQ, hG]) dis
    have gen : ∀ g : G, ∃ x ∈ P.toSubgroup, ∃ y ∈ Q.toSubgroup, g = x * y := by
      intro g
      obtain ⟨⟨x, y⟩, h⟩ := compl.2 g
      exact ⟨x, x.2, y, y.2, h.symm⟩
    have cp : ∀ x ∈ P.toSubgroup, ∀ x' ∈ P.toSubgroup, Commute x x' := by
      intro x hx x' hx'
      exact congrArg Subtype.val (pp.is_comm.comm ⟨x, hx⟩ ⟨x', hx'⟩)
    have cq : ∀ y ∈ Q.toSubgroup, ∀ y' ∈ Q.toSubgroup, Commute y y' := by
      intro y hy y' hy'
      let _ := qc.commGroup
      exact congrArg Subtype.val (mul_comm (⟨y, hy⟩ : Q.toSubgroup) ⟨y', hy'⟩)
    have pq : ∀ x ∈ P.toSubgroup, ∀ y ∈ Q.toSubgroup, Commute x y :=
      fun x hx y hy => commute_of_normal_of_disjoint _ _ nP nQ dis x y hx hy
    intro a b
    obtain ⟨x, hx, y, hy, rfl⟩ := gen a
    obtain ⟨x', hx', y', hy', rfl⟩ := gen b
    exact (((cp x hx x' hx').mul_right (pq x hx y' hy')).mul_left
      ((pq x' hx' y hy).symm.mul_right (cq y hy y' hy'))).eq
  refine ⟨comm, ?_⟩
  by_cases cyc : IsCyclic G
  · exact Or.inl ⟨(hG ▸ zmodCyclicMulEquiv cyc).symm⟩
  refine Or.inr ?_
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [hG]; decide)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; decide)
  have e15 : ∀ x : G, x ^ 15 = 1 := by
    intro x
    apply orderOf_dvd_iff_pow_eq_one.mp
    have d : orderOf x ∣ 45 := hG ▸ orderOf_dvd_natCard x
    have n45 : orderOf x ≠ 45 := fun h =>
      cyc (isCyclic_of_orderOf_eq_card x (by rw [h, hG]))
    have n9 : orderOf x ≠ 9 := by
      intro h
      have c : Commute x z := comm x z
      have : orderOf (x * z) = 45 := by
        rw [c.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [h, hz]; decide), h, hz]
      exact cyc (isCyclic_of_orderOf_eq_card (x * z) (by rw [this, hG]))
    have m : orderOf x ∈ Nat.divisors 45 := Nat.mem_divisors.mpr ⟨d, by decide⟩
    have l : ∀ n ∈ Nat.divisors 45, n ≠ 45 → n ≠ 9 → n ∣ 15 := by decide
    exact l _ m n45 n9
  set c := b * z with hc
  have oc : orderOf c = 15 := by
    have : Commute b z := comm b z
    rw [this.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hb, hz]; decide), hb, hz]
  have cC : Nat.card (zpowers c) = 15 := by rw [Nat.card_zpowers, oc]
  have iC : (zpowers c).index = 3 := by
    have := card_mul_index (zpowers c)
    rw [cC, hG] at this; omega
  have nC : (zpowers c).Normal :=
    ⟨fun n hn g => by rw [comm g n, mul_inv_cancel_right]; exact hn⟩
  obtain ⟨a, ha⟩ : ∃ a : G, a ∉ zpowers c := by
    by_contra h
    push Not at h
    have : zpowers c = ⊤ := (eq_top_iff' _).mpr h
    rw [this, index_top] at iC
    omega
  set u := a ^ 5 with hu
  have u3 : u ^ 3 = 1 := by rw [hu, ← pow_mul]; exact e15 a
  have uC : u ∉ zpowers c := by
    intro h
    have h3 : a ^ 3 ∈ zpowers c := iC ▸ pow_index_mem (zpowers c) a
    have h10 : a ^ 10 ∈ zpowers c := by
      have : a ^ 10 = u ^ 2 := by rw [hu, ← pow_mul]
      rw [this]; exact pow_mem h 2
    have : a = a ^ 10 * ((a ^ 3) ^ 3)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← pow_mul, ← pow_succ']
    exact ha (this ▸ mul_mem h10 (inv_mem (pow_mem h3 3)))
  have ou : orderOf u = 3 := orderOf_eq_prime u3 (fun h => uC (h ▸ one_mem _))
  have cU : Nat.card (zpowers u) = 3 := by rw [Nat.card_zpowers, ou]
  have disj : Disjoint (zpowers u) (zpowers c) := by
    rw [disjoint_def]
    intro x xu xc
    by_contra x1
    have d : orderOf (⟨x, xu⟩ : zpowers u) ∣ 3 := cU ▸ orderOf_dvd_natCard _
    rw [orderOf_mk] at d
    have o3 : orderOf x = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp d with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) x1
      · exact h
    have : zpowers x = zpowers u :=
      eq_of_le_of_card_ge (zpowers_le.mpr xu) (by rw [cU, Nat.card_zpowers, o3])
    have : u ∈ zpowers x := this ▸ mem_zpowers u
    exact uC ((zpowers_le.mpr xc) this)
  have compl : (zpowers u).IsComplement' (zpowers c) :=
    isComplement'_of_card_mul_and_disjoint (by rw [cU, cC, hG]) disj
  let m : zpowers u × zpowers c →* G :=
    MonoidHom.noncommCoprod (zpowers u).subtype (zpowers c).subtype
      (fun _ _ => comm _ _)
  have bij : Function.Bijective m := compl
  let e : G ≃* zpowers u × zpowers c := (MulEquiv.ofBijective m bij).symm
  let e1 : zpowers u ≃* Multiplicative (ZMod 3) :=
    (cU ▸ zmodCyclicMulEquiv (G := zpowers u) inferInstance).symm
  let e2 : zpowers c ≃* Multiplicative (ZMod 15) :=
    (cC ▸ zmodCyclicMulEquiv (G := zpowers c) inferInstance).symm
  exact ⟨e.trans (e1.prodCongr e2)⟩

/-- Atom `x.grp.sylow.normalisers-and-inheritance.17.solution`. -/
theorem groups_of_order_45 :
    (∀ (G : Type*) [Group G], Nat.card G = 45 →
      (∀ a b : G, a * b = b * a) ∧
      (Nonempty (G ≃* Multiplicative (ZMod 45)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 15)))) ∧
    Nat.card (Multiplicative (ZMod 45)) = 45 ∧
    Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 15)) = 45 ∧
    IsEmpty (Multiplicative (ZMod 45) ≃* Multiplicative (ZMod 3) × Multiplicative (ZMod 15)) := by
  refine ⟨fun G _ h => classify45 G h, by simp, by simp, ⟨fun e => ?_⟩⟩
  have h : ∀ y : Multiplicative (ZMod 3) × Multiplicative (ZMod 15), y ^ 15 = 1 := by decide
  have : (Multiplicative.ofAdd (1 : ZMod 45)) ^ 15 = 1 := by
    apply e.injective
    rw [map_pow, h, map_one e]
  exact absurd this (by decide)

/-! ### Order 60 -/

section Sixty
variable {G : Type*} [Group G] [Finite G]

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Sylow subgroups of order four meeting pairwise trivially. -/
lemma card_union (c4 : ∀ P : Sylow 2 G, Nat.card P = 4)
    (triv : ∀ P Q : Sylow 2 G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥) :
    (⋃ P : Sylow 2 G, (P : Set G)).ncard = 1 + Nat.card (Sylow 2 G) * 3 := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Sylow 2 G)
  let T : Sylow 2 G → Finset G := fun P => (Set.toFinite ((P : Set G) \ {1})).toFinset
  have cT : ∀ P, (T P).card = 3 := by
    intro P
    rw [← Set.ncard_eq_toFinset_card, Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ (P : Set G)
      from one_mem P.toSubgroup)]
    have : (P : Set G).ncard = 4 := by
      rw [← Nat.card_coe_set_eq]; exact c4 P
    omega
  have pd : (↑(Finset.univ : Finset (Sylow 2 G)) : Set (Sylow 2 G)).PairwiseDisjoint T := by
    intro P _ Q _ ne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hP hQ
    simp only [T, Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff] at hP hQ
    have : x ∈ P.toSubgroup ⊓ Q.toSubgroup := ⟨hP.1, hQ.1⟩
    rw [triv P Q ne, mem_bot] at this
    exact hP.2 this
  have U : (⋃ P : Sylow 2 G, (P : Set G)) = ↑(insert 1 (Finset.univ.biUnion T)) := by
    ext x
    simp only [Set.mem_iUnion, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_univ,
      Set.mem_univ, Set.iUnion_true, Set.mem_insert_iff, T, Set.Finite.coe_toFinset,
      Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, hP⟩
      rcases eq_or_ne x 1 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨P, hP, h⟩
    · rintro (h | ⟨P, hP, -⟩)
      · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
        exact ⟨P, h ▸ one_mem P.toSubgroup⟩
      · exact ⟨P, hP⟩
  have one : (1 : G) ∉ Finset.univ.biUnion T := by
    simp [T]
  rw [U, Set.ncard_coe_finset, Finset.card_insert_of_notMem one, Finset.card_biUnion pd,
    Finset.sum_congr rfl (fun P _ => cT P), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul]
  omega

end Sixty

/-- Atom `x.grp.sylow.order-60-and-168.01.solution`. -/
theorem counting_in_sixty (G : Type*) [Group G] (hG : Nat.card G = 60)
    (n5 : Nat.card (Sylow 5 G) = 6) (n3 : Nat.card (Sylow 3 G) = 10) :
    {g : G | orderOf g = 5}.ncard = 24 ∧ {g : G | orderOf g = 3}.ncard = 20 ∧
    {g : G | orderOf g ≠ 3 ∧ orderOf g ≠ 5}.ncard = 16 ∧
    (Nat.card (Sylow 2 G) = 5 →
      (∀ P Q : Sylow 2 G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥) →
      (⋃ P : Sylow 2 G, (P : Set G)).ncard = 16 ∧
      (⋃ P : Sylow 2 G, (P : Set G)) = {g : G | orderOf g ≠ 3 ∧ orderOf g ≠ 5} ∧
      (∀ g : G, orderOf g ∈ ({1, 2, 3, 4, 5} : Finset ℕ)) ∧
      (∀ g : G, orderOf g ≠ 6 ∧ orderOf g ≠ 10 ∧ orderOf g ≠ 15)) ∧
    (Nat.card (Sylow 2 G) = 15 →
      ¬ ∀ P Q : Sylow 2 G, P ≠ Q → P.toSubgroup ⊓ Q.toSubgroup = ⊥) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have e5 : {g : G | orderOf g = 5}.ncard = 24 := by
    rw [elementsOfOrder (p := 5) (fun P => by
      simpa using sylowCard (p := 5) (n := 1) (m := 12) (by rw [hG]; rfl) (by decide) P), n5]
  have e3 : {g : G | orderOf g = 3}.ncard = 20 := by
    rw [elementsOfOrder (p := 3) (fun P => by
      simpa using sylowCard (p := 3) (n := 1) (m := 20) (by rw [hG]; rfl) (by decide) P), n3]
  have rest : {g : G | orderOf g ≠ 3 ∧ orderOf g ≠ 5}.ncard = 16 := by
    have d : Disjoint {g : G | orderOf g = 5} {g : G | orderOf g = 3} := by
      rw [Set.disjoint_left]
      intro x (h : orderOf x = 5) (h' : orderOf x = 3)
      omega
    have u := Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _)
    have c : {g : G | orderOf g ≠ 3 ∧ orderOf g ≠ 5} =
        ({g : G | orderOf g = 5} ∪ {g : G | orderOf g = 3})ᶜ := by
      ext x; simp [and_comm]
    have s := Set.ncard_add_ncard_compl ({g : G | orderOf g = 5} ∪ {g : G | orderOf g = 3})
    rw [c]; omega
  have c4 : ∀ P : Sylow 2 G, Nat.card P = 4 := fun P => by
    simpa using sylowCard (p := 2) (n := 2) (m := 15) (by rw [hG]; rfl) (by decide) P
  have sub : (⋃ P : Sylow 2 G, (P : Set G)) ⊆ {g : G | orderOf g ≠ 3 ∧ orderOf g ≠ 5} := by
    intro x hx
    obtain ⟨P, hP⟩ := Set.mem_iUnion.mp hx
    have d : orderOf (⟨x, hP⟩ : P.toSubgroup) ∣ 4 := by
      have := orderOf_dvd_natCard (⟨x, hP⟩ : P.toSubgroup)
      rwa [c4 P] at this
    rw [orderOf_mk] at d
    constructor <;> intro h <;> rw [h] at d <;> omega
  refine ⟨e5, e3, rest, fun n2 triv => ?_, fun n2 triv => ?_⟩
  · have u : (⋃ P : Sylow 2 G, (P : Set G)).ncard = 16 := by rw [card_union c4 triv, n2]
    have eq : (⋃ P : Sylow 2 G, (P : Set G)) = {g : G | orderOf g ≠ 3 ∧ orderOf g ≠ 5} :=
      Set.eq_of_subset_of_ncard_le sub (by rw [u, rest]) (Set.toFinite _)
    have ords : ∀ g : G, orderOf g ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
      intro g
      by_cases h : orderOf g ≠ 3 ∧ orderOf g ≠ 5
      · have m : g ∈ (⋃ P : Sylow 2 G, (P : Set G)) := by rw [eq]; exact h
        obtain ⟨P, hP⟩ := Set.mem_iUnion.mp m
        have d : orderOf (⟨g, hP⟩ : P.toSubgroup) ∣ 4 := by
          have := orderOf_dvd_natCard (⟨g, hP⟩ : P.toSubgroup)
          rwa [c4 P] at this
        rw [orderOf_mk] at d
        have l : ∀ n ∈ Nat.divisors 4, n ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
        exact l _ (Nat.mem_divisors.mpr ⟨d, by decide⟩)
      · rcases not_and_or.mp h with h | h <;> rw [not_not.mp h] <;> decide
    refine ⟨u, eq, ords, fun g => ?_⟩
    have := ords g
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · have u := card_union c4 triv
    rw [n2] at u
    have le := Set.ncard_le_ncard sub (Set.toFinite _)
    omega

/-! #### True or false -/

lemma dihedral30 : Nat.card (DihedralGroup 30) = 60 := by
  rw [DihedralGroup.nat_card]

lemma notSimple60 (G : Type*) [Group G] (hG : Nat.card G = 60) (h : ¬ IsSimpleGroup G) :
    ∃ H : Subgroup G, Nat.card H = 5 ∧ H.Normal ∧ ∀ K : Subgroup G, Nat.card K = 5 → K = H :=
  (OrderSixtySeveralSylowFive.severalSylowFive.1 G hG).2.1 h

lemma normalThree (G : Type*) [Group G] (hG : Nat.card G = 60) (N : Subgroup G) (nN : N.Normal)
    (cN : Nat.card N = 3) : ∃! K : Subgroup G, Nat.card K = 5 := by
  have ns : ¬ IsSimpleGroup G := by
    intro s
    have := nN
    rcases s.eq_bot_or_eq_top_of_normal N with h | h
    · rw [h, card_bot] at cN; omega
    · rw [h, card_top, hG] at cN; omega
  obtain ⟨H, h5, -, u⟩ := notSimple60 G hG ns
  exact ⟨H, h5, u⟩

/-- Atom `x.grp.sylow.order-60-and-168.02.solution`. -/
theorem true_or_false :
    -- (a)
    (∀ (G : Type u) [Group G], Nat.card G = 60 → ¬ IsSimpleGroup G →
      ∃ H : Subgroup G, Nat.card H = 5 ∧ H.Normal) ∧
    -- (b)
    (Nat.card A5 = 60 ∧ Nat.card (Sylow 5 A5) = 6 ∧
      ∀ H : Subgroup A5, Nat.card H = 5 → ¬ H.Normal) ∧
    -- (c)
    (∀ (G : Type u) [Group G], Nat.card G = 60 → ∀ N : Subgroup G, N.Normal → Nat.card N = 3 →
      ∃! K : Subgroup G, Nat.card K = 5) ∧
    -- (d), with both witnesses
    (Nat.card (DihedralGroup 30) = 60 ∧ (∃! K : Subgroup (DihedralGroup 30), Nat.card K = 5) ∧
      ¬ ∀ a b : DihedralGroup 30, a * b = b * a) ∧
    (Nat.card (alternatingGroup (Fin 4) × Multiplicative (ZMod 5)) = 60 ∧
      (∃! K : Subgroup (alternatingGroup (Fin 4) × Multiplicative (ZMod 5)), Nat.card K = 5) ∧
      ¬ ∀ a b : alternatingGroup (Fin 4) × Multiplicative (ZMod 5), a * b = b * a) := by
  refine ⟨fun G _ hG h => ?_, ⟨SharedS04AlternatingFive.cardA5, SharedS04AlternatingFive.sixA5,
    ?_⟩, fun G _ hG => normalThree G hG, ?_, ?_⟩
  · obtain ⟨H, h5, n, -⟩ := notSimple60 G hG h
    exact ⟨H, h5, n⟩
  · intro H h5 n
    have s : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
    have := n
    rcases s.eq_bot_or_eq_top_of_normal H with h | h
    · rw [h, card_bot] at h5; omega
    · rw [h, card_top, SharedS04AlternatingFive.cardA5] at h5; omega
  · have o : orderOf (DihedralGroup.r 10 : DihedralGroup 30) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    have conj : ∀ g : DihedralGroup 30, g * DihedralGroup.r 10 * g⁻¹ = DihedralGroup.r 10 ∨
        g * DihedralGroup.r 10 * g⁻¹ = (DihedralGroup.r 10)⁻¹ := by decide
    have nN : (zpowers (DihedralGroup.r 10 : DihedralGroup 30)).Normal := by
      constructor
      intro n hn g
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hn
      rw [← conj_zpow]
      apply zpow_mem
      rcases conj g with h | h <;> rw [h]
      · exact mem_zpowers _
      · exact inv_mem (mem_zpowers _)
    refine ⟨dihedral30, normalThree _ dihedral30 (zpowers (DihedralGroup.r 10 : DihedralGroup 30)) nN (by rw [Nat.card_zpowers, o]), fun h => ?_⟩
    exact absurd (h (DihedralGroup.sr 0) (DihedralGroup.r 1)) (by decide)
  · have c4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    have c : Nat.card (alternatingGroup (Fin 4) × Multiplicative (ZMod 5)) = 60 := by
      rw [Nat.card_prod, c4]; simp
    refine ⟨c, ?_, fun h => ?_⟩
    · let K0 : Subgroup (alternatingGroup (Fin 4) × Multiplicative (ZMod 5)) :=
        (MonoidHom.fst _ _).ker
      have e : K0 = (MonoidHom.inr (alternatingGroup (Fin 4)) (Multiplicative (ZMod 5))).range := by
        ext ⟨x, y⟩
        constructor
        · intro h
          exact ⟨y, Prod.ext (Eq.symm h) rfl⟩
        · rintro ⟨w, hw⟩
          exact (congrArg Prod.fst hw).symm
      have cK : Nat.card K0 = 5 := by
        rw [e, ← Nat.card_congr (MonoidHom.ofInjective (f := MonoidHom.inr
          (alternatingGroup (Fin 4)) (Multiplicative (ZMod 5)))
          (fun _ _ h => congrArg Prod.snd h)).toEquiv]
        simp
      refine ⟨K0, cK, fun K hK => ?_⟩
      have le : K ≤ K0 := by
        intro x hx
        have d5 : orderOf (⟨x, hx⟩ : K) ∣ 5 := by
          have t := orderOf_dvd_natCard (⟨x, hx⟩ : K)
          rwa [hK] at t
        rw [orderOf_mk] at d5
        have a : orderOf x.1 ∣ 5 := (orderOf_map_dvd (MonoidHom.fst _ _) x).trans d5
        have b : orderOf x.1 ∣ 12 := by
          have t := orderOf_dvd_natCard x.1
          rwa [c4] at t
        have : orderOf x.1 ∣ 1 := Nat.dvd_gcd a b
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp this)
      exact eq_of_le_of_card_ge le (by rw [cK, hK])
    · have nc : ¬ ∀ a b : alternatingGroup (Fin 4), a * b = b * a := by decide
      exact nc fun a b => congrArg Prod.fst (h (a, 1) (b, 1))

/-! #### The action of `A₅` on its Sylow 5-subgroups -/

lemma normaliser_ten (P : Sylow 5 A5) :
    Nat.card (normalizer (P.toSubgroup : Set A5)) = 10 := by
  have m := card_mul_index (normalizer (P.toSubgroup : Set A5))
  have i : (normalizer (P.toSubgroup : Set A5)).index = 6 :=
    P.card_eq_index_normalizer.symm.trans SharedS04AlternatingFive.sixA5
  rw [i, SharedS04AlternatingFive.cardA5] at m
  omega

lemma card5 (P : Sylow 5 A5) : Nat.card P.toSubgroup = 5 := by
  simpa using sylowCard (p := 5) (n := 1) (m := 12)
    (by rw [SharedS04AlternatingFive.cardA5]; rfl) (by decide) P

lemma five_mem (P : Sylow 5 A5) (x : A5) (hx : orderOf x = 5)
    (hn : x ∈ normalizer (P.toSubgroup : Set A5)) : x ∈ P.toSubgroup := by
  have pg : IsPGroup 5 (zpowers x) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx]; rfl)
  have e := pg.inf_normalizer_sylow P
  have m : x ∈ zpowers x ⊓ normalizer (P.toSubgroup : Set A5) := ⟨mem_zpowers x, hn⟩
  exact (e.le m).2

set_option maxRecDepth 100000 in
lemma no_ten : ∀ g : A5, g ^ 10 = 1 → g ^ 5 = 1 ∨ g ^ 2 = 1 := by decide +kernel

/-- The elements of each order in the normaliser of a Sylow 5-subgroup. -/
lemma in_normaliser (P : Sylow 5 A5) :
    {x : A5 | x ∈ normalizer (P.toSubgroup : Set A5) ∧ orderOf x = 5}.ncard = 4 ∧
    {x : A5 | x ∈ normalizer (P.toSubgroup : Set A5) ∧ orderOf x = 2}.ncard = 5 := by
  have o5 : ∀ x ∈ P.toSubgroup, x ≠ 1 → orderOf x = 5 := by
    intro x hx x1
    have d : orderOf (⟨x, hx⟩ : P.toSubgroup) ∣ 5 := by
      have t := orderOf_dvd_natCard (⟨x, hx⟩ : P.toSubgroup)
      rwa [card5 P] at t
    rw [orderOf_mk] at d
    rcases (Nat.dvd_prime (by decide)).mp d with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) x1
    · exact h
  have e5 : {x : A5 | x ∈ normalizer (P.toSubgroup : Set A5) ∧ orderOf x = 5} =
      (P.toSubgroup : Set A5) \ {1} := by
    ext x
    constructor
    · rintro ⟨hn, hx⟩
      refine ⟨five_mem P x hx hn, fun h => ?_⟩
      rw [Set.mem_singleton_iff.mp h, orderOf_one] at hx
      omega
    · rintro ⟨hx, x1⟩
      exact ⟨le_normalizer hx, o5 x hx x1⟩
  have c4 : ((P.toSubgroup : Set A5) \ {1}).ncard = 4 := by
    rw [Set.ncard_sdiff_singleton_of_mem (show (1 : A5) ∈ (P.toSubgroup : Set A5) from one_mem _)]
    have : (P.toSubgroup : Set A5).ncard = 5 := by
      rw [← Nat.card_coe_set_eq]; exact card5 P
    omega
  refine ⟨e5 ▸ c4, ?_⟩
  have e2 : {x : A5 | x ∈ normalizer (P.toSubgroup : Set A5) ∧ orderOf x = 2} =
      (normalizer (P.toSubgroup : Set A5) : Set A5) \ (P.toSubgroup : Set A5) := by
    ext x
    constructor
    · rintro ⟨hn, hx⟩
      refine ⟨hn, fun h => ?_⟩
      have x1 : x ≠ 1 := fun e => by rw [e, orderOf_one] at hx; omega
      have := o5 x h x1
      omega
    · rintro ⟨hn, hP⟩
      have x1 : x ≠ 1 := fun e => hP (e ▸ one_mem _)
      refine ⟨hn, ?_⟩
      have d : orderOf (⟨x, hn⟩ : normalizer (P.toSubgroup : Set A5)) ∣ 10 := by
        have t := orderOf_dvd_natCard (⟨x, hn⟩ : normalizer (P.toSubgroup : Set A5))
        rwa [normaliser_ten P] at t
      rw [orderOf_mk] at d
      rcases no_ten x (orderOf_dvd_iff_pow_eq_one.mp d) with h | h
      · exact absurd (five_mem P x (orderOf_eq_prime h x1) hn) hP
      · exact orderOf_eq_prime h x1
  rw [e2, Set.ncard_sdiff (show (P.toSubgroup : Set A5) ⊆ normalizer (P.toSubgroup : Set A5)
    from le_normalizer)]
  have a : (P.toSubgroup : Set A5).ncard = 5 := by
    rw [← Nat.card_coe_set_eq]; exact card5 P
  have b : (normalizer (P.toSubgroup : Set A5) : Set A5).ncard = 10 := by
    rw [← Nat.card_coe_set_eq]; exact normaliser_ten P
  omega

/-- The number of Sylow 5-subgroups that `g` fixes. -/
noncomputable def fix (g : A5) : ℕ := {Q : Sylow 5 A5 | g • Q = Q}.ncard

lemma fix_five (g : A5) (hg : orderOf g = 5) : fix g = 1 := by
  have pg : IsPGroup 5 (zpowers g) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg]; rfl)
  obtain ⟨P, hP⟩ := pg.exists_le_sylow
  have e : {Q : Sylow 5 A5 | g • Q = Q} = {P} := by
    ext Q
    constructor
    · intro h
      have m := five_mem Q g hg (Sylow.smul_eq_iff_mem_normalizer.mp h)
      have eQ : zpowers g = Q.toSubgroup :=
        eq_of_le_of_card_ge (zpowers_le.mpr m) (by rw [card5 Q, Nat.card_zpowers, hg])
      have eP : zpowers g = P.toSubgroup :=
        eq_of_le_of_card_ge hP (by rw [card5 P, Nat.card_zpowers, hg])
      exact Sylow.ext (eQ.symm.trans eP)
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (le_normalizer (hP (mem_zpowers g)))
  rw [fix, e, Set.ncard_singleton]

lemma fix_three (g : A5) (hg : orderOf g = 3) : fix g = 0 := by
  have e : {Q : Sylow 5 A5 | g • Q = Q} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro Q h
    have m := Sylow.smul_eq_iff_mem_normalizer.mp h
    have d : orderOf (⟨g, m⟩ : normalizer (Q.toSubgroup : Set A5)) ∣ 10 := by
      have t := orderOf_dvd_natCard (⟨g, m⟩ : normalizer (Q.toSubgroup : Set A5))
      rwa [normaliser_ten Q] at t
    rw [orderOf_mk, hg] at d
    omega
  rw [fix, e, Set.ncard_empty]

lemma fix_conj (h g : A5) : fix (h * g * h⁻¹) = fix g := by
  have e : {Q : Sylow 5 A5 | (h * g * h⁻¹) • Q = Q} =
      (fun Q => h • Q) '' {Q : Sylow 5 A5 | g • Q = Q} := by
    ext Q
    constructor
    · intro hq
      refine ⟨h⁻¹ • Q, ?_, smul_inv_smul h Q⟩
      change g • h⁻¹ • Q = h⁻¹ • Q
      have := congrArg (fun R => h⁻¹ • R) hq
      simpa only [← mul_smul, mul_assoc, inv_mul_cancel_left] using this
    · rintro ⟨R, hR, rfl⟩
      change (h * g * h⁻¹) • h • R = h • R
      rw [mul_smul, mul_smul, inv_smul_smul]
      exact congrArg _ hR
  rw [fix, fix, e, Set.ncard_image_of_injective _ (MulAction.injective h)]

/-- The involution `(2 5)(3 4)`. -/
def rr : A5 := ⟨Equiv.swap 1 4 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- The five-cycle `(1 2 3 4 5)`. -/
def cc : A5 := ⟨finRotate 5, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

set_option maxRecDepth 100000 in
lemma involutions_conj : ∀ a : A5, a ^ 2 = 1 → a ≠ 1 → ∃ h : A5, h * rr * h⁻¹ = a := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma involutions_card : (Finset.univ.filter fun a : A5 => a ^ 2 = 1 ∧ a ≠ 1).card = 15 := by
  decide +kernel

lemma ord2 (a : A5) : orderOf a = 2 ↔ a ^ 2 = 1 ∧ a ≠ 1 := orderOf_eq_prime_iff

lemma fix_two (g : A5) (hg : orderOf g = 2) : fix g = 2 := by
  classical
  have := Fintype.ofFinite (Sylow 5 A5)
  have same : ∀ a : A5, orderOf a = 2 → fix a = fix rr := by
    intro a ha
    obtain ⟨a2, a1⟩ := (ord2 a).mp ha
    obtain ⟨h, rfl⟩ := involutions_conj a a2 a1
    exact fix_conj h rr
  set I := Finset.univ.filter fun a : A5 => orderOf a = 2 with hI
  have cI : I.card = 15 := by
    rw [hI, Finset.filter_congr (fun a _ => ord2 a)]
    exact involutions_card
  have dc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := I) (t := (Finset.univ : Finset (Sylow 5 A5))) (fun a Q => a • Q = Q)
  have l : ∀ a ∈ I, (Finset.bipartiteAbove (fun a Q => a • Q = Q)
      (Finset.univ : Finset (Sylow 5 A5)) a).card = fix rr := by
    intro a ha
    rw [← same a (Finset.mem_filter.mp ha).2, fix, ← Set.ncard_coe_finset]
    congr 1
    ext Q
    simp [Finset.bipartiteAbove]
  have r : ∀ Q ∈ (Finset.univ : Finset (Sylow 5 A5)),
      (Finset.bipartiteBelow (fun a Q => a • Q = Q) I Q).card = 5 := by
    intro Q _
    refine Eq.trans ?_ (in_normaliser Q).2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext a
    simp only [Finset.bipartiteBelow, Finset.coe_filter, hI, Finset.mem_filter, Finset.mem_univ,
      true_and, Sylow.smul_eq_iff_mem_normalizer]
    exact and_comm
  have six : (Finset.univ : Finset (Sylow 5 A5)).card = 6 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact SharedS04AlternatingFive.sixA5
  rw [Finset.sum_congr rfl l, Finset.sum_congr rfl r, Finset.sum_const, Finset.sum_const,
    cI, six, smul_eq_mul, smul_eq_mul] at dc
  rw [same g hg]
  omega

lemma shape [DecidableEq (Sylow 5 A5)] (g : A5) (p f n : ℕ) (hp : p.Prime)
    (hg : orderOf g = p) (hf : fix g = f) (hf6 : f < 6) (hn : (n + 1) * p = 6 - f) :
    (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)).cycleType = Multiset.replicate (n + 1) p := by
  set σ : Equiv.Perm (Sylow 5 A5) := MulAction.toPerm g with hσ
  have six : Fintype.card (Sylow 5 A5) = 6 := by
    rw [← Nat.card_eq_fintype_card]; exact SharedS04AlternatingFive.sixA5
  have cf : Fintype.card (Function.fixedPoints σ) = f := by
    rw [← hf, fix, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    rfl
  have sum : σ.cycleType.sum = 6 - f := by
    have a := Equiv.Perm.card_fixedPoints σ
    have b := Equiv.Perm.sum_cycleType_le σ
    omega
  have dv : orderOf σ ∣ p := by
    have : σ = MulAction.toPermHom A5 (Sylow 5 A5) g := rfl
    rw [this, ← hg]
    exact orderOf_map_dvd _ g
  have ne : orderOf σ ≠ 1 := by
    intro h
    rw [orderOf_eq_one_iff, ← Equiv.Perm.cycleType_eq_zero] at h
    rw [h, Multiset.sum_zero] at sum
    omega
  have os : orderOf σ = p := ((Nat.dvd_prime hp).mp dv).resolve_left ne
  obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order (σ := σ) (by rw [os]; exact hp)
  rw [os] at hm
  have : (m + 1) * p = (n + 1) * p := by
    rw [hn, ← sum, hm, Multiset.sum_replicate, smul_eq_mul]
  have : m + 1 = n + 1 := Nat.eq_of_mul_eq_mul_right hp.pos this
  rw [hm, this]

lemma orderCC : orderOf cc = 5 := orderOf_eq_prime (by decide) (by decide)

lemma orderRR : orderOf rr = 2 := orderOf_eq_prime (by decide) (by decide)

set_option maxRecDepth 100000 in
lemma ten_elements : ((Finset.range 5).image (fun i => cc ^ i) ∪
    (Finset.range 5).image (fun i => cc ^ i * rr)).card = 10 := by decide +kernel

/-- Atom `x.grp.sylow.order-60-and-168.03.solution`. -/
theorem action_on_six [DecidableEq (Sylow 5 A5)] :
    Nat.card (Sylow 5 A5) = 6 ∧
    (∀ g : A5,
      (orderOf g = 5 → (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)).cycleType = {5} ∧
        Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)) = 1) ∧
      (orderOf g = 3 → (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)).cycleType = {3, 3} ∧
        Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)) = 1) ∧
      (orderOf g = 2 → (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)).cycleType = {2, 2} ∧
        Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)) = 1)) ∧
    -- every normaliser
    (∀ P : Sylow 5 A5, Nat.card (normalizer (P.toSubgroup : Set A5)) = 10 ∧
      {x : A5 | x ∈ normalizer (P.toSubgroup : Set A5) ∧ orderOf x = 5}.ncard = 4 ∧
      {x : A5 | x ∈ normalizer (P.toSubgroup : Set A5) ∧ orderOf x = 2}.ncard = 5) ∧
    -- the normaliser of `⟨(1 2 3 4 5)⟩`
    (∃ P : Sylow 5 A5, P.toSubgroup = zpowers cc ∧ rr * cc * rr⁻¹ = cc⁻¹ ∧
      normalizer (P.toSubgroup : Set A5) = closure {cc, rr} ∧
      (∀ x : A5, x ∈ normalizer (P.toSubgroup : Set A5) ↔
        ∃ i < 5, x = cc ^ i ∨ x = cc ^ i * rr) ∧
      ∀ i < 5, (cc ^ i * rr) ^ 2 = 1) := by
  refine ⟨SharedS04AlternatingFive.sixA5, fun g => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun P => ⟨normaliser_ten P, in_normaliser P⟩, ?_⟩
  · have c := shape g 5 1 0 (by decide) h (fix_five g h) (by decide) (by decide)
    have c' : (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)).cycleType = {5} := c
    exact ⟨c', by rw [Equiv.Perm.sign_of_cycleType, c']; decide⟩
  · have c := shape g 3 0 1 (by decide) h (fix_three g h) (by decide) (by decide)
    have c' : (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)).cycleType = {3, 3} := c
    exact ⟨c', by rw [Equiv.Perm.sign_of_cycleType, c']; decide⟩
  · have c := shape g 2 2 1 (by decide) h (fix_two g h) (by decide) (by decide)
    have c' : (MulAction.toPerm g : Equiv.Perm (Sylow 5 A5)).cycleType = {2, 2} := c
    exact ⟨c', by rw [Equiv.Perm.sign_of_cycleType, c']; decide⟩
  · have cz : Nat.card (zpowers cc) = 5 := by rw [Nat.card_zpowers, orderCC]
    have pg : IsPGroup 5 (zpowers cc) := IsPGroup.of_card (n := 1) cz
    obtain ⟨P, hP⟩ := pg.exists_le_sylow
    have eP : zpowers cc = P.toSubgroup := eq_of_le_of_card_ge hP (by rw [card5 P, cz])
    have rel : rr * cc * rr⁻¹ = cc⁻¹ := by decide
    have ccN : cc ∈ normalizer (P.toSubgroup : Set A5) := le_normalizer (hP (mem_zpowers _))
    have rrN : rr ∈ normalizer (P.toSubgroup : Set A5) := by
      have : rr • P = P := by
        refine Sylow.ext ?_
        change P.toSubgroup.map (MulAut.conj rr).toMonoidHom = P.toSubgroup
        rw [← eP, MonoidHom.map_zpowers]
        change zpowers (rr * cc * rr⁻¹) = zpowers cc
        rw [rel, zpowers_inv]
      exact Sylow.smul_eq_iff_mem_normalizer.mp this
    have le : closure {cc, rr} ≤ normalizer (P.toSubgroup : Set A5) := by
      rw [closure_le]
      rintro x (rfl | rfl)
      · exact ccN
      · exact rrN
    have mc : cc ∈ closure {cc, rr} := subset_closure (Or.inl rfl)
    have mr : rr ∈ closure {cc, rr} := subset_closure (Or.inr rfl)
    have d5 : 5 ∣ Nat.card (closure {cc, rr}) := by
      have := orderOf_dvd_natCard (⟨cc, mc⟩ : closure {cc, rr})
      rwa [orderOf_mk, orderCC] at this
    have d2 : 2 ∣ Nat.card (closure {cc, rr}) := by
      have := orderOf_dvd_natCard (⟨rr, mr⟩ : closure {cc, rr})
      rwa [orderOf_mk, orderRR] at this
    have eq : closure {cc, rr} = normalizer (P.toSubgroup : Set A5) := by
      refine eq_of_le_of_card_ge le ?_
      rw [normaliser_ten P]
      have : 0 < Nat.card (closure {cc, rr}) := Nat.card_pos
      omega
    refine ⟨P, eP.symm, rel, eq.symm, fun x => ?_, ?_⟩
    · set T := (Finset.range 5).image (fun i => cc ^ i) ∪
        (Finset.range 5).image (fun i => cc ^ i * rr) with hT
      have sub : (T : Set A5) ⊆ (normalizer (P.toSubgroup : Set A5) : Set A5) := by
        intro y hy
        rw [hT, Finset.coe_union, Finset.coe_image, Finset.coe_image] at hy
        rcases hy with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
        · exact pow_mem ccN i
        · exact mul_mem (pow_mem ccN i) rrN
      have all : (T : Set A5) = (normalizer (P.toSubgroup : Set A5) : Set A5) := by
        refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
        rw [Set.ncard_coe_finset, ten_elements, ← Nat.card_coe_set_eq]
        exact (normaliser_ten P).le
      rw [← SetLike.mem_coe, ← all, Finset.mem_coe, hT, Finset.mem_union, Finset.mem_image,
        Finset.mem_image]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨i, Finset.mem_range.mp hi, Or.inl rfl⟩
        · exact ⟨i, Finset.mem_range.mp hi, Or.inr rfl⟩
      · rintro ⟨i, hi, rfl | rfl⟩
        · exact Or.inl ⟨i, Finset.mem_range.mpr hi, rfl⟩
        · exact Or.inr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · have : ∀ i ∈ List.range 5, (cc ^ i * rr) ^ 2 = 1 := by decide +kernel
      exact fun i hi => this i (List.mem_range.mpr hi)

/-! #### Fifteen Sylow 2-subgroups -/

local notation "D" => DihedralGroup 30

set_option maxRecDepth 100000 in
lemma closedV : ∀ k : Fin 30,
    ∀ a ∈ ({1, DihedralGroup.r 15, DihedralGroup.sr (k.val : ZMod 30),
        DihedralGroup.sr ((k.val : ZMod 30) + 15)} : Finset D),
    ∀ b ∈ ({1, DihedralGroup.r 15, DihedralGroup.sr (k.val : ZMod 30),
        DihedralGroup.sr ((k.val : ZMod 30) + 15)} : Finset D),
    a * b ∈ ({1, DihedralGroup.r 15, DihedralGroup.sr (k.val : ZMod 30),
        DihedralGroup.sr ((k.val : ZMod 30) + 15)} : Finset D) ∧
    a⁻¹ ∈ ({1, DihedralGroup.r 15, DihedralGroup.sr (k.val : ZMod 30),
        DihedralGroup.sr ((k.val : ZMod 30) + 15)} : Finset D) := by decide +kernel

def Vset (k : Fin 30) : Finset D :=
  {1, DihedralGroup.r 15, DihedralGroup.sr (k.val : ZMod 30),
    DihedralGroup.sr ((k.val : ZMod 30) + 15)}

def V (k : Fin 30) : Subgroup D where
  carrier := Vset k
  mul_mem' ha hb := (closedV k _ ha _ hb).1
  one_mem' := Finset.mem_insert_self _ _
  inv_mem' ha := (closedV k _ ha _ ha).2

lemma cardV (k : Fin 30) : Nat.card (V k) = 4 := by
  have h : ∀ k : Fin 30, (Vset k).card = 4 := by decide +kernel
  rw [show Nat.card (V k) = (Vset k : Set D).ncard from Nat.card_coe_set_eq _,
    Set.ncard_coe_finset, h]

lemma sylow_fifteen : Nat.card (Sylow 2 D) = 15 ∧
    ∃ s : Fin 15 → Sylow 2 D, Function.Injective s ∧ ∀ k : Fin 15, ((s k : Subgroup D) : Set D) =
      {1, DihedralGroup.r 15, DihedralGroup.sr (k.val : ZMod 30),
        DihedralGroup.sr ((k.val : ZMod 30) + 15)} := by
  have c4 : ∀ P : Sylow 2 D, Nat.card P = 4 := fun P => by
    simpa using sylowCard (p := 2) (n := 2) (m := 15) (by rw [dihedral30]; rfl) (by decide) P
  have ex : ∀ i : Fin 15, ∃ P : Sylow 2 D, P.toSubgroup = V ⟨i.val, by omega⟩ :=
    fun i => SharedS04.eqOfCard (p := 2) (k := 2) c4 _ (cardV _)
  choose s hs using ex
  have dist : ∀ i j : Fin 15, DihedralGroup.sr ((i.val : ℕ) : ZMod 30) ∈
      Vset ⟨j.val, by omega⟩ → i = j := by
    unfold Vset
    decide +kernel
  have inj : Function.Injective s := by
    intro i j h
    have e : V ⟨i.val, by omega⟩ = V ⟨j.val, by omega⟩ := by rw [← hs, ← hs, h]
    have m : DihedralGroup.sr ((i.val : ℕ) : ZMod 30) ∈ V ⟨i.val, by omega⟩ := by
      change _ ∈ Vset _
      simp [Vset]
    rw [e] at m
    exact dist i j m
  have ge := Nat.card_le_card_of_injective s inj
  rw [Nat.card_fin] at ge
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := D)
  have d := P.card_dvd_index
  have i : P.toSubgroup.index = 15 := by
    have m := card_mul_index P.toSubgroup
    rw [dihedral30, c4 P] at m
    omega
  rw [i] at d
  refine ⟨le_antisymm (Nat.le_of_dvd (by decide) d) ge, s, inj, fun k => ?_⟩
  rw [hs k]
  change (Vset ⟨k.val, by omega⟩ : Set D) = _
  simp [Vset]

local notation "C10" => Multiplicative (ZMod 10)

/-- The subgroup `{e, t, z, tz}` of `S₃ × C₁₀`. -/
def W (t : S3) : Subgroup (S3 × C10) :=
  (zpowers t).prod (zpowers (Multiplicative.ofAdd (5 : ZMod 10)))

lemma cardW (t : S3) (ht : t ^ 2 = 1) (t1 : t ≠ 1) : Nat.card (W t) = 4 := by
  have a : Nat.card (zpowers t) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime ht t1]
  have b : Nat.card (zpowers (Multiplicative.ofAdd (5 : ZMod 10))) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
  rw [W, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, a, b]

lemma sylow_three : Nat.card (Sylow 2 (S3 × C10)) = 3 ∧
    ∀ P : Sylow 2 (S3 × C10), P.toSubgroup = W (Equiv.swap 0 1) ∨
      P.toSubgroup = W (Equiv.swap 0 2) ∨ P.toSubgroup = W (Equiv.swap 1 2) := by
  have c : Nat.card (S3 × C10) = 60 := by
    rw [Nat.card_prod, Nat.card_perm, Nat.card_fin]; simp; rfl
  have c4 : ∀ P : Sylow 2 (S3 × C10), Nat.card P = 4 := fun P => by
    simpa using sylowCard (p := 2) (n := 2) (m := 15) (by rw [c]; rfl) (by decide) P
  have tr : ∀ t : S3, t = Equiv.swap 0 1 ∨ t = Equiv.swap 0 2 ∨ t = Equiv.swap 1 2 →
      t ^ 2 = 1 ∧ t ≠ 1 := by
    rintro t (rfl | rfl | rfl) <;> decide
  have ex : ∀ t : S3, t = Equiv.swap 0 1 ∨ t = Equiv.swap 0 2 ∨ t = Equiv.swap 1 2 →
      ∃ P : Sylow 2 (S3 × C10), P.toSubgroup = W t := fun t ht =>
    SharedS04.eqOfCard (p := 2) (k := 2) c4 _ (cardW t (tr t ht).1 (tr t ht).2)
  obtain ⟨P1, h1⟩ := ex _ (Or.inl rfl)
  obtain ⟨P2, h2⟩ := ex _ (Or.inr (Or.inl rfl))
  obtain ⟨P3, h3⟩ := ex _ (Or.inr (Or.inr rfl))
  have mem : ∀ t : S3, (t, (1 : C10)) ∈ W t := fun t => ⟨mem_zpowers t, one_mem _⟩
  have ne : ∀ a b : S3, a ^ 2 = 1 → a ≠ 1 → b ≠ a → W a ≠ W b := by
    intro a b a2 a1 ab e
    have m : (b, (1 : C10)) ∈ W a := e ▸ mem b
    have hb : b ∈ zpowers a := m.1
    have hf : IsOfFinOrder a := isOfFinOrder_of_finite a
    rw [← hf.mem_powers_iff_mem_zpowers, hf.mem_powers_iff_mem_range_orderOf,
      orderOf_eq_prime a2 a1, Finset.mem_image] at hb
    obtain ⟨n, hn, rfl⟩ := hb
    rw [Finset.mem_range] at hn
    interval_cases n
    · have mb : (a, (1 : C10)) ∈ W (a ^ 0) := e ▸ mem a
      have : a ∈ zpowers (a ^ 0) := mb.1
      rw [pow_zero, zpowers_one_eq_bot, mem_bot] at this
      exact a1 this
    · exact ab (pow_one a)
  have d12 : P1 ≠ P2 := fun h => ne (Equiv.swap 0 1) (Equiv.swap 0 2) (by decide) (by decide)
    (by decide) (by rw [← h1, ← h2, h])
  have d13 : P1 ≠ P3 := fun h => ne (Equiv.swap 0 1) (Equiv.swap 1 2) (by decide) (by decide)
    (by decide) (by rw [← h1, ← h3, h])
  have d23 : P2 ≠ P3 := fun h => ne (Equiv.swap 0 2) (Equiv.swap 1 2) (by decide) (by decide)
    (by decide) (by rw [← h2, ← h3, h])
  have conj : ∀ g : S3, g * Equiv.swap 0 1 * g⁻¹ = Equiv.swap 0 1 ∨
      g * Equiv.swap 0 1 * g⁻¹ = Equiv.swap 0 2 ∨ g * Equiv.swap 0 1 * g⁻¹ = Equiv.swap 1 2 := by
    decide
  have all : ∀ P : Sylow 2 (S3 × C10), P = P1 ∨ P = P2 ∨ P = P3 := by
    intro P
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq (S3 × C10) P1 P
    have e : P.toSubgroup = W (x.1 * Equiv.swap 0 1 * x.1⁻¹) := by
      rw [← hx]
      change P1.toSubgroup.map (MulAut.conj x).toMonoidHom = _
      have f : (MulAut.conj x).toMonoidHom =
          (MulAut.conj x.1).toMonoidHom.prodMap (MonoidHom.id C10) := by
        refine MonoidHom.ext fun y => Prod.ext rfl ?_
        change x.2 * y.2 * x.2⁻¹ = y.2
        rw [mul_comm x.2, mul_inv_cancel_right]
      rw [h1, f, W, W]
      ext ⟨a, b⟩
      constructor
      · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
        refine ⟨?_, hv⟩
        have := mem_map_of_mem (MulAut.conj x.1).toMonoidHom hu
        rwa [MonoidHom.map_zpowers] at this
      · rintro ⟨ha, hb⟩
        have ha' : a ∈ (zpowers (Equiv.swap (0 : Fin 3) 1)).map (MulAut.conj x.1).toMonoidHom := by
          rw [MonoidHom.map_zpowers]; exact ha
        obtain ⟨u, hu, rfl⟩ := ha'
        exact ⟨(u, b), ⟨hu, hb⟩, rfl⟩
    rcases conj x.1 with h | h | h <;> rw [h] at e
    · exact Or.inl (Sylow.ext (e.trans h1.symm))
    · exact Or.inr (Or.inl (Sylow.ext (e.trans h2.symm)))
    · exact Or.inr (Or.inr (Sylow.ext (e.trans h3.symm)))
  have u : (Set.univ : Set (Sylow 2 (S3 × C10))) = {P1, P2, P3} := by
    refine (Set.eq_univ_of_forall fun P => ?_).symm
    simpa using all P
  refine ⟨?_, fun P => ?_⟩
  · rw [← Set.ncard_univ]
    exact Set.ncard_eq_three.mpr ⟨P1, P2, P3, d12, d13, d23, u⟩
  · rcases all P with rfl | rfl | rfl
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

/-- Atom `x.grp.sylow.order-60-and-168.04.solution`. -/
theorem fifteen_sylow_two :
    (Nat.card (DihedralGroup 30) = 60 ∧ Nat.card (Sylow 2 (DihedralGroup 30)) = 15 ∧
      (∀ x : DihedralGroup 30, DihedralGroup.r 15 * x = x * DihedralGroup.r 15) ∧
      -- the fifteen subgroups `{e, z, x, xz}`
      (∃ s : Fin 15 → Sylow 2 (DihedralGroup 30), Function.Injective s ∧
        ∀ k : Fin 15, ((s k : Subgroup (DihedralGroup 30)) : Set (DihedralGroup 30)) =
          {1, DihedralGroup.r 15, DihedralGroup.sr (k.val : ZMod 30),
            DihedralGroup.sr ((k.val : ZMod 30) + 15)})) ∧
    (Nat.card (Multiplicative (ZMod 60)) = 60 ∧
      Nat.card (Sylow 2 (Multiplicative (ZMod 60))) = 1) ∧
    (Nat.card A5 = 60 ∧ Nat.card (Sylow 2 A5) = 5) ∧
    (Nat.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 10)) = 60 ∧
      Nat.card (Sylow 2 (Equiv.Perm (Fin 3) × Multiplicative (ZMod 10))) = 3 ∧
      ∀ P : Sylow 2 (Equiv.Perm (Fin 3) × Multiplicative (ZMod 10)),
        P.toSubgroup = W (Equiv.swap 0 1) ∨ P.toSubgroup = W (Equiv.swap 0 2) ∨
          P.toSubgroup = W (Equiv.swap 1 2)) := by
  have comm : ∀ x : D, DihedralGroup.r 15 * x = x * DihedralGroup.r 15 := by decide +kernel
  refine ⟨⟨dihedral30, sylow_fifteen.1, comm, sylow_fifteen.2⟩, ⟨by simp, ?_⟩,
    ⟨SharedS04AlternatingFive.cardA5, SharedS04AlternatingFive.fiveA5⟩, ?_, sylow_three⟩
  · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Multiplicative (ZMod 60))
    have n : P.toSubgroup.Normal := inferInstance
    have := Sylow.unique_of_normal P n
    exact Nat.card_unique
  · rw [Nat.card_prod, Nat.card_perm, Nat.card_fin]; simp; rfl

end Arche.Lessons.Sol.L5.C9
