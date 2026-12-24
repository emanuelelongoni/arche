import Arche.Lessons.Nilpotent.Fitting
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Supersolvable groups, and nilpotency modulo the Frattini subgroup

Auxiliary results for `Arche.Lessons.Fusion.HuppertConverse`.
-/

namespace Arche.Lessons.Fusion.Supersolvable

open Subgroup
open scoped commutatorElement

/-- A group is supersolvable if it has a normal series with cyclic factors. -/
def IsSupersolvable (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (N : ℕ → Subgroup G), N 0 = ⊥ ∧ N n = ⊤ ∧
    ∀ i < n, (N (i + 1)).Normal ∧ N i ≤ N (i + 1) ∧
      ∃ _ : (N i).Normal, IsCyclic (N (i + 1) ⧸ (N i).subgroupOf (N (i + 1)))

variable {G : Type*} [Group G]

theorem isCyclic_factor {A B : Subgroup G} [A.Normal] :
    IsCyclic (B ⧸ A.subgroupOf B) ↔ ∃ g ∈ B, ∀ b ∈ B, ∃ n : ℤ, (g ^ n)⁻¹ * b ∈ A := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨g, g.2, fun b hb => ?_⟩
    obtain ⟨n, hn⟩ := hx (QuotientGroup.mk (⟨b, hb⟩ : B))
    have hn' : ((g ^ n : B) : B ⧸ A.subgroupOf B) = ((⟨b, hb⟩ : B) : B ⧸ A.subgroupOf B) := hn
    exact ⟨n, by simpa using mem_subgroupOf.1 (QuotientGroup.eq.1 hn')⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨QuotientGroup.mk (⟨g, hg⟩ : B), fun x => ?_⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, hn⟩ := h b b.2
    refine ⟨n, ?_⟩
    change (((⟨g, hg⟩ : B) ^ n : B) : B ⧸ A.subgroupOf B) = _
    exact QuotientGroup.eq.2 (mem_subgroupOf.2 (by simpa using hn))

/-- If `Z` is cyclic and normal and `G/Z` is supersolvable, then `G` is supersolvable. -/
theorem of_cyclic_normal (Z : Subgroup G) [hZ : Z.Normal] (hc : IsCyclic Z)
    (h : IsSupersolvable (G ⧸ Z)) : IsSupersolvable G := by
  obtain ⟨n, N, h0, hn, hN⟩ := h
  let M : ℕ → Subgroup G := fun i => Nat.casesOn i ⊥ fun j => (N j).comap (QuotientGroup.mk' Z)
  have hM1 : M 1 = Z := by
    change (N 0).comap (QuotientGroup.mk' Z) = Z
    rw [h0, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  refine ⟨n + 1, M, rfl, ?_, fun i hi => ?_⟩
  · change (N n).comap _ = ⊤
    rw [hn, comap_top]
  · cases i with
    | zero =>
      have h1 : (M 1).Normal := by rw [hM1]; exact hZ
      have h2 : (M 0).Normal := inferInstanceAs (⊥ : Subgroup G).Normal
      refine ⟨h1, (bot_le : (⊥ : Subgroup G) ≤ M 1), h2, (@isCyclic_factor G _ (M 0) (M 1) h2).2 ?_⟩
      obtain ⟨z, hz⟩ := hc
      refine ⟨z, by rw [hM1]; exact z.2, fun b hb => ?_⟩
      rw [hM1] at hb
      obtain ⟨m, hm⟩ := hz ⟨b, hb⟩
      refine ⟨m, ?_⟩
      have : (z : G) ^ m = b := congrArg Subtype.val hm
      rw [this, inv_mul_cancel]; exact one_mem _
    | succ j =>
      obtain ⟨a2, a3, a1, a5⟩ := hN j (by omega)
      have h1 : (M (j + 1)).Normal := a1.comap _
      refine ⟨a2.comap _, comap_mono a3, h1, isCyclic_factor.2 ?_⟩
      obtain ⟨g, hg, hg'⟩ := isCyclic_factor.1 a5
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      refine ⟨g, hg, fun b hb => ?_⟩
      obtain ⟨m, hm⟩ := hg' _ hb
      exact ⟨m, hm⟩

/-- In a finite supersolvable group each nontrivial normal subgroup contains a normal subgroup of
prime order: so chief factors have prime order. -/
theorem exists_prime_normal [Finite G] (h : IsSupersolvable G) {K : Subgroup G} [hK : K.Normal]
    (hne : K ≠ ⊥) : ∃ A : Subgroup G, A.Normal ∧ A ≤ K ∧ (Nat.card A).Prime := by
  classical
  obtain ⟨n, N, h0, hn, hN⟩ := h
  have hex : ∃ i, i ≤ n ∧ N i ⊓ K ≠ ⊥ := ⟨n, le_rfl, by rwa [hn, top_inf_eq]⟩
  obtain ⟨hi, hi'⟩ := Nat.find_spec hex
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => hi' ?_
    rw [h, h0, bot_inf_eq]
  have hmin := Nat.find_min hex (m := j) (by omega)
  rw [hj] at hi hi'
  have hbot : N j ⊓ K = ⊥ := by
    by_contra h
    exact hmin ⟨by omega, h⟩
  obtain ⟨a2, a3, a1, a5⟩ := hN j (by omega)
  let B := N (j + 1) ⊓ K
  -- `B` is cyclic
  let f : B →* N (j + 1) ⧸ (N j).subgroupOf (N (j + 1)) :=
    (QuotientGroup.mk' _).comp (inclusion inf_le_left)
  have hf : Function.Injective f := (injective_iff_map_eq_one f).2 fun b hb => by
    have h1 : (b : G) ∈ N j := mem_subgroupOf.1 (
      (QuotientGroup.eq_one_iff (inclusion (inf_le_left : B ≤ N (j + 1)) b)).1 hb)
    have h2 : (b : G) ∈ N j ⊓ K := ⟨h1, b.2.2⟩
    rw [hbot] at h2
    exact Subtype.ext (mem_bot.1 h2)
  have hB : IsCyclic B := isCyclic_of_injective f hf
  have hBn : B.Normal := inferInstance
  have hcard : Nat.card B ≠ 1 := fun h => hi' ((card_eq_one).1 h)
  obtain ⟨p, hp, hpB⟩ := Nat.exists_prime_and_dvd hcard
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpB
  refine ⟨zpowers (x : G), ⟨fun y hy g => ?_⟩, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hB
    obtain ⟨k, hk⟩ := hb ⟨g * b * g⁻¹, hBn.conj_mem _ b.2 g⟩
    obtain ⟨i, hi⟩ := hb x
    have hk' : (b : G) ^ k = g * b * g⁻¹ := congrArg Subtype.val hk
    have hi' : (b : G) ^ i = x := congrArg Subtype.val hi
    have hgx : g * x * g⁻¹ = (x : G) ^ k := by
      rw [← hi', ← conj_zpow, ← hk', ← zpow_mul, ← zpow_mul, mul_comm]
    obtain ⟨l, rfl⟩ := hy
    change g * (x : G) ^ l * g⁻¹ ∈ _
    rw [← conj_zpow, hgx]
    exact zpow_mem (zpow_mem (mem_zpowers _) _) _
  · rw [zpowers_le]; exact x.2.2
  · rw [Nat.card_zpowers, orderOf_coe, hx]; exact hp

/-- A supersolvable group is solvable. -/
theorem isSolvable (h : IsSupersolvable G) : Group.IsSolvable G := by
  obtain ⟨n, N, h0, hn, hN⟩ := h
  have key : ∀ i ≤ n, Group.IsSolvable (N i) := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; infer_instance
    | succ i ih =>
      intro hi
      obtain ⟨a2, a3, a1, a5⟩ := hN i (by omega)
      have := ih (by omega)
      have hc : Group.IsSolvable (N (i + 1) ⧸ (N i).subgroupOf (N (i + 1))) :=
        Group.isSolvable_of_comm fun a b => (IsCyclic.commGroup (α := _)).mul_comm a b
      refine Group.isSolvable_of_ker_le_range (inclusion a3)
        (QuotientGroup.mk' ((N i).subgroupOf (N (i + 1)))) ?_
      rw [QuotientGroup.ker_mk']
      intro x hx
      exact ⟨⟨x, mem_subgroupOf.1 hx⟩, rfl⟩
  have := key n le_rfl
  rw [hn] at this
  exact Group.isSolvable_of_isSolvable_injective (f := (topEquiv (G := G)).symm.toMonoidHom)
    (topEquiv (G := G)).symm.injective

/-- `grp.nilpotent.nilpotent-modulo-frattini`: if `J ≥ Φ(G)` is normal and `J/Φ(G)` is nilpotent,
then `J` is nilpotent. -/
theorem nilpotent_modulo_frattini [Finite G] (J : Subgroup G) [J.Normal] (hJ : frattini G ≤ J)
    (h : Group.IsNilpotent (J.map (QuotientGroup.mk' (frattini G)))) : Group.IsNilpotent J := by
  refine ((Group.isNilpotent_of_finite_tfae (G := J)).out 1 4).2 ?_
  intro p hp P
  let π := QuotientGroup.mk' (frattini G)
  let j : J →* J.map π := π.subgroupMap J
  have hj : Function.Surjective j := π.subgroupMap_surjective J
  let Q := P.mapSurjective hj
  have hQn : (Q : Subgroup (J.map π)).Normal := inferInstance
  have hQc : (Q : Subgroup (J.map π)).Characteristic := Q.characteristic_of_normal hQn
  have hJn : (J.map π).Normal := ‹J.Normal›.map π (QuotientGroup.mk'_surjective _)
  have hQ' : ((Q : Subgroup (J.map π)).map (J.map π).subtype).Normal := inferInstance
  let P' : Subgroup G := (P : Subgroup J).map J.subtype
  have e1 : (Q : Subgroup (J.map π)).map (J.map π).subtype = P'.map π := by
    change ((P : Subgroup J).map j).map _ = _
    rw [map_map, map_map]; rfl
  have hM : (P' ⊔ frattini G).Normal := by
    have := hQ'.comap π
    rwa [e1, comap_map_eq, QuotientGroup.ker_mk'] at this
  -- the Frattini argument in the product of `P` and `Φ(G)`
  have hP'J : P' ≤ J := map_subtype_le _
  have hle : P' ≤ P' ⊔ frattini G := le_sup_left
  have hP'p : IsPGroup p P' := P.isPGroup.map J.subtype
  have hidx : ¬ p ∣ (P'.subgroupOf (P' ⊔ frattini G)).index := by
    intro hd
    refine P.not_dvd_index ?_
    have h2 : P'.relIndex J = (P : Subgroup J).index := by
      rw [relIndex, subgroupOf, comap_map_eq_self_of_injective J.subtype_injective]
    rw [← h2]
    exact hd.trans (Dvd.intro _ (relIndex_mul_relIndex _ _ _ hle (sup_le hP'J hJ)))
  let S : Sylow p (P' ⊔ frattini G : Subgroup G) :=
    (hP'p.comap_of_injective (P' ⊔ frattini G).subtype (subtype_injective _)).toSylow hidx
  have hS : ((S : Subgroup (P' ⊔ frattini G : Subgroup G)).map (P' ⊔ frattini G).subtype) = P' :=
    map_subgroupOf_eq_of_le hle
  have h3 := Sylow.normalizer_sup_eq_top S
  rw [hS, ← sup_assoc, sup_eq_left.2 (le_normalizer : P' ≤ _)] at h3
  have hn : P'.Normal := normalizer_eq_top_iff.1 (frattini_nongenerating h3)
  exact hn.of_map_subtype

/-- The elements of `G` that act trivially by conjugation on `B/A`. -/
def act (A B : Subgroup G) [A.Normal] : Subgroup G :=
  (centralizer (B.map (QuotientGroup.mk' A) : Set (G ⧸ A))).comap (QuotientGroup.mk' A)

theorem mem_act {A B : Subgroup G} [A.Normal] {g : G} :
    g ∈ act A B ↔ ∀ b ∈ B, g * b * g⁻¹ * b⁻¹ ∈ A := by
  rw [act, mem_comap, mem_centralizer_iff]
  constructor
  · intro h b hb
    have := h _ (mem_map_of_mem _ hb)
    rw [← QuotientGroup.eq_one_iff]
    change (g : G ⧸ A) * b * (g : G ⧸ A)⁻¹ * (b : G ⧸ A)⁻¹ = 1
    change (b : G ⧸ A) * g = g * b at this
    rw [← this]; group
  · rintro h _ ⟨b, hb, rfl⟩
    have := (QuotientGroup.eq_one_iff _).2 (h b hb)
    change (g : G ⧸ A) * b * (g : G ⧸ A)⁻¹ * (b : G ⧸ A)⁻¹ = 1 at this
    change (b : G ⧸ A) * g = g * b
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this.symm

instance (A B : Subgroup G) [A.Normal] [hB : B.Normal] : (act A B).Normal := by
  have : (B.map (QuotientGroup.mk' A)).Normal := hB.map _ (QuotientGroup.mk'_surjective A)
  exact Normal.comap inferInstance _

/-- The automorphisms of a group of prime order `p` form a cyclic group of order `p - 1`: so
commutators and `(p - 1)`-th powers act trivially on a factor of order `p`. -/
theorem act_of_prime {p : ℕ} (hp : p.Prime) (A B : Subgroup G) [A.Normal] [hB : B.Normal]
    (h : A.relIndex B = p) :
    (∀ g h : G, ⁅g, h⁆ ∈ act A B) ∧ ∀ g : G, g ^ (p - 1) ∈ act A B := by
  have := Fact.mk hp
  let π := QuotientGroup.mk' A
  have hBn : (B.map π).Normal := hB.map _ (QuotientGroup.mk'_surjective A)
  have hc : Nat.card (B.map π) = p := by
    rw [← relIndex_ker, QuotientGroup.ker_mk', h]
  have hcy : IsCyclic (B.map π) := isCyclic_of_prime_card hc
  let θ : G →* MulAut (B.map π) := MulAut.conjNormal.comp π
  let ε := IsCyclic.mulAutMulEquiv (B.map π)
  have hθ (g : G) (hg : ε (θ g) = 1) : g ∈ act A B := by
    have h1 : θ g = 1 := ε.injective (hg.trans (map_one ε).symm)
    rw [act, mem_comap, mem_centralizer_iff]
    intro b hb
    have h2 : θ g ⟨b, hb⟩ = ⟨b, hb⟩ := by rw [h1]; rfl
    have h3 : π g * b * (π g)⁻¹ = b := congrArg Subtype.val h2
    exact (mul_inv_eq_iff_eq_mul.1 h3).symm
  constructor
  · intro g h
    refine hθ _ ?_
    rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  · intro g
    refine hθ _ ?_
    rw [map_pow, map_pow]
    have : Fact (Nat.card (B.map π)).Prime := by rw [hc]; infer_instance
    have h4 := ZMod.units_pow_card_sub_one_eq_one (Nat.card (B.map π)) (ε (θ g))
    rwa [show p - 1 = Nat.card (B.map π) - 1 by rw [hc]]

end Arche.Lessons.Fusion.Supersolvable
