import Mathlib
import Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Sign
import Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Aut
import Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Focal
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.SimpleOrder

/-!
Certificates for the worked solutions of exercises 2 to 9 of the lesson on
Burnside's normal p-complement theorem.
-/

namespace Arche.Lessons.Sol.L5.B2

open Subgroup Equiv Equiv.Perm
open scoped commutatorElement

universe u

/-! ## Exercise 2 -/

/-- The chain of lines (c), (e), (h), (a), (d), (g). -/
private lemma centralises {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (K : Subgroup G) [K.Normal] (hK : ¬ p ∣ Nat.card K) (hq : IsPGroup p (G ⧸ K))
    (P : Sylow p G) (ab : IsMulCommutative P) :
    K ⊓ P.toSubgroup = ⊥ ∧ K ⊔ P.toSubgroup = ⊤ ∧
    ∀ u ∈ normalizer (P : Set G), ∀ x ∈ P, u * x = x * u := by
  have dis : K ⊓ P.toSubgroup = ⊥ := by
    rw [← disjoint_iff]
    apply Subgroup.disjoint_of_coprime_natCard
    obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
    rw [ha]
    exact Nat.Coprime.pow_right _ (Fact.out (p := p.Prime) |>.coprime_iff_not_dvd.mpr hK).symm
  have top : K ⊔ P.toSubgroup = ⊤ := by
    have hmap : IsPGroup p (G ⧸ K) := hq
    let Q : Sylow p (G ⧸ K) := P.mapSurjective (QuotientGroup.mk'_surjective K)
    have hQ : (Q : Subgroup (G ⧸ K)) = ⊤ := by
      have h1 : IsPGroup p (⊤ : Subgroup (G ⧸ K)) := hmap.to_subgroup ⊤
      exact (Q.maximal_isPGroup.eq_of_le h1 le_top)
    have h2 : P.toSubgroup.map (QuotientGroup.mk' K) = ⊤ := hQ
    have h3 := congrArg (Subgroup.comap (QuotientGroup.mk' K)) h2
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top, sup_comm] at h3
    exact h3
  refine ⟨dis, top, ?_⟩
  intro u hu x hx
  have hu' : u ∈ K ⊔ P.toSubgroup := by rw [top]; trivial
  obtain ⟨k, hk, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hu'
  have comm : w * x * w⁻¹ = x := by
    have h : w * x = x * w :=
      congrArg Subtype.val (ab.is_comm.comm (⟨w, hw⟩ : P.toSubgroup) ⟨x, hx⟩)
    rw [h]; group
  set c := (k * w) * x * (k * w)⁻¹ * x⁻¹ with hc
  have h1 : c = k * (x * k⁻¹ * x⁻¹) := by
    have : c = k * (w * x * w⁻¹) * k⁻¹ * x⁻¹ := by rw [hc]; group
    rw [this, comm]; group
  have cK : c ∈ K := by
    rw [h1]; exact K.mul_mem hk ((inferInstance : K.Normal).conj_mem _ (K.inv_mem hk) x)
  have cP : c ∈ P.toSubgroup := by
    exact P.toSubgroup.mul_mem ((Subgroup.mem_normalizer_iff.mp hu x).mp hx) (P.toSubgroup.inv_mem hx)
  have c1 : c = 1 := by
    have : c ∈ K ⊓ P.toSubgroup := ⟨cK, cP⟩
    rwa [dis] at this
  rw [hc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at c1
  exact c1

/-- x.grp.extensions.burnside-normal-complement.02.solution -/
theorem ex02 {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (ab : IsMulCommutative P) :
    (∀ (K : Subgroup G) [K.Normal], ¬ p ∣ Nat.card K → IsPGroup p (G ⧸ K) →
      K ⊓ P.toSubgroup = ⊥ ∧ K ⊔ P.toSubgroup = ⊤ ∧
      (∀ u ∈ normalizer (P : Set G), ∀ x ∈ P, u * x = x * u) ∧
      (∀ u ∈ normalizer (P : Set G), ∃ k ∈ K, ∃ w ∈ P, k ∈ normalizer (P : Set G) ∧ u = k * w) ∧
      (∀ k ∈ K, k ∈ normalizer (P : Set G) → ∀ w ∈ P, k * w = w * k)) ∧
    ((∃ K : Subgroup G, ∃ _ : K.Normal, ¬ p ∣ Nat.card K ∧ IsPGroup p (G ⧸ K)) ↔
      ∀ u ∈ normalizer (P : Set G), ∀ x ∈ P, u * x = x * u) := by
  have part : ∀ (K : Subgroup G) [K.Normal], ¬ p ∣ Nat.card K → IsPGroup p (G ⧸ K) →
      K ⊓ P.toSubgroup = ⊥ ∧ K ⊔ P.toSubgroup = ⊤ ∧
      (∀ u ∈ normalizer (P : Set G), ∀ x ∈ P, u * x = x * u) ∧
      (∀ u ∈ normalizer (P : Set G), ∃ k ∈ K, ∃ w ∈ P, k ∈ normalizer (P : Set G) ∧ u = k * w) ∧
      (∀ k ∈ K, k ∈ normalizer (P : Set G) → ∀ w ∈ P, k * w = w * k) := by
    intro K _ hK hq
    obtain ⟨dis, top, cen⟩ := centralises K hK hq P ab
    refine ⟨dis, top, cen, ?_, fun k _ hk w hw => cen k hk w hw⟩
    intro u hu
    have hu' : u ∈ K ⊔ P.toSubgroup := by rw [top]; trivial
    obtain ⟨k, hk, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hu'
    refine ⟨k, hk, w, hw, ?_, rfl⟩
    have hwN : w ∈ normalizer (P : Set G) := P.toSubgroup.le_normalizer hw
    have := mul_mem hu (inv_mem hwN)
    simpa using this
  refine ⟨part, ?_, ?_⟩
  · rintro ⟨K, _, hK, hq⟩
    exact (part K hK hq).2.2.1
  · intro h
    have le : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
      intro u hu
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      exact (h u hu x hx).symm
    have hc := MonoidHom.ker_transferSylow_isComplement' P le
    refine ⟨(MonoidHom.transferSylow P le).ker, inferInstance, ?_, ?_⟩
    · rw [← hc.index_eq_card]; exact P.not_dvd_index
    · exact P.isPGroup.of_equiv hc.symm.QuotientMulEquiv.symm

/-! ## Exercise 3 -/

private lemma not_central_D4 :
    ∃ a b : DihedralGroup 4, a * b ≠ b * a :=
  ⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩

/-- `G` has a normal `p`-complement. -/
def HasComplement (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ K : Subgroup G, ∃ _ : K.Normal, ¬ p ∣ Nat.card K ∧ IsPGroup p (G ⧸ K)

/-- x.grp.extensions.burnside-normal-complement.03.solution -/
theorem ex03 :
    (IsPGroup 2 (DihedralGroup 4) ∧ Nat.card (DihedralGroup 4) = 8 ∧
      (∃ P : Sylow 2 (DihedralGroup 4), P.toSubgroup = ⊤ ∧
        ¬ ∀ u ∈ normalizer (P : Set (DihedralGroup 4)), ∀ x ∈ P, u * x = x * u) ∧
      (¬ 2 ∣ Nat.card (⊥ : Subgroup (DihedralGroup 4))) ∧
      IsPGroup 2 (DihedralGroup 4 ⧸ (⊥ : Subgroup (DihedralGroup 4)))) ∧
    (∃ P : Sylow 2 (DihedralGroup 4 × Multiplicative (ZMod 3)),
      ∃ K : Subgroup (DihedralGroup 4 × Multiplicative (ZMod 3)), ∃ _ : K.Normal,
      P.toSubgroup = (MonoidHom.inl (DihedralGroup 4) (Multiplicative (ZMod 3))).range ∧
      K = (MonoidHom.inr (DihedralGroup 4) (Multiplicative (ZMod 3))).range ∧
      Nat.card K = 3 ∧
      IsPGroup 2 ((DihedralGroup 4 × Multiplicative (ZMod 3)) ⧸ K) ∧
      ¬ ∀ u ∈ normalizer (P : Set (DihedralGroup 4 × Multiplicative (ZMod 3))), ∀ x ∈ P,
        u * x = x * u) ∧
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      (∀ u ∈ normalizer (P : Set G), ∀ x ∈ P, u * x = x * u) →
      ∀ H : Subgroup G, P.toSubgroup ≤ H → HasComplement p H) := by
  have card8 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have pg : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card (n := 3) card8
  have topP : IsPGroup 2 (⊤ : Subgroup (DihedralGroup 4)) := pg.to_subgroup ⊤
  refine ⟨⟨pg, card8, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨topP.toSylow (by rw [Subgroup.index_top]; decide), rfl, ?_⟩
    intro h
    obtain ⟨a, b, hab⟩ := not_central_D4
    have hN : a ∈ normalizer ((⊤ : Subgroup (DihedralGroup 4)) : Set (DihedralGroup 4)) :=
      Subgroup.le_normalizer (Subgroup.mem_top _)
    exact hab (h a hN b (Subgroup.mem_top _))
  · rw [Subgroup.card_bot]; decide
  · exact pg.to_quotient _
  · have e : Nat.card (MonoidHom.inl (DihedralGroup 4) (Multiplicative (ZMod 3))).range = 8 := by
      rw [← card8]
      exact (Nat.card_congr (MonoidHom.ofInjective
        (f := MonoidHom.inl (DihedralGroup 4) (Multiplicative (ZMod 3)))
        (fun a b h => congrArg Prod.fst h)).toEquiv).symm
    have hp : IsPGroup 2 (MonoidHom.inl (DihedralGroup 4) (Multiplicative (ZMod 3))).range :=
      IsPGroup.of_card (n := 3) e
    have idx : ¬ 2 ∣ (MonoidHom.inl (DihedralGroup 4) (Multiplicative (ZMod 3))).range.index := by
      have h := (MonoidHom.inl (DihedralGroup 4) (Multiplicative (ZMod 3))).range.card_mul_index
      rw [e, Nat.card_prod, card8] at h
      have : Nat.card (Multiplicative (ZMod 3)) = 3 := by
        rw [Nat.card_eq_fintype_card]; rfl
      rw [this] at h
      omega
    have hK : (MonoidHom.inr (DihedralGroup 4) (Multiplicative (ZMod 3))).range =
        (MonoidHom.fst (DihedralGroup 4) (Multiplicative (ZMod 3))).ker := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨c, hc⟩
        exact (congrArg Prod.fst hc).symm
      · intro h
        exact ⟨b, Prod.ext (MonoidHom.mem_ker.mp h).symm rfl⟩
    have nor : (MonoidHom.inr (DihedralGroup 4) (Multiplicative (ZMod 3))).range.Normal := by
      rw [hK]; infer_instance
    refine ⟨hp.toSylow idx, _, nor, rfl, rfl, ?_, ?_, ?_⟩
    · have c3' : Nat.card (Multiplicative (ZMod 3)) = 3 := by
        rw [Nat.card_eq_fintype_card]; rfl
      exact (Nat.card_congr (MonoidHom.ofInjective
        (f := MonoidHom.inr (DihedralGroup 4) (Multiplicative (ZMod 3)))
        (fun a b h => congrArg Prod.snd h)).toEquiv).symm.trans c3'
    · have q : IsPGroup 2 ((DihedralGroup 4 × Multiplicative (ZMod 3)) ⧸
          (MonoidHom.fst (DihedralGroup 4) (Multiplicative (ZMod 3))).ker) :=
        pg.of_equiv (QuotientGroup.quotientKerEquivOfSurjective _
          (fun a => ⟨(a, 1), rfl⟩)).symm
      exact q.of_equiv (QuotientGroup.quotientMulEquivOfEq hK.symm)
    · intro h
      obtain ⟨a, b, hab⟩ := not_central_D4
      have ha : ((a, 1) : DihedralGroup 4 × Multiplicative (ZMod 3)) ∈
          (MonoidHom.inl (DihedralGroup 4) (Multiplicative (ZMod 3))).range := ⟨a, rfl⟩
      have hb : ((b, 1) : DihedralGroup 4 × Multiplicative (ZMod 3)) ∈
          (MonoidHom.inl (DihedralGroup 4) (Multiplicative (ZMod 3))).range := ⟨b, rfl⟩
      exact hab (congrArg Prod.fst (h _ (Subgroup.le_normalizer ha) _ hb))
  · intro G _ _ p _ P cen H hPH
    let Q : Sylow p H := P.subtype hPH
    have le : normalizer (Q : Set H) ≤ centralizer (Q : Set H) := by
      intro u hu
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      have huG : (u : G) ∈ normalizer (P : Set G) := by
        change (u : G) ∈ normalizer (P.toSubgroup : Set G)
        have hu : u ∈ normalizer (Q.toSubgroup : Set H) := hu
        refine Subgroup.mem_normalizer_iff.mpr ?_
        intro y
        constructor
        · intro hy
          exact (Subgroup.mem_normalizer_iff.mp hu ⟨y, hPH hy⟩).mp hy
        · intro hy
          have hyH : y ∈ H := by
            have h1 : (u : G) * y * (u : G)⁻¹ ∈ H := hPH hy
            have h2 := H.mul_mem (H.mul_mem (H.inv_mem u.2) h1) u.2
            have h3 : (u : G)⁻¹ * ((u : G) * y * (u : G)⁻¹) * u = y := by group
            rwa [h3] at h2
          exact (Subgroup.mem_normalizer_iff.mp hu ⟨y, hyH⟩).mpr hy
      apply Subtype.ext
      exact (cen u huG x hx).symm
    have hc := MonoidHom.ker_transferSylow_isComplement' Q le
    refine ⟨(MonoidHom.transferSylow Q le).ker, inferInstance, ?_, ?_⟩
    · rw [← hc.index_eq_card]; exact Q.not_dvd_index
    · exact Q.isPGroup.of_equiv hc.symm.QuotientMulEquiv.symm

/-! ## Exercise 4 -/

private def r4 : Perm (Fin 4) := finRotate 4
private def s4 : Perm (Fin 4) := swap 1 3
private def V4set : Finset (Perm (Fin 4)) :=
  {1, swap 0 2 * swap 1 3, swap 0 1 * swap 2 3, swap 0 3 * swap 1 2}

private def D8 : Subgroup (Perm (Fin 4)) where
  carrier := {g | ∃ i : Fin 4, ∃ j : Fin 2, g = r4 ^ i.val * s4 ^ j.val}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    have key : ∀ a : Fin 4, ∀ b : Fin 2, ∀ c : Fin 4, ∀ d : Fin 2, ∃ i : Fin 4, ∃ j : Fin 2,
        (r4 ^ a.val * s4 ^ b.val) * (r4 ^ c.val * s4 ^ d.val) = r4 ^ i.val * s4 ^ j.val := by decide
    rintro x y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact key a b c d
  inv_mem' := by
    have key : ∀ a : Fin 4, ∀ b : Fin 2, ∃ i : Fin 4, ∃ j : Fin 2,
        (r4 ^ a.val * s4 ^ b.val)⁻¹ = r4 ^ i.val * s4 ^ j.val := by decide
    rintro x ⟨a, b, rfl⟩
    exact key a b

private instance : DecidablePred (· ∈ D8) := fun g =>
  inferInstanceAs (Decidable (∃ i : Fin 4, ∃ j : Fin 2, g = r4 ^ i.val * s4 ^ j.val))

private lemma D8_eq : closure ({r4, s4} : Set (Perm (Fin 4))) = D8 := by
  apply le_antisymm
  · rw [closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact ⟨1, 0, by decide⟩
    · exact ⟨0, 1, by decide⟩
  · rintro g ⟨i, j, rfl⟩
    exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)

private lemma D8_card : Nat.card D8 = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

private def c3 : Perm (Fin 4) := swap 0 1 * swap 1 2

private lemma c3_order : orderOf c3 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

/-- x.grp.extensions.burnside-normal-complement.04.solution -/
theorem ex04 :
    (∃ P : Sylow 2 (Perm (Fin 4)),
      P.toSubgroup = closure ({finRotate 4, swap 1 3} : Set (Perm (Fin 4))) ∧
      Nat.card P = 8 ∧
      (∀ z : P, z ∈ closure {z : P | ∃ x y : P, ∃ g : Perm (Fin 4),
          (y : Perm (Fin 4)) = g * x * g⁻¹ ∧ z = x⁻¹ * y} ↔
        (z : Perm (Fin 4)) ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Set (Perm (Fin 4)))) ∧
      (∀ g : Perm (Fin 4), g ∈ P ∧ g ∈ alternatingGroup (Fin 4) ↔
        g ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Set (Perm (Fin 4)))) ∧
      (∀ z : P, z ∈ _root_.commutator P ↔
        (z : Perm (Fin 4)) ∈ zpowers (swap 0 2 * swap 1 3 : Perm (Fin 4))) ∧
      center P = _root_.commutator P ∧
      Nat.card (Group.Abelianization P) = 4 ∧
      Nat.card (MonoidHom.transfer (Group.Abelianization.of : P →* Group.Abelianization P)).range = 2) ∧
    (∃ Q : Sylow 3 (Perm (Fin 4)),
      Q.toSubgroup = zpowers (swap 0 1 * swap 1 2 : Perm (Fin 4)) ∧
      Nat.card Q = 3 ∧
      closure {z : Q | ∃ x y : Q, ∃ g : Perm (Fin 4),
          (y : Perm (Fin 4)) = g * x * g⁻¹ ∧ z = x⁻¹ * y} = ⊤ ∧
      Q.toSubgroup ≤ alternatingGroup (Fin 4) ∧
      Nat.card (MonoidHom.transfer (Group.Abelianization.of : Q →* Group.Abelianization Q)).range = 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have S4 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  constructor
  · have pg : IsPGroup 2 D8 := IsPGroup.of_card (n := 3) D8_card
    have idx : D8.index = 3 := by
      have h := D8.card_mul_index
      rw [D8_card, S4] at h; omega
    let P : Sylow 2 (Perm (Fin 4)) := pg.toSylow (by rw [idx]; decide)
    have hP : (P : Subgroup (Perm (Fin 4))) = D8 := rfl
    have mem : ∀ g, g ∈ P ↔ g ∈ D8 := fun g => Iff.rfl
    have gens : closure {z : P | ∃ x y : P, ∃ g : Perm (Fin 4),
          (y : Perm (Fin 4)) = g * x * g⁻¹ ∧ z = x⁻¹ * y} =
        closure {z : P | (z : Perm (Fin 4)) ∈ V4set} := by
      congr 1
      ext z
      have key : ∀ z : D8, (∃ x y : D8, ∃ g : Perm (Fin 4),
          (y : Perm (Fin 4)) = g * x * g⁻¹ ∧ z = x⁻¹ * y) ↔ (z : Perm (Fin 4)) ∈ V4set := by
        decide +kernel
      exact key z
    have Vsub : ∀ z : P, z ∈ closure {z : P | (z : Perm (Fin 4)) ∈ V4set} ↔
        (z : Perm (Fin 4)) ∈ V4set := by
      intro z
      constructor
      · intro h
        induction h using closure_induction with
        | mem x hx => exact hx
        | one => show (1 : Perm (Fin 4)) ∈ V4set
                 decide
        | mul x y _ _ hx hy =>
          have key : ∀ a ∈ V4set, ∀ b ∈ V4set, a * b ∈ V4set := by decide
          exact key _ hx _ hy
        | inv x _ hx =>
          have key : ∀ a ∈ V4set, a⁻¹ ∈ V4set := by decide
          exact key _ hx
      · exact fun h => subset_closure h
    have Vset : ∀ g : Perm (Fin 4), g ∈ V4set ↔
        g ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
          Set (Perm (Fin 4))) := by
      intro g
      simp only [V4set, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have centre : ∀ z : D8, (∀ w : D8, w * z = z * w) ↔
        ((z : Perm (Fin 4)) = 1 ∨ (z : Perm (Fin 4)) = swap 0 2 * swap 1 3) := by decide +kernel
    refine ⟨P, D8_eq.symm, D8_card, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      rw [gens, Vsub, Vset]
    · intro g
      rw [← Vset, mem]
      have key : ∀ g : Perm (Fin 4), g ∈ D8 ∧ sign g = 1 ↔ g ∈ V4set := by decide +kernel
      rw [mem_alternatingGroup]; exact key g
    · have comm : ∀ z : D8, z ∈ _root_.commutator D8 ↔
          (z : Perm (Fin 4)) = 1 ∨ (z : Perm (Fin 4)) = swap 0 2 * swap 1 3 := by
        intro z
        constructor
        · intro h
          rw [commutator_eq_closure] at h
          induction h using closure_induction with
          | mem x hx =>
            obtain ⟨a, b, rfl⟩ := hx
            have key : ∀ a b : D8, ((⁅a, b⁆ : D8) : Perm (Fin 4)) = 1 ∨
                ((⁅a, b⁆ : D8) : Perm (Fin 4)) = swap 0 2 * swap 1 3 := by decide +kernel
            exact key a b
          | one => exact Or.inl rfl
          | mul x y _ _ hx hy =>
            rcases hx with hx | hx <;> rcases hy with hy | hy <;>
              simp only [Subgroup.coe_mul, hx, hy] <;> decide
          | inv x _ hx =>
            rcases hx with hx | hx <;> simp only [Subgroup.coe_inv, hx] <;> decide
        · rintro (h | h)
          · have : z = 1 := Subtype.ext h
            rw [this]; exact one_mem _
          · have key : ∃ a b : D8, ((⁅a, b⁆ : D8) : Perm (Fin 4)) = swap 0 2 * swap 1 3 := by
              decide +kernel
            obtain ⟨a, b, hab⟩ := key
            have : z = ⁅a, b⁆ := Subtype.ext (h.trans hab.symm)
            rw [this]
            exact commutator_mem_commutator (mem_top _) (mem_top _)
      have zp : ∀ g : Perm (Fin 4), g ∈ zpowers (swap 0 2 * swap 1 3 : Perm (Fin 4)) ↔
          g = 1 ∨ g = swap 0 2 * swap 1 3 := by
        intro g
        constructor
        · intro h
          rw [zpowers_eq_closure] at h
          induction h using closure_induction with
          | mem x hx => exact Or.inr hx
          | one => exact Or.inl rfl
          | mul x y _ _ hx hy =>
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
          | inv x _ hx => rcases hx with rfl | rfl <;> decide
        · rintro (rfl | rfl)
          · exact one_mem _
          · exact mem_zpowers _
      intro z
      rw [zp]
      exact comm z
    · show center D8 = _root_.commutator D8
      ext z
      rw [mem_center_iff, centre]
      constructor
      · rintro (h | h)
        · have : z = 1 := Subtype.ext h
          rw [this]; exact one_mem _
        · have key : ∃ a b : D8, ((⁅a, b⁆ : D8) : Perm (Fin 4)) = swap 0 2 * swap 1 3 := by
            decide +kernel
          obtain ⟨a, b, hab⟩ := key
          have : z = ⁅a, b⁆ := Subtype.ext (h.trans hab.symm)
          rw [this]
          exact commutator_mem_commutator (mem_top _) (mem_top _)
      · intro h
        rw [commutator_eq_closure] at h
        induction h using closure_induction with
        | mem x hx =>
          obtain ⟨a, b, rfl⟩ := hx
          have key : ∀ a b : D8, ((⁅a, b⁆ : D8) : Perm (Fin 4)) = 1 ∨
              ((⁅a, b⁆ : D8) : Perm (Fin 4)) = swap 0 2 * swap 1 3 := by decide +kernel
          exact key a b
        | one => exact Or.inl rfl
        | mul x y _ _ hx hy =>
          rcases hx with hx | hx <;> rcases hy with hy | hy <;>
            simp only [Subgroup.coe_mul, hx, hy] <;> decide
        | inv x _ hx =>
          rcases hx with hx | hx <;> simp only [Subgroup.coe_inv, hx] <;> decide
    · have card2 : Nat.card (_root_.commutator D8) = 2 := by
        have e : ∀ z : D8, z ∈ _root_.commutator D8 ↔
            (z : Perm (Fin 4)) = 1 ∨ (z : Perm (Fin 4)) = swap 0 2 * swap 1 3 := by
          intro z
          constructor
          · intro h
            rw [commutator_eq_closure] at h
            induction h using closure_induction with
            | mem x hx =>
              obtain ⟨a, b, rfl⟩ := hx
              have key : ∀ a b : D8, ((⁅a, b⁆ : D8) : Perm (Fin 4)) = 1 ∨
                  ((⁅a, b⁆ : D8) : Perm (Fin 4)) = swap 0 2 * swap 1 3 := by decide +kernel
              exact key a b
            | one => exact Or.inl rfl
            | mul x y _ _ hx hy =>
              rcases hx with hx | hx <;> rcases hy with hy | hy <;>
                simp only [Subgroup.coe_mul, hx, hy] <;> decide
            | inv x _ hx =>
              rcases hx with hx | hx <;> simp only [Subgroup.coe_inv, hx] <;> decide
          · rintro (h | h)
            · have : z = 1 := Subtype.ext h
              rw [this]; exact one_mem _
            · have key : ∃ a b : D8, ((⁅a, b⁆ : D8) : Perm (Fin 4)) = swap 0 2 * swap 1 3 := by
                decide +kernel
              obtain ⟨a, b, hab⟩ := key
              have : z = ⁅a, b⁆ := Subtype.ext (h.trans hab.symm)
              rw [this]
              exact commutator_mem_commutator (mem_top _) (mem_top _)
        rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
        decide +kernel
      have h := (_root_.commutator D8).card_eq_card_quotient_mul_card_subgroup
      rw [D8_card, card2] at h
      show Nat.card (D8 ⧸ _root_.commutator D8) = 4
      omega
    · obtain ⟨_, _, _, _, hfoc, _, _, ⟨iso⟩⟩ :=
        Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Focal.certificate P
          (Group.Abelianization.of : P →* Group.Abelianization P) (Group.Abelianization.isAbelianization_of _)
      have foc : P.focalSubgroupOf = closure {z : P | (z : Perm (Fin 4)) ∈ V4set} := by
        rw [Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Focal.generators]
        exact gens
      have card4 : Nat.card P.focalSubgroupOf = 4 := by
        have : Nat.card {z : D8 // (z : Perm (Fin 4)) ∈ V4set} = 4 := by
          rw [Nat.card_eq_fintype_card]; decide +kernel
        exact (congrArg (fun H : Subgroup P => Nat.card H) foc).trans
          ((Nat.card_congr (Equiv.subtypeEquivRight Vsub)).trans this)
      rw [Nat.card_congr iso.toEquiv]
      have h := P.focalSubgroupOf.card_eq_card_quotient_mul_card_subgroup
      have h8 : Nat.card P = 8 := D8_card
      rw [card4] at h
      change Nat.card P = _ at h
      omega
  · have card3 : Nat.card (zpowers c3) = 3 := by rw [Nat.card_zpowers, c3_order]
    have pg : IsPGroup 3 (zpowers c3) := IsPGroup.of_card (n := 1) card3
    have idx : (zpowers c3).index = 8 := by
      have h := (zpowers c3).card_mul_index
      rw [card3, S4] at h; omega
    let Q : Sylow 3 (Perm (Fin 4)) := pg.toSylow (by rw [idx]; decide)
    have full : closure {z : Q | ∃ x y : Q, ∃ g : Perm (Fin 4),
          (y : Perm (Fin 4)) = g * x * g⁻¹ ∧ z = x⁻¹ * y} = ⊤ := by
      let t : Q := ⟨c3, mem_zpowers c3⟩
      have gen : t ∈ {z : Q | ∃ x y : Q, ∃ g : Perm (Fin 4),
          (y : Perm (Fin 4)) = g * x * g⁻¹ ∧ z = x⁻¹ * y} := by
        refine ⟨t, t * t, swap 0 1, ?_, ?_⟩
        · show c3 * c3 = swap 0 1 * c3 * (swap 0 1)⁻¹
          decide
        · group
      rw [eq_top_iff]
      rintro ⟨z, hz⟩ -
      obtain ⟨n, rfl⟩ := hz
      exact zpow_mem (subset_closure gen) n
    refine ⟨Q, rfl, card3, full, ?_, ?_⟩
    · show zpowers c3 ≤ alternatingGroup (Fin 4)
      rw [zpowers_le, mem_alternatingGroup]; decide
    · obtain ⟨_, _, _, _, _, _, _, ⟨iso⟩⟩ :=
        Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Focal.certificate Q
          (Group.Abelianization.of : Q →* Group.Abelianization Q) (Group.Abelianization.isAbelianization_of _)
      have foc : Q.focalSubgroupOf = ⊤ := by
        rw [Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Focal.generators]
        exact full
      rw [Nat.card_congr iso.toEquiv]
      have : Subsingleton (Q ⧸ Q.focalSubgroupOf) := by
        exact QuotientGroup.subsingleton_iff.mpr foc
      exact Nat.card_of_subsingleton 1

/-! ## Exercise 5 -/

private lemma restrict (n p : ℕ) (pp : p.Prime) (pn : p ∣ n)
    (least : ∀ q, q.Prime → q ∣ n → p ≤ q) (h3 : ¬ p ^ 3 ∣ n) (h12 : p = 2 → ¬ 12 ∣ n)
    (G : Type u) [Group G] [Finite G] [IsSimpleGroup G] (hG : Nat.card G = n) :
    ∀ a b : G, a * b = b * a := by
  by_contra h
  have := (Arche.Lessons.GroupProofs.ExtensionsCharacters2.SimpleOrder.order_restriction G h p pp
    (hG ▸ pn) (fun q hq hd => least q hq (hG ▸ hd))).1
  rw [hG] at this
  rcases this with h1 | ⟨h2, h1⟩
  · exact h3 h1
  · exact h12 h2 h1

private lemma least_of (n p : ℕ) (_hn : 0 < n) (h : ∀ q < p, q.Prime → ¬ q ∣ n) :
    ∀ q, q.Prime → q ∣ n → p ≤ q := by
  intro q hq hd
  by_contra hc
  exact h q (by omega) hq hd

/-- x.grp.extensions.burnside-normal-complement.05.solution -/
theorem ex05 :
    (∀ n ∈ ({30, 105, 140, 220, 1001} : Finset ℕ),
      (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (∀ q, q.Prime → q ∣ n → p ≤ q) ∧ ¬ p ^ 3 ∣ n ∧
        (p = 2 → ¬ 12 ∣ n)) ∧
      ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G = n →
        ∀ a b : G, a * b = b * a) ∧
    (8 ∣ 200 ∧ 12 ∣ 300) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G = 200 →
      (∀ P : Sylow 5 G, P.toSubgroup.Normal) ∧ ¬ IsSimpleGroup G) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G = 300 → ¬ IsSimpleGroup G) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨?_, ⟨by decide, by decide⟩, ?_, ?_⟩
  · intro n hn
    have main : ∀ p : ℕ, p.Prime → p ∣ n → (∀ q < p, q.Prime → ¬ q ∣ n) → 0 < n → ¬ p ^ 3 ∣ n →
        (p = 2 → ¬ 12 ∣ n) →
        (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (∀ q, q.Prime → q ∣ n → p ≤ q) ∧ ¬ p ^ 3 ∣ n ∧
          (p = 2 → ¬ 12 ∣ n)) ∧
        ∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G = n →
          ∀ a b : G, a * b = b * a := by
      intro p pp pn lo n0 h3 h12
      have least := least_of n p n0 lo
      refine ⟨⟨p, pp, pn, least, h3, h12⟩, ?_⟩
      intro G _ _ _ hG
      exact restrict n p pp pn least h3 h12 G hG
    have two : ∀ m : ℕ, ∀ q < 2, q.Prime → ¬ q ∣ m := by
      intro m q hq qp
      exact absurd qp.two_le (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact main 2 Nat.prime_two (by decide) (two _) (by decide) (by decide) (by decide)
    · refine main 3 Nat.prime_three (by decide) ?_ (by decide) (by decide) (by decide)
      intro q hq qp
      interval_cases q <;> first | (exact absurd qp (by decide)) | decide
    · exact main 2 Nat.prime_two (by decide) (two _) (by decide) (by decide) (by decide)
    · exact main 2 Nat.prime_two (by decide) (two _) (by decide) (by decide) (by decide)
    · refine main 7 (by norm_num) (by decide) ?_ (by decide) (by decide) (by decide)
      intro q hq qp
      interval_cases q <;> first | (exact absurd qp (by decide)) | decide
  · intro G _ _ hG
    have one : Nat.card (Sylow 5 G) = 1 := by
      let P : Sylow 5 G := default
      have d := P.card_dvd_index
      have m := card_sylow_modEq_one 5 G
      have hP : Nat.card P = 25 := by
        rw [P.card_eq_multiplicity, hG]
        have : (200 : ℕ).factorization 5 = 2 := by
          rw [show (200 : ℕ) = 5 ^ 2 * 8 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
            add_apply, Nat.Prime.factorization_pow Nat.prime_five,
            Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 8)]
          simp
        rw [this]; norm_num
      have hi : P.toSubgroup.index = 8 := by
        have h := P.toSubgroup.card_mul_index
        change Nat.card P * _ = _ at h
        rw [hP, hG] at h; omega
      rw [hi] at d
      have le := Nat.le_of_dvd (by norm_num) d
      unfold Nat.ModEq at m
      interval_cases h : Nat.card (Sylow 5 G) <;> omega
    have normal : ∀ P : Sylow 5 G, P.toSubgroup.Normal := by
      intro P
      have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp one).1
      exact P.normal_of_subsingleton
    refine ⟨normal, ?_⟩
    intro simple
    let P : Sylow 5 G := default
    rcases (normal P).eq_bot_or_eq_top with h | h
    · have : 5 ∣ Nat.card G := by rw [hG]; norm_num
      exact P.ne_bot_of_dvd_card this h
    · have : P.toSubgroup.index = 1 := by rw [h, index_top]
      have pg : IsPGroup 5 G := by
        have := P.isPGroup
        rw [h] at this
        exact this.of_equiv topEquiv
      obtain ⟨k, hk⟩ := pg.exists_card_eq
      rw [hG] at hk
      have : 2 ∣ 5 ^ k := hk ▸ (by norm_num)
      have := Nat.prime_two.dvd_of_dvd_pow this
      omega
  · intro G _ _ hG simple
    let P : Sylow 5 G := default
    have hP : Nat.card P = 25 := by
      rw [P.card_eq_multiplicity, hG]
      have : (300 : ℕ).factorization 5 = 2 := by
        rw [show (300 : ℕ) = 5 ^ 2 * 12 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
          add_apply, Nat.Prime.factorization_pow Nat.prime_five,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 12)]
        simp
      rw [this]; norm_num
    have hi : P.toSubgroup.index = 12 := by
      have h := P.toSubgroup.card_mul_index
      change Nat.card P * _ = _ at h
      rw [hP, hG] at h; omega
    have d := P.card_dvd_index
    rw [hi] at d
    have le := Nat.le_of_dvd (by norm_num) d
    have m := card_sylow_modEq_one 5 G
    unfold Nat.ModEq at m
    have six : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
      interval_cases h : Nat.card (Sylow 5 G) <;> omega
    rcases six with one | six
    · have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp one).1
      rcases (P.normal_of_subsingleton).eq_bot_or_eq_top with h | h
      · have : 5 ∣ Nat.card G := by rw [hG]; norm_num
        exact P.ne_bot_of_dvd_card this h
      · rw [h, index_top] at hi
        omega
    · -- the action on the six Sylow subgroups
      let f : G →* Perm (Sylow 5 G) := MulAction.toPermHom G (Sylow 5 G)
      have inj : Function.Injective f := by
        rw [← MonoidHom.ker_eq_bot_iff]
        rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with h | h
        · exact h
        · exfalso
          have : Subsingleton (Sylow 5 G) := by
            refine ⟨fun a b => ?_⟩
            obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a b
            have hk : g ∈ f.ker := by rw [h]; trivial
            have := DFunLike.congr_fun (MonoidHom.mem_ker.mp hk) a
            rw [← hg]
            exact this.symm
          have := (Nat.card_eq_one_iff_unique (α := Sylow 5 G)).mpr ⟨this, ⟨P⟩⟩
          omega
      have d2 := Subgroup.card_dvd_of_injective f inj
      rw [hG, Nat.card_perm, six] at d2
      have : Nat.factorial 6 = 720 := rfl
      rw [this] at d2
      omega

/-! ## Exercise 6 -/

private abbrev V4 : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {g | g * g = 1}
  one_mem' := by simp
  mul_mem' := by
    have key : ∀ a b : alternatingGroup (Fin 4), a * a = 1 → b * b = 1 → (a * b) * (a * b) = 1 := by
      decide +kernel
    exact fun {a b} ha hb => key a b ha hb
  inv_mem' := by
    intro a ha
    show a⁻¹ * a⁻¹ = 1
    rw [← mul_inv_rev, show a * a = 1 from ha, inv_one]

private instance : DecidablePred (· ∈ V4) := fun g => inferInstanceAs (Decidable (g * g = 1))

private lemma A4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma V4_card : Nat.card V4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

private lemma A4_two : ∀ P : Sylow 2 (alternatingGroup (Fin 4)), P.toSubgroup = V4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro P
  have pg : IsPGroup 2 V4 := IsPGroup.of_card (n := 2) V4_card
  have nor : V4.Normal := ⟨fun a ha g => by
    have ha' : a * a = 1 := ha
    show (g * a * g⁻¹) * (g * a * g⁻¹) = 1
    have : (g * a * g⁻¹) * (g * a * g⁻¹) = g * (a * a) * g⁻¹ := by group
    rw [this, ha']; group⟩
  have idx : V4.index = 3 := by
    have h := V4.card_mul_index
    rw [V4_card, A4_card] at h; omega
  let Q : Sylow 2 (alternatingGroup (Fin 4)) := pg.toSylow (by rw [idx]; decide)
  have : (Q : Subgroup (alternatingGroup (Fin 4))).Normal := nor
  have : Subsingleton (Sylow 2 (alternatingGroup (Fin 4))) :=
    ⟨fun a b => by
      have := Sylow.unique_of_normal Q this
      exact (this.eq_default a).trans (this.eq_default b).symm⟩
  rw [Subsingleton.elim P Q]; rfl

private lemma A4_no_index4 : ∀ K : Subgroup (alternatingGroup (Fin 4)), K.Normal → K.index ≠ 4 := by
  intro K _ h
  have hc : Nat.card K = 3 := by
    have := K.card_mul_index
    rw [h, A4_card] at this; omega
  have mem : ∀ g : alternatingGroup (Fin 4), g ^ 3 = 1 → g ∈ K := by
    intro g hg
    have h1 : (QuotientGroup.mk' K g) ^ 3 = 1 := by rw [← map_pow, hg, map_one]
    have h2 : (QuotientGroup.mk' K g) ^ 4 = 1 := by
      have : Nat.card (alternatingGroup (Fin 4) ⧸ K) = 4 := h
      have e := pow_card_eq_one' (x := QuotientGroup.mk' K g)
      rwa [this] at e
    have : QuotientGroup.mk' K g = 1 := by
      rw [pow_succ, h1, one_mul] at h2; exact h2
    exact (QuotientGroup.eq_one_iff g).mp this
  have le := Nat.card_le_card_of_injective
    (fun g : {g : alternatingGroup (Fin 4) // g ^ 3 = 1} => (⟨g.1, mem g.1 g.2⟩ : K))
    (fun a b hab => Subtype.ext (Subtype.mk.inj hab))
  have : Nat.card {g : alternatingGroup (Fin 4) // g ^ 3 = 1} = 9 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  omega

private def act (n m : ℕ) (u : (ZMod n)ˣ) (h : u ^ m = 1) [NeZero m] :
    Multiplicative (ZMod m) →* MulAut (Multiplicative (ZMod n)) where
  toFun k := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod n) (u ^ k.toAdd.val))
  map_one' := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd ((u ^ (0 : ZMod m).val) • x.toAdd) = x
    simp
  map_mul' a b := by
    have hv : u ^ (a.toAdd + b.toAdd).val = u ^ a.toAdd.val * u ^ b.toAdd.val := by
      rw [← pow_add, ZMod.val_add]
      conv_rhs => rw [← Nat.mod_add_div (a.toAdd.val + b.toAdd.val) m]
      rw [pow_add, pow_mul, h, one_pow, mul_one]
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd ((u ^ (a.toAdd + b.toAdd).val) • x.toAdd) =
      Multiplicative.ofAdd ((u ^ a.toAdd.val) • ((u ^ b.toAdd.val) • x.toAdd))
    rw [hv, mul_smul]

/-- x.grp.extensions.burnside-normal-complement.06.solution -/
theorem ex06 :
    (∀ (G : Type u) [Group G] [Finite G] (m : ℕ), Odd m → Nat.card G = 4 * m →
      (∀ P : Sylow 2 G, IsCyclic P) →
      ∃ K : Subgroup G, K.Normal ∧ K.index = 4 ∧ Nat.card K = m) ∧
    (Nat.card (QuaternionGroup 3) = 12 ∧ (∀ P : Sylow 2 (QuaternionGroup 3), IsCyclic P) ∧
      (zpowers (QuaternionGroup.a 2 : QuaternionGroup 3)).Normal ∧
      (zpowers (QuaternionGroup.a 2 : QuaternionGroup 3)).index = 4) ∧
    (∃ φ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 5)), Function.Injective φ ∧
      Nat.card (SemidirectProduct (Multiplicative (ZMod 5)) (Multiplicative (ZMod 4)) φ) = 20 ∧
      (SemidirectProduct.inl (φ := φ)).range.Normal ∧
      (SemidirectProduct.inl (φ := φ)).range.index = 4 ∧
      (∀ P : Sylow 2 (SemidirectProduct (Multiplicative (ZMod 5)) (Multiplicative (ZMod 4)) φ),
        IsCyclic P)) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 4 * 3 ∧
      (∀ P : Sylow 2 (alternatingGroup (Fin 4)), Nat.card P = 4 ∧ ∀ x : P, x * x = 1) ∧
      (∀ K : Subgroup (alternatingGroup (Fin 4)), K.Normal → K.index ≠ 4) ∧
      Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
      (∀ R : Sylow 3 (alternatingGroup (Fin 4)), ¬ R.toSubgroup.Normal)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- a cyclic subgroup of order 4 with odd index makes all Sylow 2-subgroups cyclic
  have cyc : ∀ (G : Type) [Group G] [Finite G] (x : G) (k : ℕ), orderOf x = 4 → Odd k →
      Nat.card G = 4 * k → ∀ P : Sylow 2 G, IsCyclic P := by
    intro G _ _ x k hx hk hG P
    have c4 : Nat.card (zpowers x) = 4 := by rw [Nat.card_zpowers, hx]
    have pg : IsPGroup 2 (zpowers x) := IsPGroup.of_card (n := 2) c4
    have idx : (zpowers x).index = k := by
      have h := (zpowers x).card_mul_index
      rw [c4, hG] at h; omega
    let Q : Sylow 2 G := pg.toSylow (by
      rw [idx]; exact Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hk) |> fun h => by omega)
    have : IsCyclic Q := inferInstanceAs (IsCyclic (zpowers x))
    exact isCyclic_of_surjective (Q.equiv P) (Q.equiv P).surjective
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ m hm hG hc
    let P : Sylow 2 G := default
    obtain ⟨_, K, hK, hcomp, _, hidx, _, _⟩ :=
      Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Sign.certificate P (hc P)
    obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
    have h := P.toSubgroup.card_mul_index
    change Nat.card P * _ = _ at h
    rw [ha, hG] at h
    have odd_i : ¬ 2 ∣ P.toSubgroup.index := P.not_dvd_index
    have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
    have a2 : a = 2 := by
      match a, h with
      | 0, h => exact absurd (show 2 ∣ P.toSubgroup.index by
          rw [pow_zero, one_mul] at h; omega) odd_i
      | 1, h => exact absurd (show 2 ∣ P.toSubgroup.index by
          rw [pow_one] at h; omega) odd_i
      | 2, _ => rfl
      | b + 3, h =>
        rw [pow_add, show (2 : ℕ) ^ 3 = 8 from rfl] at h
        have : 8 ∣ 4 * m := ⟨2 ^ b * P.toSubgroup.index, by rw [← h]; ring⟩
        omega
    have h4 : K.index = 4 := by rw [hidx, ha, a2]; norm_num
    refine ⟨K, hK, h4, ?_⟩
    have := K.card_mul_index
    rw [h4, hG] at this; omega
  · have c12 : Nat.card (QuaternionGroup 3) = 12 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have o4 : orderOf (QuaternionGroup.xa 0 : QuaternionGroup 3) = 4 := QuaternionGroup.orderOf_xa 0
    have o3 : orderOf (QuaternionGroup.a 2 : QuaternionGroup 3) = 3 := by
      exact orderOf_eq_prime (by decide) (by decide)
    refine ⟨c12, cyc _ _ 3 o4 (by decide) c12, ?_, ?_⟩
    · refine ⟨fun x hx g => ?_⟩
      have key : ∀ g : QuaternionGroup 3, g * QuaternionGroup.a 2 * g⁻¹ = QuaternionGroup.a 2 ∨
          g * QuaternionGroup.a 2 * g⁻¹ = (QuaternionGroup.a 2)⁻¹ := by decide
      obtain ⟨n, rfl⟩ := hx
      simp only [← conj_zpow]
      rcases key g with h | h
      · rw [h]; exact zpow_mem (mem_zpowers _) _
      · rw [h]; exact zpow_mem (inv_mem (mem_zpowers _)) _
    · have h := (zpowers (QuaternionGroup.a 2 : QuaternionGroup 3)).card_mul_index
      rw [Nat.card_zpowers, o3, c12] at h; omega
  · let u : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    have hu : u ^ 4 = 1 := by decide
    let φ := act 5 4 u hu
    have inj : Function.Injective φ := by
      intro a b h
      have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 5))
      have key : ∀ i j : ZMod 4, (u ^ i.val) • (1 : ZMod 5) = (u ^ j.val) • (1 : ZMod 5) → i = j := by
        decide
      exact Multiplicative.toAdd.injective (key _ _ (Multiplicative.ofAdd.injective h1))
    have c5 : Nat.card (Multiplicative (ZMod 5)) = 5 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have c4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have c20 : Nat.card (SemidirectProduct (Multiplicative (ZMod 5)) (Multiplicative (ZMod 4)) φ)
        = 20 := by
      rw [SemidirectProduct.card, c5, c4]
    have : Finite (SemidirectProduct (Multiplicative (ZMod 5)) (Multiplicative (ZMod 4)) φ) :=
      Nat.finite_of_card_ne_zero (by rw [c20]; norm_num)
    have o4 : orderOf (SemidirectProduct.inr (φ := φ) (Multiplicative.ofAdd (1 : ZMod 4))) = 4 := by
      rw [orderOf_injective _ SemidirectProduct.inr_injective, orderOf_ofAdd_eq_addOrderOf,
        ZMod.addOrderOf_one]
    refine ⟨φ, inj, c20, ?_, ?_, cyc _ _ 5 o4 (by decide) c20⟩
    · rw [SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
    · have h := (SemidirectProduct.inl (φ := φ)).range.card_mul_index
      have : Nat.card (SemidirectProduct.inl (φ := φ)).range = 5 :=
        (Nat.card_congr (MonoidHom.ofInjective
          (SemidirectProduct.inl_injective (φ := φ))).toEquiv).symm.trans c5
      rw [this, c20] at h; omega
  · refine ⟨A4_card, ?_, A4_no_index4, ?_⟩
    · intro P
      have e : Nat.card P = 4 := by
        rw [A4_two P, V4_card]
      refine ⟨e, fun x => ?_⟩
      have : (x : alternatingGroup (Fin 4)) ∈ V4 := by rw [← A4_two P]; exact x.2
      exact Subtype.ext this
    · have nn : ∀ R : Sylow 3 (alternatingGroup (Fin 4)), ¬ R.toSubgroup.Normal := by
        intro R hR
        have h3 : Nat.card R = 3 := by
          rw [R.card_eq_multiplicity, A4_card]
          have : (12 : ℕ).factorization 3 = 1 := by
            rw [show (12 : ℕ) = 3 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
              add_apply, Nat.Prime.factorization Nat.prime_three,
              Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
            simp
          rw [this, pow_one]
        have i4 : R.toSubgroup.index = 4 := by
          have := R.toSubgroup.card_mul_index
          change Nat.card R * _ = _ at this
          rw [h3, A4_card] at this; omega
        exact A4_no_index4 _ hR i4
      refine ⟨?_, nn⟩
      let R : Sylow 3 (alternatingGroup (Fin 4)) := default
      have i := R.card_dvd_index
      have m := card_sylow_modEq_one 3 (alternatingGroup (Fin 4))
      have h3 : 3 ∣ Nat.card R.toSubgroup := R.dvd_card_of_dvd_card (by rw [A4_card]; norm_num)
      have i4 : R.toSubgroup.index ∣ 4 := by
        have h := R.toSubgroup.card_mul_index
        rw [A4_card] at h
        have cop : Nat.Coprime R.toSubgroup.index 3 :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr R.not_dvd_index).symm
        have : R.toSubgroup.index ∣ 3 * 4 := ⟨Nat.card R.toSubgroup, by
          rw [show (3 : ℕ) * 4 = 12 from rfl, ← h, mul_comm]⟩
        exact cop.dvd_of_dvd_mul_left this
      have d4 := i.trans i4
      have le := Nat.le_of_dvd (by norm_num) d4
      unfold Nat.ModEq at m
      have ne1 : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) ≠ 1 := by
        intro one
        have : Subsingleton (Sylow 3 (alternatingGroup (Fin 4))) :=
          (Nat.card_eq_one_iff_unique.mp one).1
        exact nn R R.normal_of_subsingleton
      interval_cases h : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) <;> omega

/-! ## Exercise 7 -/

open scoped IsMulCommutative in
/-- x.grp.extensions.burnside-normal-complement.07.solution -/
theorem ex07 (P : Sylow 2 (alternatingGroup (Fin 4))) :
    -- step 1
    IsMulCommutative P ∧ ∀ [IsMulCommutative P],
    -- the other steps
    Nat.card P = 4 ∧ P.toSubgroup.index = 3 ∧ P.toSubgroup.Normal ∧
    normalizer (P : Set (alternatingGroup (Fin 4))) = ⊤ ∧
    (∀ x y : alternatingGroup (Fin 4), x ∈ P → y ∈ P → (∃ g, y = g * x * g⁻¹) →
      ∃ u ∈ normalizer (P : Set (alternatingGroup (Fin 4))), y = u * x * u⁻¹) ∧
    (∀ x ∈ P, x * x = 1 ∧ x ^ 3 = x) ∧
    -- step 5 is false
    (∃ u ∈ normalizer (P : Set (alternatingGroup (Fin 4))), u ∉ P ∧ orderOf u = 3 ∧
      ∃ x ∈ P, u * x ≠ x * u ∧ u⁻¹ * x * u ≠ x) ∧
    (¬ ∀ u ∈ normalizer (P : Set (alternatingGroup (Fin 4))), ∀ x ∈ P, u * x = x * u) ∧
    -- what the transfer is
    (∃ c : alternatingGroup (Fin 4), orderOf c = 3 ∧
      (∀ g : alternatingGroup (Fin 4), g ∈ P ∨ c⁻¹ * g ∈ P ∨ (c * c)⁻¹ * g ∈ P) ∧
      c ∉ P ∧ c * c ∉ P ∧
      ∀ x ∈ P, x ≠ 1 →
        (∀ t : alternatingGroup (Fin 4), t⁻¹ * x * t ∈ P) ∧
        x ≠ c⁻¹ * x * c ∧ x ≠ (c * c)⁻¹ * x * (c * c) ∧
        c⁻¹ * x * c ≠ (c * c)⁻¹ * x * (c * c) ∧
        x * (c⁻¹ * x * c) * ((c * c)⁻¹ * x * (c * c)) = 1) ∧
    (∀ x : alternatingGroup (Fin 4),
      MonoidHom.transfer (MonoidHom.id P) x = 1) ∧
    closure {z : P | ∃ x y : P, ∃ g : alternatingGroup (Fin 4),
      (y : alternatingGroup (Fin 4)) = g * x * g⁻¹ ∧ z = x⁻¹ * y} = ⊤ ∧
    (∀ K : Subgroup (alternatingGroup (Fin 4)), K.Normal → Nat.card K ≠ 3) ∧
    -- step 3, the cycle formula, and the passage from step 5 to `V x = x ^ 3`
    (∀ x : alternatingGroup (Fin 4),
      (∑ᶠ q : Quotient (MulAction.orbitRel (zpowers x)
          (alternatingGroup (Fin 4) ⧸ P.toSubgroup)),
        Function.minimalPeriod (x • ·) q.out) = 3 ∧
      (∃ h : ∀ q : Quotient (MulAction.orbitRel (zpowers x)
            (alternatingGroup (Fin 4) ⧸ P.toSubgroup)),
          q.out.out⁻¹ * x ^ Function.minimalPeriod (x • ·) q.out * q.out.out ∈ P.toSubgroup,
        MonoidHom.transfer (MonoidHom.id P) x = ∏ᶠ q, (⟨_, h q⟩ : P)) ∧
      (∀ hx : x ∈ P.toSubgroup,
        (∀ q : Quotient (MulAction.orbitRel (zpowers x)
            (alternatingGroup (Fin 4) ⧸ P.toSubgroup)),
          q.out.out⁻¹ * x ^ Function.minimalPeriod (x • ·) q.out * q.out.out =
            x ^ Function.minimalPeriod (x • ·) q.out) →
        MonoidHom.transfer (MonoidHom.id P) x = (⟨x, hx⟩ : P) ^ 3)) ∧
    -- steps 6 and 7 follow from step 5
    (∀ (G : Type) [Group G] [Finite G] (Q : Subgroup G), Nat.card Q = 4 → Q.index = 3 →
      (∀ x : Q, x * x = 1) → ∀ V : G →* Q, (∀ x : Q, V x = x ^ 3) →
      (∀ x : Q, V x = x ^ 3 ∧ V x = x) ∧ Function.Surjective V ∧ V.ker.Normal ∧
        Nat.card V.ker = 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : P.toSubgroup = V4 := A4_two P
  have mem : ∀ x, x ∈ P ↔ x * x = 1 := fun x => by
    change x ∈ P.toSubgroup ↔ _
    rw [hP]; rfl
  have c4 : Nat.card P = 4 := by
    rw [hP, V4_card]
  have i3 : P.toSubgroup.index = 3 := by
    have h := P.toSubgroup.card_mul_index
    change Nat.card P * _ = _ at h
    rw [c4, A4_card] at h; omega
  have nor : P.toSubgroup.Normal := by
    refine ⟨fun a ha g => ?_⟩
    have ha' : a * a = 1 := (mem a).mp ha
    refine (mem _).mpr ?_
    have : (g * a * g⁻¹) * (g * a * g⁻¹) = g * (a * a) * g⁻¹ := by group
    rw [this, ha']; group
  have Ntop : normalizer (P : Set (alternatingGroup (Fin 4))) = ⊤ :=
    normalizer_eq_top_iff.mpr nor
  let c : alternatingGroup (Fin 4) := ⟨c3, by rw [mem_alternatingGroup]; decide⟩
  have oc : orderOf c = 3 := by
    rw [← Subgroup.orderOf_coe]; exact c3_order
  let d : alternatingGroup (Fin 4) := ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩
  have dP : d ∈ P := (mem d).mpr (by decide)
  have cP : c ∉ P := fun h => absurd ((mem c).mp h) (by decide)
  have nc : c * d ≠ d * c ∧ c⁻¹ * d * c ≠ d := by decide
  have comm : IsMulCommutative P := by
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    have key : ∀ x y : alternatingGroup (Fin 4), x * x = 1 → y * y = 1 → x * y = y * x := by
      decide +kernel
    exact key _ _ ((mem _).mp a.2) ((mem _).mp b.2)
  refine ⟨comm, ?_⟩
  intro _
  have trans1 : ∀ x : alternatingGroup (Fin 4), MonoidHom.transfer (MonoidHom.id P) x = 1 := by
    intro x
    set V := MonoidHom.transfer (MonoidHom.id P)
    have sq : ∀ z : P, z * z = 1 := fun z => Subtype.ext ((mem _).mp z.2)
    have cube : ∀ y : alternatingGroup (Fin 4), y ^ 3 = 1 → V y = 1 := by
      intro y hy
      have h3 : V y ^ 3 = 1 := by rw [← map_pow, hy, map_one]
      rwa [pow_succ, pow_two, sq, one_mul] at h3
    have gen : ∀ y : alternatingGroup (Fin 4), y ^ 3 = 1 ∨
        ∃ a b : alternatingGroup (Fin 4), a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ y = a * b := by decide +kernel
    rcases gen x with h | ⟨a, b, ha, hb, rfl⟩
    · exact cube x h
    · rw [map_mul, cube a ha, cube b hb, one_mul]
  have step3 : ∀ x : alternatingGroup (Fin 4),
      (∑ᶠ q : Quotient (MulAction.orbitRel (zpowers x)
          (alternatingGroup (Fin 4) ⧸ P.toSubgroup)),
        Function.minimalPeriod (x • ·) q.out) = 3 ∧
      (∃ h : ∀ q : Quotient (MulAction.orbitRel (zpowers x)
            (alternatingGroup (Fin 4) ⧸ P.toSubgroup)),
          q.out.out⁻¹ * x ^ Function.minimalPeriod (x • ·) q.out * q.out.out ∈ P.toSubgroup,
        MonoidHom.transfer (MonoidHom.id P) x = ∏ᶠ q, (⟨_, h q⟩ : P)) ∧
      (∀ hx : x ∈ P.toSubgroup,
        (∀ q : Quotient (MulAction.orbitRel (zpowers x)
            (alternatingGroup (Fin 4) ⧸ P.toSubgroup)),
          q.out.out⁻¹ * x ^ Function.minimalPeriod (x • ·) q.out * q.out.out =
            x ^ Function.minimalPeriod (x • ·) q.out) →
        MonoidHom.transfer (MonoidHom.id P) x = (⟨x, hx⟩ : P) ^ 3) := by
    intro x
    have := Fintype.ofFinite (Quotient (MulAction.orbitRel (zpowers x)
      (alternatingGroup (Fin 4) ⧸ P.toSubgroup)))
    have sum : (∑ q : Quotient (MulAction.orbitRel (zpowers x)
          (alternatingGroup (Fin 4) ⧸ P.toSubgroup)),
        Function.minimalPeriod (x • ·) q.out) = 3 := by
      rw [← i3, index, Nat.card_congr (MulAction.selfEquivSigmaOrbits (zpowers x)
        (alternatingGroup (Fin 4) ⧸ P.toSubgroup)), Nat.card_sigma]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Nat.card_congr (MulAction.orbitZPowersEquiv x q.out), Nat.card_zmod]
    have mem' : ∀ q : Quotient (MulAction.orbitRel (zpowers x)
          (alternatingGroup (Fin 4) ⧸ P.toSubgroup)),
        q.out.out⁻¹ * x ^ Function.minimalPeriod (x • ·) q.out * q.out.out ∈ P.toSubgroup :=
      fun q => QuotientGroup.out_conj_pow_minimalPeriod_mem P.toSubgroup x q.out
    have formula : MonoidHom.transfer (MonoidHom.id P) x = ∏ q, (⟨_, mem' q⟩ : P) := by
      exact MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot (MonoidHom.id P) x
    refine ⟨by rw [finsum_eq_sum_of_fintype]; exact sum,
      ⟨mem', by rw [finprod_eq_prod_of_fintype]; exact formula⟩, fun hx h => ?_⟩
    rw [formula, ← sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun q _ => Subtype.ext (h q))
  have steps67 : ∀ (G : Type) [Group G] [Finite G] (Q : Subgroup G), Nat.card Q = 4 →
      Q.index = 3 → (∀ x : Q, x * x = 1) → ∀ V : G →* Q, (∀ x : Q, V x = x ^ 3) →
      (∀ x : Q, V x = x ^ 3 ∧ V x = x) ∧ Function.Surjective V ∧ V.ker.Normal ∧
        Nat.card V.ker = 3 := by
    intro G _ _ Q c4 i3 sq V hV
    have fix : ∀ x : Q, V x = x := fun x => by
      rw [hV, pow_succ, pow_two, sq, one_mul]
    have sur : Function.Surjective V := fun x => ⟨x, fix x⟩
    refine ⟨fun x => ⟨hV x, fix x⟩, sur, inferInstance, ?_⟩
    have h1 := V.ker.card_mul_index
    rw [index_ker, V.range_eq_top.mpr sur, card_top, c4, ← Q.card_mul_index, c4, i3] at h1
    omega
  refine ⟨c4, i3, nor, Ntop, ?_, ?_, ?_, ?_, ?_, trans1, ?_, ?_, step3, steps67⟩
  · intro x y _ _ ⟨g, hg⟩
    exact ⟨g, by rw [Ntop]; trivial, hg⟩
  · intro x hx
    have h := (mem x).mp hx
    exact ⟨h, by rw [pow_succ, pow_two, h, one_mul]⟩
  · exact ⟨c, by rw [Ntop]; trivial, cP, oc, d, dP, nc⟩
  · intro h
    exact nc.1 (h c (by rw [Ntop]; trivial) d dP)
  · refine ⟨c, oc, ?_, cP, ?_, ?_⟩
    · intro g
      simp only [mem]
      have key : ∀ g : alternatingGroup (Fin 4), g * g = 1 ∨ (c⁻¹ * g) * (c⁻¹ * g) = 1 ∨
          ((c * c)⁻¹ * g) * ((c * c)⁻¹ * g) = 1 := by decide +kernel
      exact key g
    · rw [mem]; decide
    · intro x hx hx1
      have h2 := (mem x).mp hx
      constructor
      · intro t
        have := nor.conj_mem x hx t⁻¹
        rwa [inv_inv] at this
      · have key : ∀ x : alternatingGroup (Fin 4), x * x = 1 → x ≠ 1 →
            x ≠ c⁻¹ * x * c ∧ x ≠ (c * c)⁻¹ * x * (c * c) ∧
            c⁻¹ * x * c ≠ (c * c)⁻¹ * x * (c * c) ∧
            x * (c⁻¹ * x * c) * ((c * c)⁻¹ * x * (c * c)) = 1 := by decide +kernel
        exact key x h2 hx1
  · have key : ∀ z : alternatingGroup (Fin 4), z * z = 1 →
        ∃ x g : alternatingGroup (Fin 4), x * x = 1 ∧ z = x⁻¹ * (g * x * g⁻¹) := by decide +kernel
    rw [eq_top_iff]
    intro z _
    obtain ⟨x, g, hx, hz⟩ := key z ((mem _).mp z.2)
    have hx' : x ∈ P := (mem x).mpr hx
    have hy : g * x * g⁻¹ ∈ P := nor.conj_mem x hx' g
    exact subset_closure ⟨⟨x, hx'⟩, ⟨_, hy⟩, g, rfl, Subtype.ext hz⟩
  · intro K hK h3
    refine A4_no_index4 K hK ?_
    have := K.card_mul_index
    rw [h3, A4_card] at this; omega

/-! ## Exercise 8 -/

private lemma step3 {G : Type*} [Group G] [Finite G] (hodd : Odd (Nat.card G))
    (P : Sylow 3 G) (hP : Nat.card P = 3) :
    normalizer (P : Set G) = centralizer (P : Set G) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cyc : IsCyclic P := isCyclic_of_prime_card hP
  have d2 := Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Aut.index_dvd P cyc
  have dG : (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ∣ Nat.card G :=
    (relIndex_dvd_card ..).trans (card_subgroup_dvd_card _)
  have one : (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) = 1 := by
    have le := Nat.le_of_dvd (by norm_num) d2
    have m := Nat.odd_iff.mp hodd
    have pos : 0 < (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) :=
      Nat.pos_of_dvd_of_pos d2 (by norm_num)
    have : (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ≠ 2 := by
      intro h
      rw [h] at dG
      omega
    omega
  exact le_antisymm (relIndex_eq_one.mp one) (centralizer_le_normalizer _)

private lemma sylow3 {G : Type*} [Group G] [Finite G] (h3 : 3 ∣ Nat.card G)
    (h9 : ¬ 9 ∣ Nat.card G) (P : Sylow 3 G) : Nat.card P = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
  have d3 : 3 ∣ Nat.card P := P.dvd_card_of_dvd_card h3
  have dv : Nat.card P ∣ Nat.card G := card_subgroup_dvd_card P.toSubgroup
  change Nat.card P = _ at ha
  match a, ha with
  | 0, ha => rw [ha] at d3; omega
  | 1, ha => rw [ha, pow_one]
  | b + 2, ha =>
    rw [ha, pow_add] at dv
    exact absurd ((dvd_mul_left (3 ^ 2) (3 ^ b)).trans dv) h9

/-- x.grp.extensions.burnside-normal-complement.08.solution -/
theorem ex08 :
    (∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → 3 ∣ Nat.card G →
      ¬ 9 ∣ Nat.card G → ∀ P : Sylow 3 G,
      (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) = 1 ∧
      normalizer (P : Set G) = centralizer (P : Set G) ∧
      ∃ K : Subgroup G, K.Normal ∧ Nat.card K = Nat.card G / 3) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 21 → (¬ ∀ a b : G, a * b = b * a) →
      ∀ P : Sylow 3 G, normalizer (P : Set G) = P.toSubgroup ∧
        ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' P.toSubgroup ∧ Nat.card K = 7) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 21 ∧ ¬ ∀ a b : G, a * b = b * a) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ hodd h3 h9 P
    have hP := sylow3 h3 h9 P
    have eq := step3 hodd P hP
    refine ⟨relIndex_eq_one.mpr eq.le, eq, ?_⟩
    have hc := MonoidHom.ker_transferSylow_isComplement' P eq.le
    refine ⟨(MonoidHom.transferSylow P eq.le).ker, inferInstance, ?_⟩
    have h := hc.card_mul_card
    change _ * Nat.card P = _ at h
    rw [hP] at h
    omega
  · intro G _ hG nab P
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
    have hP := sylow3 (G := G) (by rw [hG]; norm_num) (by rw [hG]; norm_num) P
    have eq := step3 (G := G) (by rw [hG]; decide) P hP
    have hc := MonoidHom.ker_transferSylow_isComplement' P eq.le
    have h7 : Nat.card (MonoidHom.transferSylow P eq.le).ker = 7 := by
      have h := hc.card_mul_card
      change _ * Nat.card P = _ at h
      rw [hP, hG] at h; omega
    refine ⟨?_, (MonoidHom.transferSylow P eq.le).ker, inferInstance, hc, h7⟩
    have le : P.toSubgroup ≤ normalizer (P : Set G) := P.toSubgroup.le_normalizer
    have d1 : 3 ∣ Nat.card (normalizer (P : Set G)) := by
      have := card_dvd_of_le le
      change Nat.card P ∣ _ at this
      rwa [hP] at this
    have d2 : Nat.card (normalizer (P : Set G)) ∣ 21 := hG ▸ card_subgroup_dvd_card _
    have cases : Nat.card (normalizer (P : Set G)) = 3 ∨
        Nat.card (normalizer (P : Set G)) = 21 := by
      obtain ⟨k, hk⟩ := d1
      rw [hk] at d2 ⊢
      have : k ∣ 7 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 3) d2
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp this with h | h <;> omega
    rcases cases with h | h
    · symm
      refine eq_of_le_of_card_ge le ?_
      rw [h, hP]
    · exfalso
      apply nab
      have top : normalizer (P : Set G) = ⊤ := eq_top_of_card_eq _ (by rw [h, hG])
      have central : ∀ x ∈ P, ∀ g : G, g * x = x * g := by
        intro x hx g
        have : g ∈ centralizer (P : Set G) := by rw [← eq, top]; trivial
        exact (Subgroup.mem_centralizer_iff.mp this x hx).symm
      have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      set K := (MonoidHom.transferSylow P eq.le).ker
      have cyc : IsCyclic K := isCyclic_of_prime_card h7
      have Kcomm : ∀ a b : G, a ∈ K → b ∈ K → a * b = b * a := by
        intro a b ha hb
        let := IsCyclic.commGroup (α := K)
        exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : K) ⟨b, hb⟩)
      have Pcomm : ∀ a b : G, a ∈ P → b ∈ P → a * b = b * a := fun a b _ hb => central b hb a
      have sup : K ⊔ P.toSubgroup = ⊤ := hc.sup_eq_top
      intro a b
      have ha : a ∈ K ⊔ P.toSubgroup := by rw [sup]; trivial
      have hb : b ∈ K ⊔ P.toSubgroup := by rw [sup]; trivial
      obtain ⟨k, hk, x, hx, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp ha
      obtain ⟨l, hl, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hb
      have h1 : Commute k l := Kcomm k l hk hl
      have h2 : Commute k y := central y hy k
      have h3 : Commute x l := (central x hx l).symm
      have h4 : Commute x y := Pcomm x y hx hy
      exact ((h1.mul_right h2).mul_left (h3.mul_right h4)).eq
  · let u : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
    have hu : u ^ 3 = 1 := by decide
    let φ := act 7 3 u hu
    refine ⟨SemidirectProduct (Multiplicative (ZMod 7)) (Multiplicative (ZMod 3)) φ,
      inferInstance, ?_, ?_⟩
    · rw [SemidirectProduct.card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; rfl
    · intro h
      have := congrArg SemidirectProduct.left
        (h (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 3)))
          (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7))))
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        one_mul, mul_one, map_one] at this
      have h2 : (u ^ (1 : ZMod 3).val) • (1 : ZMod 7) = 1 := Multiplicative.ofAdd.injective this
      have key : ∀ v : (ZMod 7)ˣ, v.val = 2 → v ^ (1 : ZMod 3).val • (1 : ZMod 7) ≠ 1 := by
        intro v hv
        rw [show (1 : ZMod 3).val = 1 from rfl, pow_one, Units.smul_def, hv]
        decide
      exact key u rfl h2

/-! ## Exercise 9 -/

/-- x.grp.extensions.burnside-normal-complement.09.solution -/
theorem ex09 (G : Type u) [Group G] (hG : Nat.card G = 396) : ¬ IsSimpleGroup G := by
  intro simple
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let P : Sylow 11 G := default
  have hP : Nat.card P = 11 := by
    rw [P.card_eq_multiplicity, hG]
    have : (396 : ℕ).factorization 11 = 1 := by
      rw [show (396 : ℕ) = 11 * 36 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization (by norm_num : Nat.Prime 11),
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 11 ∣ 36)]
      simp
    rw [this, pow_one]
  have hi : P.toSubgroup.index = 36 := by
    have h := P.toSubgroup.card_mul_index
    change Nat.card P * _ = _ at h
    rw [hP, hG] at h; omega
  have d := P.card_dvd_index
  rw [hi] at d
  have le := Nat.le_of_dvd (by norm_num) d
  have m := card_sylow_modEq_one 11 G
  unfold Nat.ModEq at m
  have cases : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 := by
    interval_cases h : Nat.card (Sylow 11 G) <;> omega
  rcases cases with one | twelve
  · have : Subsingleton (Sylow 11 G) := (Nat.card_eq_one_iff_unique.mp one).1
    rcases (P.normal_of_subsingleton).eq_bot_or_eq_top with h | h
    · exact P.ne_bot_of_dvd_card (by rw [hG]; norm_num) h
    · rw [h, index_top] at hi
      omega
  · have hN : (normalizer (P : Set G)).index = 12 := by
      rw [← P.card_eq_index_normalizer]; exact twelve
    have cN : Nat.card (normalizer (P : Set G)) = 33 := by
      have h := (normalizer (P : Set G)).card_mul_index
      rw [hN, hG] at h; omega
    have cyc : IsCyclic P := isCyclic_of_prime_card hP
    have d10 := Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Aut.index_dvd P cyc
    have d33 : (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) ∣ 33 :=
      cN ▸ relIndex_dvd_card ..
    have one : (centralizer (P : Set G)).relIndex (normalizer (P : Set G)) = 1 := by
      have := Nat.dvd_gcd d10 d33
      norm_num at this
      exact relIndex_eq_one.mpr this
    have hc := MonoidHom.ker_transferSylow_isComplement' P (relIndex_eq_one.mp one)
    have h36 : Nat.card (MonoidHom.transferSylow P (relIndex_eq_one.mp one)).ker = 36 := by
      rw [← hc.index_eq_card]; exact hi
    rcases (inferInstance :
        (MonoidHom.transferSylow P (relIndex_eq_one.mp one)).ker.Normal).eq_bot_or_eq_top with h | h
    · rw [h, card_bot] at h36; omega
    · rw [h, card_top, hG] at h36; omega

end Arche.Lessons.Sol.L5.B2
