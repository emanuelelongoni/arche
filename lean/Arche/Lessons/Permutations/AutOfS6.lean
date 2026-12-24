import Mathlib
import Arche.Lessons.Cosets.Statements.IndexMultiplicative
import Arche.Lessons.Permutations.AutPreservingThreeCycles
import Arche.Lessons.Permutations.SymmetricNormal
import Arche.Lessons.Cosets.Lagrange
import Arche.Lessons.Cosets.Statements.Lagrange
import Arche.Lessons.Permutations.AutOfSn

namespace Arche.Lessons.Permutations.AutOfS6

open Equiv

/-- grp.permutations.automorphisms-preserving-point-stabilisers, part 2. -/
-- converse
theorem conjugationMapsPointStabilizer {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    (MulAction.stabilizer (Perm (Fin n)) i).map (MulAut.conj σ).toMonoidHom =
      MulAction.stabilizer (Perm (Fin n)) (σ i) := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    change h i = i at hh
    change σ (h (σ.symm (σ i))) = σ i
    rw [σ.symm_apply_apply, hh]
  · intro hg
    change g (σ i) = σ i at hg
    refine ⟨σ⁻¹ * g * σ, ?_, ?_⟩
    · change σ.symm (g (σ i)) = i
      rw [hg, σ.symm_apply_apply]
    · change σ * (σ⁻¹ * g * σ) * σ⁻¹ = g
      group

/-- grp.permutations.automorphisms-preserving-point-stabilisers and
grp.permutations.index-n-subgroups: in degree at least three, the stabilizers
of distinct points are distinct. -/
private theorem pointStabilizerInjective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (MulAction.stabilizer (Perm (Fin n)) : Fin n → _) := by
  let P (a : Fin n) := MulAction.stabilizer (Perm (Fin n)) a
  intro a b hab
  by_contra hne
  obtain ⟨c, hc⟩ : ∃ c : Fin n, c ∉ ({a, b} : Finset (Fin n)) := by
    by_contra! h
    have hcard := Finset.card_le_card (show Finset.univ ⊆ ({a, b} : Finset (Fin n))
      from fun x _ => h x)
    simp [Finset.card_insert_of_notMem, hne] at hcard
    omega
  have hac : a ≠ c := by
    rintro rfl
    exact hc (by simp)
  have hbc : b ≠ c := by
    rintro rfl
    exact hc (by simp)
  have hs : swap b c ∈ P a := by
    change swap b c a = a
    exact swap_apply_of_ne_of_ne hne hac
  change swap b c ∈ MulAction.stabilizer (Perm (Fin n)) a at hs
  rw [hab] at hs
  change swap b c b = b at hs
  exact hbc (by simpa using hs.symm)

-- transpositions: membership in the intersection is pointwise fixation off {a,b}.
private theorem offPair {n : ℕ} (a b : Fin n) (g : Perm (Fin n)) :
    (∀ k, k ≠ a → k ≠ b → g k = k) ↔ g = 1 ∨ g = swap a b := by
  constructor
  · intro h
    have pair (k : Fin n) (hk : k = a ∨ k = b) : g k = a ∨ g k = b := by
      by_contra! hne
      have he := g.injective (h _ hne.1 hne.2)
      exact hk.elim (fun ha => hne.1 (he.trans ha)) (fun hb => hne.2 (he.trans hb))
    rcases pair a (.inl rfl) with ha | ha
    · left
      have hb : g b = b := (pair b (.inr rfl)).elim
        (fun e => e.trans (g.injective (ha.trans e.symm))) id
      apply Equiv.ext
      intro k
      by_cases ka : k = a
      · subst k; exact ha
      by_cases kb : k = b
      · subst k; exact hb
      exact h k ka kb
    · right
      have hb : g b = a := (pair b (.inr rfl)).elim id
        (fun e => e.trans (g.injective (e.trans ha.symm)))
      apply Equiv.ext
      intro k
      by_cases ka : k = a
      · subst k; rw [ha, swap_apply_left]
      by_cases kb : k = b
      · subst k; rw [hb, swap_apply_right]
      rw [h k ka kb, swap_apply_of_ne_of_ne ka kb]
  · rintro (rfl | rfl) k ka kb
    · rfl
    · exact swap_apply_of_ne_of_ne ka kb

/-- grp.permutations.automorphisms-preserving-point-stabilisers, part 1. -/
theorem preservingPointStabilizerIsInner {n : ℕ} (φ : MulAut (Perm (Fin n)))
    (i j : Fin n)
    (hij : (MulAction.stabilizer (Perm (Fin n)) i).map φ.toMonoidHom =
      MulAction.stabilizer (Perm (Fin n)) j) :
    ∃ σ : Perm (Fin n), φ = MulAut.conj σ := by
  classical
  -- small-degrees
  by_cases hs : n < 3
  · exact ⟨1, AutOfSn.smallDegreeIdentity hs φ⟩
  · have hn : 3 ≤ n := by omega
    -- all-stabilisers
    let P (a : Fin n) := MulAction.stabilizer (Perm (Fin n)) a
    have transport (g : Perm (Fin n)) (a b : Fin n)
        (h : (P a).map φ.toMonoidHom = P b) :
        (P (g a)).map φ.toMonoidHom = P (φ g b) := by
      dsimp [P] at h ⊢
      rw [← conjugationMapsPointStabilizer g a,
        ← conjugationMapsPointStabilizer (φ g) b, Subgroup.map_map, ← h, Subgroup.map_map]
      congr 1
      ext x
      simp [MulAut.conj_apply]
    have hex (a : Fin n) : ∃ b, (P a).map φ.toMonoidHom = P b := by
      refine ⟨φ (swap i a) j, ?_⟩
      simpa using transport (swap i a) i j hij
    -- permutation
    have hP : Function.Injective P := pointStabilizerInjective hn
    choose f hf using hex
    have hfinj : Function.Injective f := by
      intro a b h
      apply hP
      apply (Subgroup.map_injective (f := φ.toMonoidHom) φ.injective)
      rw [hf, hf, h]
    let σ : Perm (Fin n) := Equiv.ofBijective f
      ⟨hfinj, Finite.surjective_of_injective hfinj⟩
    -- transpositions (core)
    have mem (g : Perm (Fin n)) (k : Fin n) : φ g (σ k) = σ k ↔ g k = k := by
      change φ.toMonoidHom g ∈ P (f k) ↔ g ∈ P k
      rw [← hf]
      constructor
      · rintro ⟨x, hx, he⟩
        exact (φ.injective he : x = g) ▸ hx
      · exact fun h => ⟨g, h, rfl⟩
    have intersection (a b : Fin n) (g : Perm (Fin n)) :
        (φ g = 1 ∨ φ g = swap (σ a) (σ b)) ↔ g = 1 ∨ g = swap a b := by
      rw [← offPair, ← offPair]
      constructor
      · intro h k ka kb
        exact (mem g k).mp (h _ (σ.injective.ne ka) (σ.injective.ne kb))
      · intro h l la lb
        obtain ⟨k, rfl⟩ := σ.surjective l
        exact (mem g k).mpr (h _ (mt (congrArg σ) la) (mt (congrArg σ) lb))
    have swaps (a b : Fin n) (hab : a ≠ b) : φ (swap a b) = swap (σ a) (σ b) := by
      refine ((intersection a b _).mpr (.inr rfl)).resolve_left ?_
      intro he
      exact hab (swap_eq_one_iff.mp (φ.injective (he.trans (map_one φ).symm)))
    -- inner
    refine ⟨σ, MulEquiv.ext fun g => ?_⟩
    have hg : g ∈ Subgroup.closure {x : Perm (Fin n) | x.IsSwap} := by
      rw [Perm.closure_isSwap]; trivial
    apply MonoidHom.eqOn_closure (f := φ.toMonoidHom) (g := (MulAut.conj σ).toMonoidHom) _ hg
    rintro _ ⟨a, b, hab, rfl⟩
    change φ (swap a b) = σ * swap a b * σ⁻¹
    rw [swaps a b hab, ← swap_apply_apply]

/-- grp.permutations.automorphisms-preserving-point-stabilisers.proof-transpositions-are-intersections-of-stabilisers -/
theorem stabilizerIntersections (n : ℕ) :
    (∀ (φ : MulAut (Perm (Fin n))) (i j : Fin n),
      (MulAction.stabilizer (Perm (Fin n)) i).map φ.toMonoidHom =
        MulAction.stabilizer (Perm (Fin n)) j →
      ∃ σ : Perm (Fin n), φ = MulAut.conj σ) ∧
    (∀ (σ : Perm (Fin n)) (i : Fin n),
      (MulAction.stabilizer (Perm (Fin n)) i).map (MulAut.conj σ).toMonoidHom =
        MulAction.stabilizer (Perm (Fin n)) (σ i)) :=
  ⟨preservingPointStabilizerIsInner, conjugationMapsPointStabilizer⟩

/-- grp.permutations.automorphisms-preserving-point-stabilisers, both directions. -/
theorem pointStabilizerAutomorphisms (n : ℕ) :
    (∀ (φ : MulAut (Perm (Fin n))) (i j : Fin n),
      (MulAction.stabilizer (Perm (Fin n)) i).map φ.toMonoidHom =
        MulAction.stabilizer (Perm (Fin n)) j →
      ∃ σ : Perm (Fin n), φ = MulAut.conj σ) ∧
    (∀ (σ : Perm (Fin n)) (i : Fin n),
      (MulAction.stabilizer (Perm (Fin n)) i).map (MulAut.conj σ).toMonoidHom =
        MulAction.stabilizer (Perm (Fin n)) (σ i)) :=
  stabilizerIntersections n

/-- grp.permutations.index-n-subgroup-is-s-n-minus-1 and
grp.permutations.transitive-s5-in-s6 use the same kernel bound in degree at least five. -/
private theorem actionKernelEqBot {n : ℕ} (hn : 5 ≤ n) {G : Type*} [Group G]
    (f : Perm (Fin n) →* G) (H : Subgroup (Perm (Fin n)))
    (hle : f.ker ≤ H) (hindex : 2 < H.index) : f.ker = ⊥ := by
  by_contra hne
  have halt := Equiv.Perm.alternatingGroup_le_of_normal
    (N := f.ker) (by simpa using hn) (f.ker.nontrivial_iff_ne_bot.mpr hne)
  have hdvd := Subgroup.index_dvd_of_le (halt.trans hle)
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < n by omega))
  rw [alternatingGroup.index_eq_two] at hdvd
  have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

/-- grp.permutations.index-n-subgroup-is-s-n-minus-1 and grp.permutations.index-n-subgroups.
A faithful index-n coset action is bijective and takes the subgroup onto a
point stabilizer after any choice of numbering. -/
private theorem numberedFaithfulCosetAction {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (hindex : H.index = n)
    (hinj : Function.Injective (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n) ⧸ H))) :
    Function.Bijective (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n) ⧸ H)) ∧
      Nonempty ((Perm (Fin n) ⧸ H) ≃ Fin n) ∧
      ∀ b : (Perm (Fin n) ⧸ H) ≃ Fin n,
        ∃ α : MulAut (Perm (Fin n)),
          α.toMonoidHom =
            b.permCongrHom.toMonoidHom.comp
              (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n) ⧸ H)) ∧
          H.map α.toMonoidHom =
            MulAction.stabilizer (Perm (Fin n)) (b ((1 : Perm (Fin n)) : _ ⧸ H)) := by
  classical
  let G := Perm (Fin n)
  let f := MulAction.toPermHom G (G ⧸ H)
  have hcard : Nat.card (G ⧸ H) = n := hindex
  have hbij : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card f).mpr
    refine ⟨hinj, ?_⟩
    dsimp [G]
    rw [Nat.card_perm, Nat.card_perm, Nat.card_fin, hcard]
  let action := MulEquiv.ofBijective f hbij
  refine ⟨hbij, ⟨Fintype.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard)⟩, fun b => ⟨action.trans b.permCongrHom, rfl, ?_⟩⟩
  let α := action.trans b.permCongrHom
  let base : G ⧸ H := ((1 : G) : G ⧸ H)
  have hfix (g : G) : α g (b base) = b base ↔ g ∈ H := by
    change b (g • b.symm (b base)) = b base ↔ g ∈ H
    rw [b.symm_apply_apply]
    rw [b.injective.eq_iff]
    change g ∈ MulAction.stabilizer G base ↔ g ∈ H
    rw [MulAction.stabilizer_quotient]
  change H.map α.toMonoidHom = MulAction.stabilizer G (b base)
  ext g
  obtain ⟨x, rfl⟩ := α.surjective g
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (hfix x).mpr (α.injective hxy ▸ hy)
  · intro hx
    exact ⟨x, (hfix x).mp hx, rfl⟩

/-- grp.permutations.index-n-subgroup-is-s-n-minus-1, parts 1 and 2 for n ≥ 5.
For any numbering of the left cosets, the numbered action maps H onto the
stabilizer of the point corresponding to the identity coset. -/
theorem indexNCosetActionFromFive {n : ℕ} (hn : 5 ≤ n)
    (H : Subgroup (Perm (Fin n))) (hindex : H.index = n) :
    Function.Bijective (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n) ⧸ H)) ∧
      Nonempty ((Perm (Fin n) ⧸ H) ≃ Fin n) ∧
      ∀ b : (Perm (Fin n) ⧸ H) ≃ Fin n,
        ∃ α : MulAut (Perm (Fin n)),
          α.toMonoidHom =
            b.permCongrHom.toMonoidHom.comp
              (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n) ⧸ H)) ∧
          H.map α.toMonoidHom =
            MulAction.stabilizer (Perm (Fin n)) (b ((1 : Perm (Fin n)) : _ ⧸ H)) := by
  apply numberedFaithfulCosetAction H hindex
  apply ((MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n) ⧸ H)).ker_eq_bot_iff).mp
  apply actionKernelEqBot hn _ H
  · exact H.normalCore_eq_ker ▸ H.normalCore_le
  · omega

/-- grp.permutations.transitive-s5-in-s6, the action of S₅ on six Sylow 5-subgroups.
The count uses the Sylow congruence and divisibility in place of enumerating
5-cycles. Faithfulness uses the index of the normalizer, as in the atom. -/
theorem transitiveS5InS6 :
    ∃ f : Perm (Fin 5) →* Perm (Fin 6), Function.Injective f ∧
      f.range.index = 6 ∧ MulAction.IsPretransitive f.range (Fin 6) := by
  classical
  let G := Perm (Fin 5)
  let Y := Sylow 5 G
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Y := Classical.choice Sylow.nonempty
  let : Finite Y := P.finite_of_finiteIndex
  have hG : Nat.card G = 120 := by
    dsimp [G]
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hP : Nat.card P = 5 := by
    have hp : Nat.Prime 5 := by decide
    have hpos := (hp.pow_dvd_iff_le_factorization (n := 120) (by decide)).mp
      (show 5 ^ 1 ∣ 120 by decide)
    have hlt : ¬ 2 ≤ Nat.factorization 120 5 := by
      intro h
      exact (show ¬ 5 ^ 2 ∣ 120 by decide)
        ((hp.pow_dvd_iff_le_factorization (n := 120) (by decide)).mpr h)
    rw [P.card_eq_multiplicity, hG, show Nat.factorization 120 5 = 1 by omega, pow_one]
  have hPi : P.toSubgroup.index = 24 := by
    have h := P.toSubgroup.index_mul_card
    change P.toSubgroup.index * Nat.card P = Nat.card G at h
    rw [hP, hG] at h
    omega
  have hdvd : Nat.card Y ∣ 24 := hPi ▸ P.card_dvd_index
  have hc : Nat.card Y % 5 = 1 := card_sylow_modEq_one 5 G
  have hcases (k : ℕ) (hk : k ∣ 24) (hm : k % 5 = 1) : k = 1 ∨ k = 6 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 24) hk
    interval_cases k <;> norm_num at *
  have hY : Nat.card Y = 6 := by
    rcases hcases _ hdvd hc with h | h
    · have : Subsingleton Y := (Nat.card_eq_one_iff_unique.mp h).1
      have : P.toSubgroup.Normal := Sylow.normal_of_subsingleton P
      have hne : P.toSubgroup ≠ ⊥ := by
        intro he
        change Nat.card P.toSubgroup = 5 at hP
        rw [he, Subgroup.card_bot] at hP
        omega
      have hle := Equiv.Perm.alternatingGroup_le_of_normal
        (N := P.toSubgroup) (by simp) (P.toSubgroup.nontrivial_iff_ne_bot.mpr hne)
      have hbad := Subgroup.index_dvd_of_le hle
      rw [hPi, alternatingGroup.index_eq_two] at hbad
      norm_num at hbad
    · exact h
  let b : Y ≃ Fin 6 := Fintype.equivFinOfCardEq (by simpa [Nat.card_eq_fintype_card] using hY)
  let action := MulAction.toPermHom G Y
  let f := b.permCongrHom.toMonoidHom.comp action
  have hstab : (MulAction.stabilizer G P).index = 6 := by
    rw [Sylow.stabilizer_eq_normalizer, ← P.card_eq_index_normalizer]
    exact hY
  have ha : Function.Injective action := by
    apply action.ker_eq_bot_iff.mp
    apply actionKernelEqBot (n := 5) (by decide) action (MulAction.stabilizer G P)
    · intro g hg
      exact DFunLike.congr_fun (action.mem_ker.mp hg) P
    · omega
  have hf : Function.Injective f := b.permCongrHom.injective.comp ha
  have hcard : Nat.card f.range = 120 := by
    exact (Nat.card_congr (MulEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).toEquiv).symm.trans hG
  refine ⟨f, hf, ?_, ⟨?_⟩⟩
  · have h := f.range.index_mul_card
    rw [hcard, Nat.card_perm, Nat.card_fin] at h
    norm_num [Nat.factorial] at h
    omega
  · intro x y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (b.symm x) (b.symm y)
    refine ⟨⟨f g, ⟨g, rfl⟩⟩, ?_⟩
    change b (g • b.symm x) = y
    rw [hg, b.apply_symm_apply]

open Equiv.Perm

local notation "S₆" => Perm (Fin 6)
/-- grp.permutations.outer-automorphism-of-s6, the subgroup of inner automorphisms. -/
private abbrev innerS6 : Subgroup (MulAut S₆) := MonoidHom.range MulAut.conj

/-- grp.permutations.transitive-s5-in-s6 and grp.permutations.index-n-subgroups:
a transitive subgroup in degree six cannot fix a point. -/
private theorem pretransitiveNotPointStabilizer (H : Subgroup S₆)
    (ht : MulAction.IsPretransitive H (Fin 6)) (i : Fin 6) :
    H ≠ MulAction.stabilizer S₆ i := by
  intro heq
  let : MulAction.IsPretransitive H (Fin 6) := ht
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H i (i + 1)
  have hm : (g : S₆) ∈ MulAction.stabilizer S₆ i :=
    heq ▸ (show (g : S₆) ∈ H from g.property)
  change (g : S₆) i = i at hm
  change (g : S₆) i = i + 1 at hg
  have hne : ∀ i : Fin 6, i ≠ i + 1 := by decide
  exact hne _ (hm.symm.trans hg)

/-- grp.permutations.outer-automorphism-of-s6, part 1. -/
theorem existsOuterAutomorphism : ∃ φ : MulAut S₆, φ ∉ innerS6 := by
  obtain ⟨f, _, hi, ht⟩ := transitiveS5InS6
  obtain ⟨_, ⟨b⟩, h⟩ := indexNCosetActionFromFive (by decide) f.range hi
  obtain ⟨φ, _, hp⟩ := h b
  refine ⟨φ, ?_⟩
  rintro ⟨σ, rfl⟩
  let j := b ((1 : S₆) : S₆ ⧸ f.range)
  let i := σ.symm j
  have heq : f.range = MulAction.stabilizer S₆ i := by
    apply Subgroup.map_injective (f := (MulAut.conj σ).toMonoidHom) (MulAut.conj σ).injective
    rw [conjugationMapsPointStabilizer, hp, σ.apply_symm_apply]
  exact pretransitiveNotPointStabilizer f.range ht i heq


/-- grp.permutations.outer-automorphism-of-s6, part 2.
Automorphisms preserve the size of the conjugacy class named by a cycle type. -/
private theorem cycleTypeClassCardMap (φ : MulAut S₆) (g : S₆) :
    (Finset.univ.filter fun x : S₆ => x.cycleType = g.cycleType).card =
      (Finset.univ.filter fun x : S₆ => x.cycleType = (φ g).cycleType).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr
  apply φ.toEquiv.subtypeEquiv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    ← isConj_iff_cycleType_eq, MulEquiv.toEquiv_eq_coe]
  intro x
  constructor
  · exact φ.toMonoidHom.map_isConj
  · intro h
    have hp := φ.symm.toMonoidHom.map_isConj h
    change IsConj (φ.symm (φ x)) (φ.symm (φ g)) at hp
    simpa only [MulEquiv.symm_apply_apply] using hp

/-- grp.permutations.outer-automorphism-of-s6, parts 2 and 3.
If an automorphism sends one swap to a swap, it is inner. -/
private theorem innerOfSwapImage (φ : MulAut S₆) (g : S₆) (hg : g.IsSwap)
    (hφg : (φ g).IsSwap) : φ ∈ innerS6 := by
  obtain ⟨σ, hσ⟩ := AutOfSn.preservingTranspositionsIsInner 6 φ (fun t ht => by
    have hc : IsConj g t := isConj_iff_cycleType_eq.mpr
      ((isSwap_iff_cycleType.mp hg).trans (isSwap_iff_cycleType.mp ht).symm)
    exact isSwap_iff_cycleType.mpr
      ((isConj_iff_cycleType_eq.mp (φ.toMonoidHom.map_isConj hc)).symm.trans
        (isSwap_iff_cycleType.mp hφg)))
  exact ⟨σ, MulEquiv.ext fun x => (hσ x).symm⟩

/-- grp.permutations.outer-automorphism-of-s6, part 2. -/
theorem outerMapsSwapToTriple (φ : MulAut S₆) (hφ : φ ∉ innerS6) (g : S₆)
    (hg : g.IsSwap) : (φ g).cycleType = Multiset.replicate 3 2 := by
  obtain ⟨k, hk, hfit, ht⟩ := (AutOfSn.primeOrderCycleType 6 2 (by decide) (φ g)).mp
    ((φ.orderOf_eq g).trans hg.orderOf)
  have hcard := cycleTypeClassCardMap φ g
  have hg' : g.cycleType = Multiset.replicate 1 2 := isSwap_iff_cycleType.mp hg
  rw [hg', ht, AutOfSn.repeatedCycleTypeCard 6 2 1
    (by decide) (by decide) (by decide),
    AutOfSn.repeatedCycleTypeCard 6 2 k (by decide) hk hfit] at hcard
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl
  · exact (hφ (innerOfSwapImage φ g hg (isSwap_iff_cycleType.mpr ht))).elim
  · norm_num [Nat.factorial] at hcard
  · exact ht

/-- grp.permutations.outer-automorphism-of-s6, part 2.
The class exchange is onto in each direction, by applying the same argument to the inverse. -/
theorem outerExchangesSwapsAndTriples (φ : MulAut S₆) (hφ : φ ∉ innerS6) :
    ∀ g : S₆, (g.IsSwap ↔ (φ g).cycleType = Multiset.replicate 3 2) ∧
      (g.cycleType = Multiset.replicate 3 2 ↔ (φ g).IsSwap) := by
  have hi : φ.symm ∉ innerS6 := fun h => hφ (by simpa using innerS6.inv_mem h)
  intro g
  have toSwap (ψ : MulAut S₆) (hψ : ψ ∉ innerS6) (x : S₆)
      (hx : x.cycleType = Multiset.replicate 3 2) : (ψ x).IsSwap := by
    obtain ⟨t, ht⟩ := (exists_with_cycleType_iff (Fin 6) (m := {2})).mpr
      ⟨by simp, by simp⟩
    have ht' : t.IsSwap := isSwap_iff_cycleType.mpr ht
    have hψi : ψ.symm ∉ innerS6 := fun h => hψ (by simpa using innerS6.inv_mem h)
    have hsrc := outerMapsSwapToTriple ψ.symm hψi t ht'
    have hc := ψ.toMonoidHom.map_isConj (isConj_iff_cycleType_eq.mpr (hx.trans hsrc.symm))
    have he := isConj_iff_cycleType_eq.mp hc
    change (ψ x).cycleType = (ψ (ψ.symm t)).cycleType at he
    rw [MulEquiv.apply_symm_apply] at he
    exact isSwap_iff_cycleType.mpr (he.trans ht)
  refine ⟨⟨outerMapsSwapToTriple φ hφ g, ?_⟩, ⟨toSwap φ hφ g, ?_⟩⟩
  · intro h
    simpa using toSwap φ.symm hi (φ g) h
  · intro h
    simpa using outerMapsSwapToTriple φ.symm hi (φ g) h

/-- grp.permutations.outer-automorphism-of-s6, part 3.
Two outer automorphisms compose to an inner automorphism. -/
theorem outerProductIsInner (φ ψ : MulAut S₆) (hφ : φ ∉ innerS6) (hψ : ψ ∉ innerS6) :
    φ * ψ ∈ innerS6 := by
  let t : S₆ := swap 0 1
  have ht : t.IsSwap := ⟨0, 1, by decide, rfl⟩
  exact innerOfSwapImage (φ * ψ) t ht
    ((outerExchangesSwapsAndTriples φ hφ (ψ t)).2.mp (outerMapsSwapToTriple ψ hψ t ht))

/-- grp.permutations.outer-automorphism-of-s6, part 3.
The inner subgroup has index two, conjugation identifies it with S₆, and the full
automorphism group has order 1440. -/
theorem innerIndexAndAutomorphismOrder :
    innerS6.index = 2 ∧ Nonempty (S₆ ≃* innerS6) ∧ Nat.card (MulAut S₆) = 1440 := by
  obtain ⟨φ, hφ⟩ := existsOuterAutomorphism
  have hi : innerS6.index = 2 := by
    refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨φ, hφ, fun ψ => ?_⟩
    by_cases hψ : ψ ∈ innerS6
    · exact Or.inr hψ
    · exact Or.inl (outerProductIsInner ψ φ hψ hφ)
  have hc : Function.Injective (MulAut.conj : S₆ →* MulAut S₆) := by
    intro σ τ h
    obtain ⟨ρ, _, hu⟩ := AutOfSn.preservingTranspositionsIsUniquelyInner 6 (by decide)
      (MulAut.conj σ) (fun g hg => isSwap_iff_cycleType.mpr (cycleType_conj.trans
        (isSwap_iff_cycleType.mp hg)))
    exact (hu σ (fun _ => rfl)).trans (hu τ (fun g => DFunLike.congr_fun h g)).symm
  let e := MulEquiv.ofBijective ((MulAut.conj : S₆ →* MulAut S₆).rangeRestrict)
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hc, MonoidHom.rangeRestrict_surjective _⟩
  have hcard : Nat.card innerS6 = 720 := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  have htotal := innerS6.index_mul_card
  rw [hi, hcard] at htotal
  exact ⟨hi, ⟨e⟩, htotal.symm⟩

/-- grp.permutations.outer-automorphism-of-s6, part 2.
Each entry records the source cycle type, its outer image and its class size.
Mathlib omits fixed points from the cycle type. -/
def outerCycleTable : List (Multiset ℕ × Multiset ℕ × ℕ) :=
  [(0, 0, 1), ({2}, {2, 2, 2}, 15), ({2, 2}, {2, 2}, 45), ({2, 2, 2}, {2}, 15),
   ({3}, {3, 3}, 40), ({3, 3}, {3}, 40), ({4}, {4}, 90), ({4, 2}, {4, 2}, 90),
   ({5}, {5}, 144), ({6}, {3, 2}, 120), ({3, 2}, {6}, 120)]

/-- grp.permutations.outer-automorphism-of-s6, part 2.
The eleven types exhaust the multisets of parts at least two of sum at most six. -/
private theorem cycleTypeS6Cases (g : S₆) :
    g.cycleType ∈ outerCycleTable.map Prod.fst := by
  have hsum : g.cycleType.sum ≤ 6 := by simpa using g.sum_cycleType_le
  have hmem : ∀ a ∈ g.cycleType, 2 ≤ a := fun _ => two_le_of_mem_cycleType
  obtain ⟨l, hl⟩ := Quotient.exists_rep g.cycleType
  change (l : Multiset ℕ) = g.cycleType at hl
  rw [← hl] at hsum hmem ⊢
  change l.sum ≤ 6 at hsum
  change ∀ a ∈ l, 2 ≤ a at hmem
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp [outerCycleTable]
  · have ha := hmem a (by simp)
    simp at hsum
    interval_cases a <;> decide
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    simp at hsum
    have ha' : a ≤ 4 := by omega
    have hb' : b ≤ 4 := by omega
    interval_cases a <;> interval_cases b <;> (first | omega | decide)
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    simp at hsum
    obtain (rfl : a = 2) := by omega
    obtain (rfl : b = 2) := by omega
    obtain (rfl : c = 2) := by omega
    decide
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hd := hmem d (by simp)
    simp at hsum
    omega

/-- grp.permutations.outer-automorphism-of-s6, part 2.
The cubes and squares of explicit representatives determine those of the full
classes of order six, since taking powers commutes with conjugation. -/
private theorem orderSixPowerTypes (g : S₆) :
    (g.cycleType = {6} → (g ^ 3).cycleType = {2, 2, 2} ∧ (g ^ 2).cycleType = {3, 3}) ∧
    (g.cycleType = {3, 2} → (g ^ 3).cycleType = {2} ∧ (g ^ 2).cycleType = {3}) := by
  let a : S₆ := List.formPerm [0, 1, 2, 3, 4, 5]
  let b : S₆ := List.formPerm [0, 1, 2] * swap 3 4
  have ha : a.cycleType = {6} := by decide
  have hb : b.cycleType = {3, 2} := by decide
  have hap : (a ^ 3).cycleType = {2, 2, 2} ∧ (a ^ 2).cycleType = {3, 3} := by decide
  have hbp : (b ^ 3).cycleType = {2} ∧ (b ^ 2).cycleType = {3} := by decide
  have hp (s : S₆) (h : g.cycleType = s.cycleType) (k : ℕ) :
      (g ^ k).cycleType = (s ^ k).cycleType :=
    isConj_iff_cycleType_eq.mp ((isConj_iff_cycleType_eq.mpr h).pow k)
  exact ⟨fun h => ⟨(hp a (h.trans ha.symm) 3).trans hap.1,
      (hp a (h.trans ha.symm) 2).trans hap.2⟩,
    fun h => ⟨(hp b (h.trans hb.symm) 3).trans hbp.1,
      (hp b (h.trans hb.symm) 2).trans hbp.2⟩⟩

/-- grp.permutations.outer-automorphism-of-s6, part 2, the order-six exchange. -/
private theorem outerOrderSixTypes (φ : MulAut S₆) (hφ : φ ∉ innerS6) (g : S₆) :
    (g.cycleType = {6} → (φ g).cycleType = {3, 2}) ∧
    (g.cycleType = {3, 2} → (φ g).cycleType = {6}) := by
  have hc : ∀ m ∈ outerCycleTable.map Prod.fst, m.lcm = 6 → m = {6} ∨ m = {3, 2} := by decide
  have he : (φ g).cycleType.lcm = g.cycleType.lcm := by
    simpa only [lcm_cycleType] using φ.orderOf_eq g
  constructor
  · intro h
    have hcube := (orderSixPowerTypes g).1 h |>.1
    have hswap := (outerExchangesSwapsAndTriples φ hφ (g ^ 3)).2.mp hcube
    rw [map_pow] at hswap
    have ht := hc _ (cycleTypeS6Cases (φ g)) (he.trans (h ▸ (by decide : ({6} : Multiset ℕ).lcm = 6)))
    rcases ht with ht | ht
    · have hbad := (orderSixPowerTypes (φ g)).1 ht |>.1
      rw [isSwap_iff_cycleType.mp hswap] at hbad
      exact ((by decide : ({2} : Multiset ℕ) ≠ {2, 2, 2}) hbad).elim
    · exact ht
  · intro h
    have hcube := (orderSixPowerTypes g).2 h |>.1
    have htriple := outerMapsSwapToTriple φ hφ (g ^ 3) (isSwap_iff_cycleType.mpr hcube)
    rw [map_pow] at htriple
    have ht := hc _ (cycleTypeS6Cases (φ g)) (he.trans (h ▸
      (by decide : ({3, 2} : Multiset ℕ).lcm = 6)))
    rcases ht with ht | ht
    · exact ht
    · have hbad := (orderSixPowerTypes (φ g)).2 ht |>.1
      rw [hbad] at htriple
      exact ((by decide : ({2} : Multiset ℕ) ≠ Multiset.replicate 3 2) htriple).elim

/-- grp.permutations.outer-automorphism-of-s6, part 2, the order-three exchange.
Transfer the square of an order-six representative to every conjugate. -/
private theorem outerOrderThreeTypes (φ : MulAut S₆) (hφ : φ ∉ innerS6) (g : S₆) :
    (g.cycleType = {3} → (φ g).cycleType = {3, 3}) ∧
    (g.cycleType = {3, 3} → (φ g).cycleType = {3}) := by
  let a : S₆ := List.formPerm [0, 1, 2, 3, 4, 5]
  let b : S₆ := List.formPerm [0, 1, 2] * swap 3 4
  have ha : a.cycleType = {6} := by decide
  have hb : b.cycleType = {3, 2} := by decide
  have transport (t : S₆) (ht : g.cycleType = (t ^ 2).cycleType) :
      (φ g).cycleType = ((φ t) ^ 2).cycleType := by
    have h := isConj_iff_cycleType_eq.mp (φ.toMonoidHom.map_isConj
      (isConj_iff_cycleType_eq.mpr ht))
    change (φ g).cycleType = (φ (t ^ 2)).cycleType at h
    simpa only [map_pow] using h
  constructor
  · intro h
    exact (transport b (h.trans ((orderSixPowerTypes b).2 hb).2.symm)).trans
      ((orderSixPowerTypes (φ b)).1 ((outerOrderSixTypes φ hφ b).2 hb)).2
  · intro h
    exact (transport a (h.trans ((orderSixPowerTypes a).1 ha).2.symm)).trans
      ((orderSixPowerTypes (φ a)).2 ((outerOrderSixTypes φ hφ a).1 ha)).2

/-- grp.permutations.outer-automorphism-of-s6, part 2, the five fixed classes.
For these types the order and parity uniquely determine the type. -/
private theorem outerFixedTypes (φ : MulAut S₆) (g : S₆)
    (hg : g.cycleType ∈ ([0, {2, 2}, {4}, {4, 2}, {5}] : List (Multiset ℕ))) :
    (φ g).cycleType = g.cycleType := by
  have unique : ∀ a ∈ ([0, {2, 2}, {4}, {4, 2}, {5}] : List (Multiset ℕ)),
      ∀ b ∈ outerCycleTable.map Prod.fst, a.lcm = b.lcm →
        (Even (a.sum + a.card) ↔ Even (b.sum + b.card)) → b = a := by decide
  have hmem : g ∈ alternatingGroup (Fin 6) ↔ φ g ∈ alternatingGroup (Fin 6) := by
    have h := Subgroup.characteristic_iff_comap_eq.mp
      (inferInstance : (alternatingGroup (Fin 6)).Characteristic) φ
    exact Iff.of_eq (congrArg (fun H : Subgroup S₆ => g ∈ H) h.symm)
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [mem_alternatingGroup, sign_of_cycleType, neg_one_pow_eq_one_iff_even hne] at hmem
  exact unique _ hg _ (cycleTypeS6Cases (φ g))
    (by simpa only [lcm_cycleType] using (φ.orderOf_eq g).symm) hmem

/-- grp.permutations.outer-automorphism-of-s6, part 2.
Every table row has the stated class size and describes a bijective class image. -/
theorem outerCycleClasses :
    (∀ g : S₆, g.cycleType ∈ outerCycleTable.map Prod.fst) ∧
    ∀ row ∈ outerCycleTable,
      (Finset.univ.filter fun g : S₆ => g.cycleType = row.1).card = row.2.2 ∧
      ∀ φ : MulAut S₆, φ ∉ innerS6 → ∀ g : S₆,
        (g.cycleType = row.1 ↔ (φ g).cycleType = row.2.1) := by
  have forward (φ : MulAut S₆) (hφ : φ ∉ innerS6) (g : S₆) (row)
      (hr : row ∈ outerCycleTable) (hg : g.cycleType = row.1) :
      (φ g).cycleType = row.2.1 := by
    simp only [outerCycleTable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (outerFixedTypes φ g (hg ▸ (by decide :
        (0 : Multiset ℕ) ∈ ([0, {2, 2}, {4}, {4, 2}, {5}] : List (Multiset ℕ))))).trans hg
    · exact outerMapsSwapToTriple φ hφ g (isSwap_iff_cycleType.mpr hg)
    · exact (outerFixedTypes φ g (hg ▸ (by decide :
        ({2, 2} : Multiset ℕ) ∈ ([0, {2, 2}, {4}, {4, 2}, {5}] : List (Multiset ℕ))))).trans hg
    · exact isSwap_iff_cycleType.mp ((outerExchangesSwapsAndTriples φ hφ g).2.mp hg)
    · exact (outerOrderThreeTypes φ hφ g).1 hg
    · exact (outerOrderThreeTypes φ hφ g).2 hg
    · exact (outerFixedTypes φ g (hg ▸ (by decide :
        ({4} : Multiset ℕ) ∈ ([0, {2, 2}, {4}, {4, 2}, {5}] : List (Multiset ℕ))))).trans hg
    · exact (outerFixedTypes φ g (hg ▸ (by decide :
        ({4, 2} : Multiset ℕ) ∈ ([0, {2, 2}, {4}, {4, 2}, {5}] : List (Multiset ℕ))))).trans hg
    · exact (outerFixedTypes φ g (hg ▸ (by decide :
        ({5} : Multiset ℕ) ∈ ([0, {2, 2}, {4}, {4, 2}, {5}] : List (Multiset ℕ))))).trans hg
    · exact (outerOrderSixTypes φ hφ g).1 hg
    · exact (outerOrderSixTypes φ hφ g).2 hg
  refine ⟨cycleTypeS6Cases, fun row hr => ⟨?_, ?_⟩⟩
  · rw [card_of_cycleType]
    simp only [outerCycleTable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro φ hφ g
    refine ⟨forward φ hφ g row hr, fun hg => ?_⟩
    have hrev : ∀ r ∈ outerCycleTable, (r.2.1, r.1, r.2.2) ∈ outerCycleTable := by decide
    have hi : φ.symm ∉ innerS6 := fun h => hφ (by simpa using innerS6.inv_mem h)
    simpa using forward φ.symm hi (φ g) _ (hrev row hr) hg

/-- grp.permutations.outer-automorphism-of-s6 and grp.permutations.aut-of-a6.
The subgroup of inner automorphisms is normal, since conjugating the
automorphism induced by g by φ gives the one induced by φ(g). -/
private theorem innerAutomorphismsNormal (G : Type*) [Group G] :
    (MulAut.conj : G →* MulAut G).range.Normal := by
  constructor
  rintro _ ⟨g, rfl⟩ φ
  refine ⟨φ g, MulEquiv.ext fun x => ?_⟩
  change φ g * x * (φ g)⁻¹ = φ (g * φ.symm x * g⁻¹)
  rw [map_mul, map_mul, φ.apply_symm_apply, map_inv]

/-- grp.permutations.outer-automorphism-of-s6, parts 1–3. -/
theorem outerAutomorphismOfS6 :
    (∃ φ : MulAut S₆, φ ∉ innerS6) ∧
    ((∀ g : S₆, g.cycleType ∈ outerCycleTable.map Prod.fst) ∧
      ∀ row ∈ outerCycleTable,
        (Finset.univ.filter fun g : S₆ => g.cycleType = row.1).card = row.2.2 ∧
        ∀ φ : MulAut S₆, φ ∉ innerS6 → ∀ g : S₆,
          (g.cycleType = row.1 ↔ (φ g).cycleType = row.2.1)) ∧
    (∀ φ ψ : MulAut S₆, φ ∉ innerS6 → ψ ∉ innerS6 → φ * ψ ∈ innerS6) ∧
    (innerS6.index = 2 ∧ Nonempty (S₆ ≃* innerS6) ∧ Nat.card (MulAut S₆) = 1440) ∧
    innerS6.Normal ∧ Nat.card (MulAut S₆ ⧸ innerS6) = 2 :=
  ⟨existsOuterAutomorphism, outerCycleClasses, outerProductIsInner, innerIndexAndAutomorphismOrder,
    innerAutomorphismsNormal S₆, innerIndexAndAutomorphismOrder.1⟩

/-- grp.permutations.index-n-subgroups, every point stabilizer has index n. -/
theorem pointStabilizerIndex {n : ℕ} (i : Fin n) :
    (MulAction.stabilizer (Perm (Fin n)) i).index = n := by
  have : MulAction.IsPretransitive (Perm (Fin n)) (Fin n) :=
    ⟨fun a b => ⟨swap a b, swap_apply_left a b⟩⟩
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]

/-- grp.permutations.index-n-subgroups, part 1, for an automorphism carrying
a given subgroup onto a point stabilizer. -/
theorem pointStabilizerIffInner {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (α : MulAut (Perm (Fin n))) (j : Fin n)
    (hα : H.map α.toMonoidHom = MulAction.stabilizer (Perm (Fin n)) j) :
    (∃ i : Fin n, H = MulAction.stabilizer (Perm (Fin n)) i) ↔
      α ∈ (MulAut.conj : Perm (Fin n) →* MulAut (Perm (Fin n))).range := by
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨σ, hσ⟩ := preservingPointStabilizerIsInner α i j hα
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ.symm j, ?_⟩
    apply Subgroup.map_injective (f := (MulAut.conj σ).toMonoidHom) (MulAut.conj σ).injective
    rw [hα, conjugationMapsPointStabilizer, σ.apply_symm_apply]

/-- grp.permutations.index-n-subgroups, the class of a small-degree permutation
together with the identity, used to test possible normal kernels. -/
private def classWithIdentity {n : ℕ} (g : Perm (Fin n)) : Finset (Perm (Fin n)) :=
  insert 1 (Finset.univ.image fun s : Perm (Fin n) => s * g * s⁻¹)

/-- grp.permutations.index-n-subgroups, a normal subgroup contains every
conjugate of each of its elements as well as the identity. -/
private theorem classWithIdentityCardLe {n : ℕ} (K : Subgroup (Perm (Fin n))) [K.Normal]
    (g : Perm (Fin n)) (hg : g ∈ K) : (classWithIdentity g).card ≤ Nat.card K := by
  have hm (x : classWithIdentity g) : (x : Perm (Fin n)) ∈ K := by
    have hx := x.property
    simp only [classWithIdentity, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with h | ⟨s, h⟩
    · exact h.symm ▸ K.one_mem
    · exact h ▸ (inferInstance : K.Normal).conj_mem g hg s
  rw [← Fintype.card_coe (classWithIdentity g), ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun x => (⟨x, hm x⟩ : K))
    (fun _ _ h => Subtype.ext (congrArg (fun z : K => (z : Perm (Fin n))) h))

/-- grp.permutations.index-n-subgroups, the index-three coset action is faithful. -/
private theorem indexThreeCosetFaithful (H : Subgroup (Perm (Fin 3))) (hH : H.index = 3) :
    Function.Injective (MulAction.toPermHom (Perm (Fin 3)) (Perm (Fin 3) ⧸ H)) := by
  rw [← MonoidHom.ker_eq_bot_iff, ← H.normalCore_eq_ker]
  by_contra hb
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
  have htest : ∀ g : Perm (Fin 3), g ≠ 1 → 3 ≤ (classWithIdentity g).card := by decide
  have hc := (htest g (fun h => hg (Subtype.ext h))).trans
    (classWithIdentityCardLe H.normalCore g g.property)
  have hh : Nat.card ↥H.normalCore ≤ Nat.card ↥H :=
    Nat.card_le_card_of_injective (Subgroup.inclusion H.normalCore_le)
      (Subgroup.inclusion_injective _)
  have hG : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hi := H.index_mul_card
  rw [hH, hG] at hi
  omega


/-- grp.permutations.index-n-subgroups, the index-four coset action is faithful.
The three double transpositions and the identity could form a normal kernel
of order four, but four does not divide the subgroup order six. -/
private theorem indexFourCosetFaithful (H : Subgroup (Perm (Fin 4))) (hH : H.index = 4) :
    Function.Injective (MulAction.toPermHom (Perm (Fin 4)) (Perm (Fin 4) ⧸ H)) := by
  rw [← MonoidHom.ker_eq_bot_iff, ← H.normalCore_eq_ker]
  by_contra hb
  let K := H.normalCore
  have hi := H.index_mul_card
  rw [hH, Nat.card_perm, Nat.card_fin] at hi
  norm_num [Nat.factorial] at hi
  have hcH : Nat.card H = 6 := by omega
  have hdvd : Nat.card K ∣ 6 := hcH ▸ Subgroup.card_dvd_of_le H.normalCore_le
  have hle : Nat.card K ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  have hlower : ∀ g : Perm (Fin 4), g ≠ 1 → 4 ≤ (classWithIdentity g).card := by decide
  have hlarge : ∀ g : Perm (Fin 4), g ≠ 1 → g.cycleType ≠ {2, 2} →
      7 ≤ (classWithIdentity g).card := by decide
  let allowed : Finset (Perm (Fin 4)) := Finset.univ.filter fun g => g = 1 ∨ g.cycleType = {2, 2}
  have hallowed : allowed.card = 4 := by decide
  have hm (g : K) : (g : Perm (Fin 4)) ∈ allowed := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h : (g : Perm (Fin 4)) = 1
    · exact Or.inl h
    · refine Or.inr ?_
      by_contra ht
      have hh := (hlarge g h ht).trans (classWithIdentityCardLe K g g.property)
      omega
  have hupper := Nat.card_le_card_of_injective (fun g : K => (⟨g, hm g⟩ : allowed))
    (fun _ _ h => Subtype.ext (congrArg (fun z : allowed => (z : Perm (Fin 4))) h))
  rw [Nat.card_eq_fintype_card (α := ↥allowed), Fintype.card_coe, hallowed] at hupper
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
  have hmin := (hlower g (fun h => hg (Subtype.ext h))).trans
    (classWithIdentityCardLe K g g.property)
  have hEq : Nat.card K = 4 := by omega
  rw [hEq] at hdvd
  exact (by decide : ¬ 4 ∣ 6) hdvd

/-- grp.permutations.index-n-subgroups and grp.permutations.index-n-subgroup-is-s-n-minus-1.
The index-n coset action is faithful in all positive degrees. -/
theorem indexNCosetFaithful {n : ℕ} (hn : 1 ≤ n) (H : Subgroup (Perm (Fin n))) (hH : H.index = n) :
    Function.Injective (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n) ⧸ H)) := by
  by_cases hbig : 5 ≤ n
  · exact (indexNCosetActionFromFive hbig H hH).1.injective
  · interval_cases n
    · have : Subsingleton (Perm (Fin 1)) := inferInstance
      exact fun _ _ _ => Subsingleton.elim _ _
    · have hG : Nat.card (Perm (Fin 2)) = 2 := by rw [Nat.card_perm, Nat.card_fin]; decide
      have hi := H.index_mul_card
      rw [hH, hG] at hi
      have hc : Nat.card ↥H = 1 := by omega
      have hbot : H = ⊥ := Subgroup.card_eq_one.mp hc
      rw [← MonoidHom.ker_eq_bot_iff, ← H.normalCore_eq_ker]
      exact le_antisymm (hbot ▸ H.normalCore_le) bot_le
    · exact indexThreeCosetFaithful H hH
    · exact indexFourCosetFaithful H hH

/-- grp.permutations.index-n-subgroups, part 2 including degrees 1 through 4. -/
theorem indexNSubgroupsNonSix {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 6)
    (H : Subgroup (Perm (Fin n))) (hH : H.index = n) :
    ∃ i : Fin n, H = MulAction.stabilizer (Perm (Fin n)) i := by
  obtain ⟨_, ⟨b⟩, h⟩ := numberedFaithfulCosetAction H hH (indexNCosetFaithful hn H hH)
  obtain ⟨α, _, hα⟩ := h b
  obtain ⟨σ, hσ⟩ := AutOfSn.symmetricAutomorphismsInner n hne α
  exact (pointStabilizerIffInner H α _ hα).mpr ⟨σ, MulEquiv.ext fun g => (hσ g).symm⟩

/-- grp.permutations.index-n-subgroups, part 1 in every positive degree. -/
theorem nonPointStabilizerIffOuter {n : ℕ} (hn : 1 ≤ n) :
    (∃ H : Subgroup (Perm (Fin n)), H.index = n ∧
      ∀ i : Fin n, H ≠ MulAction.stabilizer (Perm (Fin n)) i) ↔
    (∃ φ : MulAut (Perm (Fin n)),
      φ ∉ (MulAut.conj : Perm (Fin n) →* MulAut (Perm (Fin n))).range) := by
  constructor
  · rintro ⟨H, hH, hnP⟩
    obtain ⟨_, ⟨b⟩, h⟩ := numberedFaithfulCosetAction H hH (indexNCosetFaithful hn H hH)
    obtain ⟨α, _, hα⟩ := h b
    refine ⟨α, fun he => ?_⟩
    obtain ⟨i, hi⟩ := (pointStabilizerIffInner H α _ hα).mpr he
    exact hnP i hi
  · rintro ⟨φ, hφ⟩
    let i : Fin n := ⟨0, by omega⟩
    let H := MulAction.stabilizer (Perm (Fin n)) i
    refine ⟨H.map φ.toMonoidHom, ?_, fun j h => ?_⟩
    · exact (H.index_map_equiv φ).trans (pointStabilizerIndex i)
    · exact hφ ((pointStabilizerIffInner H φ j h).mp ⟨i, rfl⟩)

/-- grp.permutations.index-n-subgroups, part 3, existence of a non-point subgroup. -/
theorem existsNonPointIndexSixSubgroup :
    ∃ H : Subgroup S₆, H.index = 6 ∧ ∀ i : Fin 6, H ≠ MulAction.stabilizer S₆ i :=
  (nonPointStabilizerIffOuter (by decide : 1 ≤ 6)).mpr existsOuterAutomorphism

/-- grp.permutations.index-n-subgroups, part 3.
An outer automorphism maps a subgroup of index six to a point stabilizer
exactly when the original subgroup is not a point stabilizer. -/
theorem outerExchangesIndexSixSubgroups (φ : MulAut S₆) (hφ : φ ∉ innerS6)
    (H : Subgroup S₆) (hH : H.index = 6) :
    (∃ i : Fin 6, H.map φ.toMonoidHom = MulAction.stabilizer S₆ i) ↔
      ∀ i : Fin 6, H ≠ MulAction.stabilizer S₆ i := by
  constructor
  · rintro ⟨j, hj⟩ i hi
    exact hφ ((pointStabilizerIffInner H φ j hj).mp ⟨i, hi⟩)
  · intro hnP
    obtain ⟨_, ⟨b⟩, h⟩ := indexNCosetActionFromFive (by decide) H hH
    obtain ⟨α, _, hα⟩ := h b
    let j := b ((1 : S₆) : S₆ ⧸ H)
    have hαi : α ∉ innerS6 := fun hi => by
      obtain ⟨i, hi⟩ := (pointStabilizerIffInner H α j hα).mpr hi
      exact hnP i hi
    have hαinv : α⁻¹ ∉ innerS6 := fun hi => hαi (innerS6.inv_mem_iff.mp hi)
    obtain ⟨σ, hσ⟩ := outerProductIsInner φ α⁻¹ hφ hαinv
    have he : φ = MulAut.conj σ * α := by rw [hσ]; group
    refine ⟨σ j, ?_⟩
    rw [he]
    change H.map ((MulAut.conj σ).toMonoidHom.comp α.toMonoidHom) = _
    rw [← Subgroup.map_map, hα, conjugationMapsPointStabilizer]

/-- grp.permutations.index-n-subgroups, part 3.
The two disjoint families of six, one of point stabilizers and one of their
images by a fixed outer automorphism, account for every subgroup of index six. -/
theorem indexSixSubgroupCounts :
    Nat.card {H : Subgroup S₆ // H.index = 6} = 12 ∧
    Nat.card {H : Subgroup S₆ // H.index = 6 ∧ ∃ i : Fin 6, H = MulAction.stabilizer S₆ i} = 6 ∧
    Nat.card {H : Subgroup S₆ // H.index = 6 ∧ ∀ i : Fin 6, H ≠ MulAction.stabilizer S₆ i} = 6 := by
  classical
  obtain ⟨φ, hφ⟩ := existsOuterAutomorphism
  let P (i : Fin 6) := MulAction.stabilizer S₆ i
  let left (i : Fin 6) : {H : Subgroup S₆ // H.index = 6} := ⟨P i, pointStabilizerIndex i⟩
  let right (i : Fin 6) : {H : Subgroup S₆ // H.index = 6} :=
    ⟨(P i).map φ.toMonoidHom, ((P i).index_map_equiv φ).trans (pointStabilizerIndex i)⟩
  have hleft : Function.Injective left :=
    fun _ _ h => pointStabilizerInjective (by decide) (congrArg Subtype.val h)
  have hright : Function.Injective right := fun _ _ h =>
    pointStabilizerInjective (by decide)
      (Subgroup.map_injective (f := φ.toMonoidHom) φ.injective (congrArg Subtype.val h))
  have hdisjoint (i j : Fin 6) : left i ≠ right j :=
    fun h => hφ ((pointStabilizerIffInner (P j) φ i (congrArg Subtype.val h).symm).mp ⟨j, rfl⟩)
  have rightExhaustive (H : Subgroup S₆) (hi : H.index = 6) (hp : ∀ i : Fin 6, H ≠ P i) :
      ∃ i : Fin 6, right i = ⟨H, hi⟩ := by
    have hφinv : φ.symm ∉ innerS6 := fun h => hφ (by simpa using innerS6.inv_mem h)
    obtain ⟨i, hi⟩ := (outerExchangesIndexSixSubgroups φ.symm hφinv H hi).mpr hp
    exact ⟨i, Subtype.ext ((Subgroup.map_symm_eq_iff_map_eq (P i)).mp hi)⟩
  have hbij : Function.Bijective (Sum.elim left right) := by
    constructor
    · intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl (hleft h)
        | inr j => exact (hdisjoint i j h).elim
      | inr i =>
        cases b with
        | inl j => exact (hdisjoint j i h.symm).elim
        | inr j => exact congrArg Sum.inr (hright h)
    · rintro ⟨H, hi⟩
      by_cases hp : ∃ i : Fin 6, H = P i
      · obtain ⟨i, rfl⟩ := hp
        exact ⟨Sum.inl i, rfl⟩
      · obtain ⟨i, hi⟩ := rightExhaustive H hi (fun i h => hp ⟨i, h⟩)
        exact ⟨Sum.inr i, hi⟩
  let leftFamily (i : Fin 6) : {H : Subgroup S₆ // H.index = 6 ∧
      ∃ j : Fin 6, H = P j} := ⟨left i, (left i).property, i, rfl⟩
  let rightFamily (i : Fin 6) : {H : Subgroup S₆ // H.index = 6 ∧
      ∀ j : Fin 6, H ≠ P j} :=
    ⟨right i, (right i).property, fun j h => hdisjoint j i (Subtype.ext h.symm)⟩
  have hbL : Function.Bijective leftFamily := by
    constructor
    · intro i j h
      have he := congrArg Subtype.val h
      exact hleft (Subtype.ext he)
    · rintro ⟨H, _, i, rfl⟩
      exact ⟨i, rfl⟩
  have hbR : Function.Bijective rightFamily := by
    constructor
    · intro i j h
      have he := congrArg Subtype.val h
      exact hright (Subtype.ext he)
    · rintro ⟨H, hi, h⟩
      obtain ⟨i, hi⟩ := rightExhaustive H hi h
      have he := congrArg Subtype.val hi
      exact ⟨i, Subtype.ext he⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sum, Nat.card_fin]
  · rw [← Nat.card_congr (Equiv.ofBijective _ hbL), Nat.card_fin]
  · rw [← Nat.card_congr (Equiv.ofBijective _ hbR), Nat.card_fin]

/-- grp.permutations.index-n-subgroups, part 3.
All images of point stabilizers under the same automorphism are conjugate. -/
private theorem conjugateImagesOfPointStabilizers (φ : MulAut S₆) (i j : Fin 6) :
    ∃ σ : S₆, ((MulAction.stabilizer S₆ i).map φ.toMonoidHom).map
      (MulAut.conj σ).toMonoidHom = (MulAction.stabilizer S₆ j).map φ.toMonoidHom := by
  let s : S₆ := swap i j
  have hp := conjugationMapsPointStabilizer s i
  rw [show s i = j from swap_apply_left i j] at hp
  have hcomp : (MulAut.conj (φ s)).toMonoidHom.comp φ.toMonoidHom =
      φ.toMonoidHom.comp (MulAut.conj s).toMonoidHom := by
    ext x
    simp [MulAut.conj_apply]
  refine ⟨φ s, ?_⟩
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hp]

/-- grp.permutations.index-n-subgroups, part 3.
The point-stabilizer and non-point-stabilizer families are the two
conjugacy classes of subgroups of index six. -/
theorem indexSixSubgroupConjugacy (H K : Subgroup S₆) (hH : H.index = 6) (hK : K.index = 6) :
    (∃ σ : S₆, H.map (MulAut.conj σ).toMonoidHom = K) ↔
      ((∃ i : Fin 6, H = MulAction.stabilizer S₆ i) ↔
        (∃ i : Fin 6, K = MulAction.stabilizer S₆ i)) := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, hσ.symm.trans (conjugationMapsPointStabilizer σ i)⟩
    · rintro ⟨j, rfl⟩
      exact (pointStabilizerIffInner H (MulAut.conj σ) j hσ).mpr ⟨σ, rfl⟩
  · intro h
    by_cases hpoint : ∃ i : Fin 6, H = MulAction.stabilizer S₆ i
    · obtain ⟨j, rfl⟩ := h.mp hpoint
      obtain ⟨i, rfl⟩ := hpoint
      exact ⟨swap i j, by simpa using conjugationMapsPointStabilizer (swap i j) i⟩
    · obtain ⟨φ, hφ⟩ := existsOuterAutomorphism
      have hφinv : φ.symm ∉ innerS6 := fun hi => hφ (by simpa using innerS6.inv_mem hi)
      obtain ⟨i, hi⟩ := (outerExchangesIndexSixSubgroups φ.symm hφinv H hH).mpr
        (fun i hi => hpoint ⟨i, hi⟩)
      obtain ⟨j, hj⟩ := (outerExchangesIndexSixSubgroups φ.symm hφinv K hK).mpr
        (fun j hj => hpoint (h.mpr ⟨j, hj⟩))
      rw [← (Subgroup.map_symm_eq_iff_map_eq (MulAction.stabilizer S₆ i)).mp hi,
        ← (Subgroup.map_symm_eq_iff_map_eq (MulAction.stabilizer S₆ j)).mp hj]
      exact conjugateImagesOfPointStabilizers φ i j

/-- grp.permutations.index-n-subgroups, part 3.
Every non-point-stabilizer subgroup of index six is transitive, by conjugacy
with the image of the Sylow action. -/
theorem indexSixSubgroupTransitivity (H : Subgroup S₆) (hH : H.index = 6) :
    MulAction.IsPretransitive H (Fin 6) ↔
      ∀ i : Fin 6, H ≠ MulAction.stabilizer S₆ i := by
  constructor
  · exact pretransitiveNotPointStabilizer H
  · intro h
    obtain ⟨f, _, hf, ht⟩ := transitiveS5InS6
    have htypes : (∃ i : Fin 6, f.range = MulAction.stabilizer S₆ i) ↔
        (∃ i : Fin 6, H = MulAction.stabilizer S₆ i) :=
      ⟨fun ⟨i, hi⟩ => (pretransitiveNotPointStabilizer f.range ht i hi).elim,
        fun ⟨i, hi⟩ => (h i hi).elim⟩
    obtain ⟨σ, hσ⟩ := (indexSixSubgroupConjugacy f.range H hf hH).mpr htypes
    let : MulAction.IsPretransitive f.range (Fin 6) := ht
    refine ⟨fun i j => ?_⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq f.range (σ.symm i) (σ.symm j)
    have hmem : (MulAut.conj σ) g ∈ H := hσ ▸ (Subgroup.mem_map_of_mem (MulAut.conj σ).toMonoidHom g.property)
    refine ⟨⟨(MulAut.conj σ) g, hmem⟩, ?_⟩
    change (g : S₆) (σ.symm i) = σ.symm j at hg
    change σ ((g : S₆) (σ.symm i)) = j
    rw [hg, σ.apply_symm_apply]

/-- grp.permutations.index-n-subgroups, part 3, the isomorphism type
of the point stabilizer and hence of any subgroup of index six. -/
theorem indexSixSubgroupIsoS5 (H : Subgroup S₆) (hH : H.index = 6) :
    Nonempty (Perm (Fin 5) ≃* H) := by
  obtain ⟨_, ⟨b⟩, h⟩ := indexNCosetActionFromFive (by decide) H hH
  obtain ⟨φ, _, hp⟩ := h b
  let i := b ((1 : S₆) : S₆ ⧸ H)
  let f : Perm {a : Fin 6 // a ≠ i} →* S₆ := ofSubtype
  have he : f.range = MulAction.stabilizer S₆ i := by
    ext g
    constructor
    · rintro ⟨g, rfl⟩
      exact ofSubtype_apply_of_not_mem g (not_not_intro rfl)
    · intro hg
      change g i = i at hg
      have hpres (x : Fin 6) : g x ≠ i ↔ x ≠ i :=
        not_congr ⟨fun h => g.injective (h.trans hg.symm), fun h => h ▸ hg⟩
      refine ⟨g.subtypePerm hpres, ofSubtype_subtypePerm hpres (fun x hx he => ?_)⟩
      exact hx (he.symm ▸ hg)
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr ofSubtype_injective,
      MonoidHom.rangeRestrict_surjective _⟩
  exact ⟨(finSuccAboveEquiv i).permCongrHom.trans
    (e.trans ((MulEquiv.subgroupCongr (he.trans hp.symm)).trans
      (H.equivMapOfInjective φ.toMonoidHom φ.injective).symm))⟩

/-- grp.permutations.index-n-subgroups, part 2 and its small-degree remark. -/
theorem indexNSubgroupCountNonSix {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 6) :
    Nat.card {H : Subgroup (Perm (Fin n)) // H.index = n} = if n ≤ 2 then 1 else n := by
  let f (i : Fin n) : {H : Subgroup (Perm (Fin n)) // H.index = n} :=
    ⟨MulAction.stabilizer (Perm (Fin n)) i, pointStabilizerIndex i⟩
  have hs : Function.Surjective f := by
    intro H
    obtain ⟨i, hi⟩ := indexNSubgroupsNonSix hn hne H.val H.property
    exact ⟨i, Subtype.ext hi.symm⟩
  split_ifs with h
  · have hb (H : {H : Subgroup (Perm (Fin n)) // H.index = n}) : H.val = ⊥ := by
      have hG : Nat.card (Perm (Fin n)) = n := by
        rw [Nat.card_perm, Nat.card_fin]
        interval_cases n <;> decide
      have hc := H.val.index_mul_card
      rw [H.property, hG] at hc
      exact Subgroup.card_eq_one.mp (Nat.mul_left_cancel (by omega : 0 < n) (hc.trans (mul_one n).symm))
    exact Nat.card_eq_one_iff_exists.mpr ⟨f ⟨0, by omega⟩, fun H =>
      Subtype.ext ((hb H).trans (hb _).symm)⟩
  · have hf : Function.Injective f := fun _ _ he =>
      pointStabilizerInjective (by omega) (congrArg Subtype.val he)
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩), Nat.card_fin]

/-- grp.permutations.index-n-subgroups, parts 1–3.
Point stabilizers have the stated index and are conjugate, and the two
families in degree six are distinguished by whether they are transitive. -/
theorem indexNSubgroups :
    (∀ (n : ℕ) (i j : Fin n),
      (MulAction.stabilizer (Perm (Fin n)) i).index = n ∧
        ∃ σ : Perm (Fin n), (MulAction.stabilizer (Perm (Fin n)) i).map
          (MulAut.conj σ).toMonoidHom = MulAction.stabilizer (Perm (Fin n)) j) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((∃ H : Subgroup (Perm (Fin n)), H.index = n ∧
        ∀ i : Fin n, H ≠ MulAction.stabilizer (Perm (Fin n)) i) ↔
      (∃ φ : MulAut (Perm (Fin n)),
        φ ∉ (MulAut.conj : Perm (Fin n) →* MulAut (Perm (Fin n))).range))) ∧
    (∀ (n : ℕ) (H : Subgroup (Perm (Fin n))) (α : MulAut (Perm (Fin n))) (j : Fin n),
      H.map α.toMonoidHom = MulAction.stabilizer (Perm (Fin n)) j →
        ((∃ i : Fin n, H = MulAction.stabilizer (Perm (Fin n)) i) ↔
          α ∈ (MulAut.conj : Perm (Fin n) →* MulAut (Perm (Fin n))).range)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≠ 6 →
      (∀ H : Subgroup (Perm (Fin n)), H.index = n →
        ∃ i : Fin n, H = MulAction.stabilizer (Perm (Fin n)) i) ∧
      Nat.card {H : Subgroup (Perm (Fin n)) // H.index = n} = if n ≤ 2 then 1 else n) ∧
    (∃ H : Subgroup S₆, H.index = 6 ∧ ∀ i : Fin 6, H ≠ MulAction.stabilizer S₆ i) ∧
    (Nat.card {H : Subgroup S₆ // H.index = 6} = 12 ∧
      Nat.card {H : Subgroup S₆ // H.index = 6 ∧ ∃ i : Fin 6, H = MulAction.stabilizer S₆ i} = 6 ∧
      Nat.card {H : Subgroup S₆ // H.index = 6 ∧ ∀ i : Fin 6, H ≠ MulAction.stabilizer S₆ i} = 6) ∧
    (∀ H K : Subgroup S₆, H.index = 6 → K.index = 6 →
      ((∃ σ : S₆, H.map (MulAut.conj σ).toMonoidHom = K) ↔
        ((∃ i : Fin 6, H = MulAction.stabilizer S₆ i) ↔
          (∃ i : Fin 6, K = MulAction.stabilizer S₆ i)))) ∧
    (∀ H : Subgroup S₆, H.index = 6 →
      Nonempty (Perm (Fin 5) ≃* H) ∧
        (MulAction.IsPretransitive H (Fin 6) ↔ ∀ i : Fin 6, H ≠ MulAction.stabilizer S₆ i)) ∧
    (∀ φ : MulAut S₆, φ ∉ innerS6 → ∀ H : Subgroup S₆, H.index = 6 →
      ((∃ i : Fin 6, H.map φ.toMonoidHom = MulAction.stabilizer S₆ i) ↔
        ∀ i : Fin 6, H ≠ MulAction.stabilizer S₆ i)) := by
  refine ⟨?_, fun _ => nonPointStabilizerIffOuter, fun _ => pointStabilizerIffInner,
    fun _ hn hne => ⟨indexNSubgroupsNonSix hn hne, indexNSubgroupCountNonSix hn hne⟩,
    existsNonPointIndexSixSubgroup, indexSixSubgroupCounts, indexSixSubgroupConjugacy, ?_,
    outerExchangesIndexSixSubgroups⟩
  · intro n i j
    exact ⟨pointStabilizerIndex i, swap i j, by
      simpa using (conjugationMapsPointStabilizer (swap i j) i)⟩
  · intro H hH
    exact ⟨indexSixSubgroupIsoS5 H hH, indexSixSubgroupTransitivity H hH⟩

/-- grp.permutations.aut-of-a6, restriction to the characteristic subgroup A₆. -/
def restrictToA6 : MulAut S₆ →* MulAut (alternatingGroup (Fin 6)) :=
  MulAut.characteristic (alternatingGroup (Fin 6))

/-- grp.permutations.aut-of-a6, part 1, injectivity of restriction.
An element in the kernel differs pointwise from the identity by an element
of the centralizer of A₆, which is trivial. -/
theorem restrictToA6Injective : Function.Injective restrictToA6 := by
  apply restrictToA6.ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro φ hφ
  have hφ' : restrictToA6 φ = 1 := restrictToA6.mem_ker.mp hφ
  apply Subgroup.mem_bot.mpr
  apply MulEquiv.ext
  intro g
  let A := alternatingGroup (Fin 6)
  have fixed (a : S₆) (ha : a ∈ A) : φ a = a := by
    exact congrArg Subtype.val (DFunLike.congr_fun hφ' ⟨a, ha⟩)
  have hc : g⁻¹ * φ g ∈ Subgroup.centralizer (A : Set S₆) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    have h := fixed (g * a * g⁻¹) ((inferInstance : A.Normal).conj_mem a ha g)
    rw [map_mul, map_mul, fixed a ha, map_inv] at h
    calc
      a * (g⁻¹ * φ g) = g⁻¹ * (g * a * g⁻¹) * φ g := by group
      _ = g⁻¹ * (φ g * a * (φ g)⁻¹) * φ g := by rw [h]
      _ = (g⁻¹ * φ g) * a := by group
  have hbot : Subgroup.centralizer (A : Set S₆) = ⊥ :=
    (AutOfSn.alternatingCentralizer (Fin 6) (by decide)).2.1
  rw [hbot, Subgroup.mem_bot] at hc
  change φ g = g
  exact (inv_mul_eq_one.mp hc).symm

local notation "A₆" => alternatingGroup (Fin 6)

/-- grp.permutations.aut-of-a6, a five-cycle used in the upper bound for
the automorphism group. -/
private def a6FiveCycle : A₆ :=
  ⟨List.formPerm [0, 1, 2, 3, 4], by rw [mem_alternatingGroup]; decide⟩

/-- grp.permutations.aut-of-a6, a second generator, whose product with
the five-cycle has order four. -/
private def a6Involution : A₆ :=
  ⟨swap 0 2 * swap 3 5, by rw [mem_alternatingGroup]; decide⟩

set_option maxRecDepth 4096 in
/-- grp.permutations.aut-of-a6.
The two displayed elements generate A₆. Four words give the three-cycles
(0 1 i) for i = 2, 3, 4, 5, from which all three-cycles are obtained. -/
private theorem a6Generators : Subgroup.closure {a6FiveCycle, a6Involution} = ⊤ := by
  let a := (a6FiveCycle : S₆)
  let b := (a6Involution : S₆)
  let H := Subgroup.closure ({a, b} : Set S₆)
  have ha : a ∈ H := Subgroup.subset_closure (by simp)
  have hb : b ∈ H := Subgroup.subset_closure (by simp)
  have hw (l : List S₆) (h : ∀ g ∈ l, g = a ∨ g = a⁻¹ ∨ g = b) : l.prod ∈ H :=
    H.list_prod_mem fun g hg => by
      rcases h g hg with rfl | rfl | rfl
      · exact ha
      · exact H.inv_mem ha
      · exact hb
  have hstar (i : Fin 6) (hi : i ≠ 0) : swap 0 i * swap 0 1 ∈ H := by
    fin_cases i
    · exact (hi rfl).elim
    · simp
    · have h := hw [a⁻¹, a⁻¹, b, a⁻¹, b, a, b] (by simp)
      exact (show ([a⁻¹, a⁻¹, b, a⁻¹, b, a, b] : List S₆).prod =
        swap 0 2 * swap 0 1 by decide) ▸ h
    · have h := hw [b, a, a, b, a⁻¹, a⁻¹, b, a] (by simp)
      exact (show ([b, a, a, b, a⁻¹, a⁻¹, b, a] : List S₆).prod =
        swap 0 3 * swap 0 1 by decide) ▸ h
    · have h := hw [a, a, b, a⁻¹, a⁻¹, b, a⁻¹, b] (by simp)
      exact (show ([a, a, b, a⁻¹, a⁻¹, b, a⁻¹, b] : List S₆).prod =
        swap 0 4 * swap 0 1 by decide) ▸ h
    · have h := hw [b, a, b, a⁻¹, a⁻¹, b, a⁻¹] (by simp)
      exact (show ([b, a, b, a⁻¹, a⁻¹, b, a⁻¹] : List S₆).prod =
        swap 0 5 * swap 0 1 by decide) ▸ h
  have hpair (i j : Fin 6) (hi : i ≠ 0) (hj : j ≠ 0) : swap 0 i * swap 0 j ∈ H := by
    have h := H.mul_mem (hstar i hi) (H.inv_mem (hstar j hj))
    simpa [mul_inv_rev, mul_assoc] using h
  have hform : ∀ i j k : Fin 6, i ≠ j → j ≠ k → i ≠ k →
      List.formPerm [i, j, k] =
        if i = 0 then swap 0 k * swap 0 j
        else if j = 0 then swap 0 i * swap 0 k
        else if k = 0 then swap 0 j * swap 0 i
        else (swap 0 j * swap 0 i) * (swap 0 k * swap 0 j) := by decide
  have hall (g : S₆) (hg : g.IsThreeCycle) : g ∈ H := by
    obtain ⟨s, hs⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr
      ((by decide : (List.formPerm [0, 1, 2] : S₆).cycleType = {3}).trans hg.cycleType.symm))
    have hg' : g = List.formPerm [s 0, s 1, s 2] := by
      rw [← hs]
      change s * (swap 0 1 * swap 1 2) * s⁻¹ = swap (s 0) (s 1) * swap (s 1) (s 2)
      rw [swap_apply_apply, swap_apply_apply]
      group
    have h01 : s 0 ≠ s 1 := fun h => (by decide : (0 : Fin 6) ≠ 1) (s.injective h)
    have h12 : s 1 ≠ s 2 := fun h => (by decide : (1 : Fin 6) ≠ 2) (s.injective h)
    have h02 : s 0 ≠ s 2 := fun h => (by decide : (0 : Fin 6) ≠ 2) (s.injective h)
    rw [hg', hform _ _ _ h01 h12 h02]
    split_ifs with h0 h1 h2
    · exact hpair _ _ (h0 ▸ h02.symm) (h0 ▸ h01.symm)
    · exact hpair _ _ (h1 ▸ h01) (h1 ▸ h12.symm)
    · exact hpair _ _ (h2 ▸ h12) (h2 ▸ h02)
    · exact H.mul_mem (hpair _ _ h1 h0) (hpair _ _ h2 h1)
  have hle : alternatingGroup (Fin 6) ≤ H := by
    rw [← closure_three_cycles_eq_alternating]
    exact (Subgroup.closure_le H).mpr hall
  have he : (Subgroup.closure ({a6FiveCycle, a6Involution} : Set A₆)).map
      (alternatingGroup (Fin 6)).subtype = H := by
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    simp [a, b]
  have hmap : (Subgroup.closure ({a6FiveCycle, a6Involution} : Set A₆)).map
      (alternatingGroup (Fin 6)).subtype = (⊤ : Subgroup A₆).map
      (alternatingGroup (Fin 6)).subtype := by
    apply le_antisymm (Subgroup.map_mono le_top)
    rw [he, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hle
  exact Subgroup.map_injective Subtype.val_injective hmap

/-- grp.permutations.aut-of-a6.
If an automorphism fixes the chosen five-cycle, the image of the second
generator belongs to this list, as certified below. -/
private def a6InvolutionImages : List S₆ :=
  [swap 0 2 * swap 3 5, swap 0 2 * swap 4 5, swap 0 3 * swap 1 5,
   swap 0 3 * swap 2 5, swap 0 5 * swap 1 3, swap 0 5 * swap 2 4,
   swap 1 3 * swap 4 5, swap 1 4 * swap 2 5, swap 1 4 * swap 3 5,
   swap 1 5 * swap 2 4]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- grp.permutations.aut-of-a6.
A kernel-checked enumeration of products of two disjoint swaps whose product
with the fixed five-cycle has order four. -/
private theorem a6InvolutionImageEnumeration :
    ∀ i j k l : Fin 6, [i, j, k, l].Nodup →
      (((a6FiveCycle : S₆) * (swap i j * swap k l)) ^ 4 = 1 ∧
        ((a6FiveCycle : S₆) * (swap i j * swap k l)) ^ 2 ≠ 1) →
      swap i j * swap k l ∈ a6InvolutionImages := by
  intro i
  fin_cases i <;> decide

/-- grp.permutations.aut-of-a6.
Any automorphism fixing the first generator has its second image in the
enumerated list. -/
private theorem a6AutomorphismFixingFirst (ψ : MulAut A₆) (hψ : ψ a6FiveCycle = a6FiveCycle) :
    (ψ a6Involution : S₆) ∈ a6InvolutionImages := by
  let a := (a6FiveCycle : S₆)
  let b := (a6Involution : S₆)
  let y := (ψ a6Involution : S₆)
  have hb : orderOf b = 2 := by rw [← lcm_cycleType]; decide
  have horder (x : A₆) : orderOf (ψ x : S₆) = orderOf (x : S₆) := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, ψ.orderOf_eq]
  have ht := (AutOfSn.primeOrderCycleType 6 2 (by decide) y).mp
    ((horder a6Involution).trans hb)
  obtain ⟨k, hk, hfit, ht⟩ := ht
  have hsign : sign y = 1 := ψ a6Involution |>.property
  rw [sign_of_cycleType, ht, Multiset.sum_replicate, Multiset.card_replicate, nsmul_eq_mul] at hsign
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have htwo : k = 2 := by
    rcases hk' with rfl | rfl | rfl
    · exact ((by decide : (-1 : ℤˣ) ^ (1 * 2 + 1) ≠ 1) hsign).elim
    · rfl
    · exact ((by decide : (-1 : ℤˣ) ^ (3 * 2 + 3) ≠ 1) hsign).elim
  subst k
  have htype : b.cycleType = {2, 2} := by decide
  obtain ⟨s, hs⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (htype.trans ht.symm))
  have hy : y = swap (s 0) (s 2) * swap (s 3) (s 5) := by
    rw [← hs, swap_apply_apply, swap_apply_apply]
    change s * (swap 0 2 * swap 3 5) * s⁻¹ = _
    group
  have hp (k : ℕ) :
      (a * y) ^ k = 1 ↔ (a * b) ^ k = 1 := by
    have he : (ψ ((a6FiveCycle * a6Involution) ^ k) : S₆) = (a * y) ^ k := by
      rw [map_pow, map_mul, hψ]
      rfl
    rw [← he]
    constructor
    · intro h
      have hh := ψ.injective (show ψ ((a6FiveCycle * a6Involution) ^ k) = ψ 1 from
        Subtype.ext (h.trans (congrArg Subtype.val (map_one ψ)).symm))
      exact congrArg Subtype.val hh
    · intro h
      have hh : (a6FiveCycle * a6Involution) ^ k = 1 := Subtype.ext h
      rw [hh, map_one]
      rfl
  have h4 : (a * y) ^ 4 = 1 := (hp 4).mpr (by decide)
  have h2 : (a * y) ^ 2 ≠ 1 := fun h => (by decide : (a * b) ^ 2 ≠ 1) ((hp 2).mp h)
  change y ∈ a6InvolutionImages
  rw [hy] at h4 h2 ⊢
  apply a6InvolutionImageEnumeration (s 0) (s 2) (s 3) (s 5) _ ⟨h4, h2⟩
  exact List.Nodup.map s.injective (by decide : ([0, 2, 3, 5] : List (Fin 6)).Nodup)

/-- grp.permutations.aut-of-a6, parts 1 and 2.
In place of reconstructing conjugations from three-cycles, bound the number
of automorphisms by the possible images of two generators: 144 five-cycles
and, once the five-cycle is normalized, at most ten second images. -/
theorem restrictToA6BijectiveAndOrder :
    Function.Bijective restrictToA6 ∧ Nat.card (MulAut A₆) = 1440 := by
  classical
  let T : Finset S₆ := Finset.univ.filter fun g => g.cycleType = {5}
  let U : Finset S₆ := a6InvolutionImages.toFinset
  have hcT : T.card = 144 := (outerCycleClasses.2 ({5}, {5}, 144) (by decide)).1
  have hcU : U.card ≤ 10 := List.toFinset_card_le a6InvolutionImages
  have ha : (a6FiveCycle : S₆).cycleType = {5} := by decide
  have hor : orderOf (a6FiveCycle : S₆) = 5 := by rw [← lcm_cycleType, ha]; decide
  have firstType (ψ : MulAut A₆) : (ψ a6FiveCycle : S₆).cycleType = {5} := by
    have h : orderOf (ψ a6FiveCycle : S₆) = 5 := by
      rwa [Subgroup.orderOf_coe, ψ.orderOf_eq, ← Subgroup.orderOf_coe]
    obtain ⟨k, hk, hfit, hh⟩ := (AutOfSn.primeOrderCycleType 6 5 (by decide) _).mp h
    obtain (rfl : k = 1) := by omega
    exact hh
  let first (ψ : MulAut A₆) : T := ⟨ψ a6FiveCycle, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, firstType ψ⟩⟩
  have hconj (t : T) : ∃ s : S₆, s * a6FiveCycle * s⁻¹ = t := by
    apply isConj_iff.mp
    exact isConj_iff_cycleType_eq.mpr (ha.trans (Finset.mem_filter.mp t.property).2.symm)
  choose s hs using hconj
  let normalize (t : T) : MulAut A₆ := MulAut.conjNormal (s t)⁻¹
  have hnormalize (ψ : MulAut A₆) : (normalize (first ψ) * ψ) a6FiveCycle = a6FiveCycle := by
    apply Subtype.ext
    change (s (first ψ))⁻¹ * (ψ a6FiveCycle : S₆) * ((s (first ψ))⁻¹)⁻¹ = _
    have hh := hs (first ψ)
    change s (first ψ) * (a6FiveCycle : S₆) * (s (first ψ))⁻¹ = (ψ a6FiveCycle : S₆) at hh
    rw [← hh]
    group
  let encode (ψ : MulAut A₆) : T × U :=
    ⟨first ψ, ⟨(normalize (first ψ) * ψ) a6Involution,
      List.mem_toFinset.mpr (a6AutomorphismFixingFirst _ (hnormalize ψ))⟩⟩
  have injectiveEncode : Function.Injective encode := by
    intro ψ χ h
    have hf : first ψ = first χ := congrArg Prod.fst h
    have hnorm : normalize (first ψ) * ψ = normalize (first χ) * χ := by
      have hh := congrArg (fun z : T × U => (z.2 : S₆)) h
      have he : (normalize (first ψ) * ψ).toMonoidHom =
          (normalize (first χ) * χ).toMonoidHom := by
        apply MonoidHom.eq_of_eqOn_dense a6Generators
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact (hnormalize ψ).trans (hnormalize χ).symm
        · exact Subtype.ext hh
      exact MulEquiv.ext fun g => DFunLike.congr_fun he g
    rw [hf] at hnorm
    exact mul_left_cancel hnorm
  have : Finite (MulAut A₆) := Finite.of_injective _ injectiveEncode
  have : Finite (MulAut S₆) := Finite.of_injective _ restrictToA6Injective
  have hupper := Nat.card_le_card_of_injective encode injectiveEncode
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥T), Nat.card_eq_fintype_card (α := ↥U),
    Fintype.card_coe, Fintype.card_coe, hcT] at hupper
  have hlower := Nat.card_le_card_of_injective restrictToA6 restrictToA6Injective
  rw [innerIndexAndAutomorphismOrder.2.2] at hlower
  have hcard : Nat.card (MulAut A₆) = 1440 :=
    le_antisymm (hupper.trans (Nat.mul_le_mul_left 144 hcU)) hlower
  exact ⟨(Nat.bijective_iff_injective_and_card _).mpr
    ⟨restrictToA6Injective, innerIndexAndAutomorphismOrder.2.2.trans hcard.symm⟩, hcard⟩

/-- grp.permutations.aut-of-a6, conjugation on A₆ by a permutation in S₆. -/
def conjugationOnA6 : S₆ →* MulAut A₆ := MulAut.conjNormal

/-- grp.permutations.aut-of-a6, the conjugations by S₆ are precisely
the restrictions of its inner automorphisms. -/
theorem conjugationOnA6IsRestriction :
    restrictToA6.comp (MulAut.conj : S₆ →* MulAut S₆) = conjugationOnA6 := by
  apply MonoidHom.ext
  intro s
  exact MulEquiv.ext fun a => Subtype.ext rfl

/-- grp.permutations.aut-of-a6, part 2.
The two conjugation images have the stated sizes and indices, and conjugation
by even permutations yields exactly the inner automorphisms of A₆. -/
theorem alternatingConjugationIndices :
    Function.Injective conjugationOnA6 ∧
    Nat.card ↥conjugationOnA6.range = 720 ∧ conjugationOnA6.range.index = 2 ∧
    (conjugationOnA6.comp (alternatingGroup (Fin 6)).subtype).range =
      (MulAut.conj : A₆ →* MulAut A₆).range ∧
    (MulAut.conj : A₆ →* MulAut A₆).range.index = 4 := by
  have hr : Function.Injective conjugationOnA6 := AutOfSn.alternatingConjugationInjective 6 (by decide)
  have he : conjugationOnA6.comp (alternatingGroup (Fin 6)).subtype = (MulAut.conj : A₆ →* MulAut A₆) :=
    MonoidHom.ext fun _ => MulAut.conjNormal_val
  have hc : Nat.card ↥conjugationOnA6.range = 720 := by
    let e := MulEquiv.ofBijective conjugationOnA6.rangeRestrict
      ⟨MonoidHom.rangeRestrict_injective_iff.mpr hr, MonoidHom.rangeRestrict_surjective _⟩
    rw [← Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  have hi := conjugationOnA6.range.index_mul_card
  rw [hc, restrictToA6BijectiveAndOrder.2] at hi
  have hr' : Function.Injective (MulAut.conj : A₆ →* MulAut A₆) := he ▸ hr.comp Subtype.val_injective
  have hc' : Nat.card ↥(MulAut.conj : A₆ →* MulAut A₆).range = 360 := by
    let e := MulEquiv.ofBijective (MulAut.conj : A₆ →* MulAut A₆).rangeRestrict
      ⟨MonoidHom.rangeRestrict_injective_iff.mpr hr', MonoidHom.rangeRestrict_surjective _⟩
    rw [← Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hi' := (MulAut.conj : A₆ →* MulAut A₆).range.index_mul_card
  rw [hc', restrictToA6BijectiveAndOrder.2] at hi'
  exact ⟨hr, hc, Nat.mul_right_cancel (by decide : 0 < 720) (hi.trans (by decide)),
    congrArg MonoidHom.range he,
    Nat.mul_right_cancel (by decide : 0 < 360) (hi'.trans (by decide))⟩

/-- grp.permutations.aut-of-a6, part 3.
The automorphisms outside S₆-conjugation exchange the two order-three types,
and the exchange characterizes that coset. -/
theorem alternatingOuterCycleExchange (ψ : MulAut A₆) :
    (ψ ∉ conjugationOnA6.range ↔
      ∃ a : A₆, (a : S₆).cycleType = {3} ∧ (ψ a : S₆).cycleType = {3, 3}) ∧
    (ψ ∉ conjugationOnA6.range → ∀ a : A₆,
      ((a : S₆).cycleType = {3} ↔ (ψ a : S₆).cycleType = {3, 3}) ∧
      ((a : S₆).cycleType = {3, 3} ↔ (ψ a : S₆).cycleType = {3})) := by
  obtain ⟨φ, rfl⟩ := restrictToA6BijectiveAndOrder.1.surjective ψ
  have hφ (h : restrictToA6 φ ∉ conjugationOnA6.range) : φ ∉ innerS6 := by
    rintro ⟨s, rfl⟩
    exact h ⟨s, (DFunLike.congr_fun conjugationOnA6IsRestriction s).symm⟩
  have h₁ := outerCycleClasses.2 ({3}, {3, 3}, 40) (by decide)
  have h₂ := outerCycleClasses.2 ({3, 3}, {3}, 40) (by decide)
  have exchange (h : restrictToA6 φ ∉ conjugationOnA6.range) (a : A₆) :
      ((a : S₆).cycleType = {3} ↔ (restrictToA6 φ a : S₆).cycleType = {3, 3}) ∧
      ((a : S₆).cycleType = {3, 3} ↔ (restrictToA6 φ a : S₆).cycleType = {3}) :=
    ⟨h₁.2 φ (hφ h) a, h₂.2 φ (hφ h) a⟩
  refine ⟨⟨fun h => ?_, ?_⟩, exchange⟩
  · let a : A₆ := ⟨List.formPerm [0, 1, 2], by rw [mem_alternatingGroup]; decide⟩
    have ha : (a : S₆).cycleType = {3} := by decide
    exact ⟨a, ha, (exchange h a).1.mp ha⟩
  · rintro ⟨a, ha, hψa⟩ ⟨s, hs⟩
    rw [← hs] at hψa
    change (s * (a : S₆) * s⁻¹).cycleType = {3, 3} at hψa
    rw [cycleType_conj, ha] at hψa
    exact (by decide : ({3} : Multiset ℕ) ≠ {3, 3}) hψa

/-- grp.permutations.aut-of-a6, part 3, the sizes of the two order-three classes.
Both S₆ types lie in A₆, so the count is unchanged on passing to the subgroup. -/
theorem alternatingOrderThreeClassSizes :
    Nat.card {a : A₆ // (a : S₆).cycleType = {3}} = 40 ∧
    Nat.card {a : A₆ // (a : S₆).cycleType = {3, 3}} = 40 := by
  have count (m : Multiset ℕ) (hm : m = {3} ∨ m = {3, 3})
      (hc : (Finset.univ.filter fun g : S₆ => g.cycleType = m).card = 40) :
      Nat.card {a : A₆ // (a : S₆).cycleType = m} = 40 := by
    let T := Finset.univ.filter fun g : S₆ => g.cycleType = m
    let e : {a : A₆ // (a : S₆).cycleType = m} ≃ T :=
      { toFun := fun a => ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩⟩
        invFun := fun g => ⟨⟨g, by
          have hg := (Finset.mem_filter.mp g.property).2
          rw [mem_alternatingGroup, sign_of_cycleType, hg]
          rcases hm with rfl | rfl <;> decide⟩, (Finset.mem_filter.mp g.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hc
  exact ⟨count {3} (Or.inl rfl) (outerCycleClasses.2 ({3}, {3, 3}, 40) (by decide)).1,
    count {3, 3} (Or.inr rfl) (outerCycleClasses.2 ({3, 3}, {3}, 40) (by decide)).1⟩

/-- grp.permutations.aut-of-a6, parts 1–3. -/
theorem automorphismsOfA6 :
    Function.Bijective restrictToA6 ∧ Nat.card (MulAut A₆) = 1440 ∧
    restrictToA6.comp (MulAut.conj : S₆ →* MulAut S₆) = conjugationOnA6 ∧
    (Function.Injective conjugationOnA6 ∧
      Nat.card ↥conjugationOnA6.range = 720 ∧ conjugationOnA6.range.index = 2 ∧
      (conjugationOnA6.comp (alternatingGroup (Fin 6)).subtype).range = (MulAut.conj : A₆ →* MulAut A₆).range ∧
      (MulAut.conj : A₆ →* MulAut A₆).range.index = 4) ∧
    ¬ Function.Surjective conjugationOnA6 ∧
    (MulAut.conj : A₆ →* MulAut A₆).range.Normal ∧
    Nat.card (MulAut A₆ ⧸ (MulAut.conj : A₆ →* MulAut A₆).range) = 4 ∧
    (∀ ψ : MulAut A₆,
      (ψ ∉ conjugationOnA6.range ↔
        ∃ a : A₆, (a : S₆).cycleType = {3} ∧ (ψ a : S₆).cycleType = {3, 3}) ∧
      (ψ ∉ conjugationOnA6.range → ∀ a : A₆,
        ((a : S₆).cycleType = {3} ↔ (ψ a : S₆).cycleType = {3, 3}) ∧
        ((a : S₆).cycleType = {3, 3} ↔ (ψ a : S₆).cycleType = {3}))) ∧
    Nat.card {a : A₆ // (a : S₆).cycleType = {3}} = 40 ∧
    Nat.card {a : A₆ // (a : S₆).cycleType = {3, 3}} = 40 :=
  ⟨restrictToA6BijectiveAndOrder.1, restrictToA6BijectiveAndOrder.2,
    conjugationOnA6IsRestriction, alternatingConjugationIndices,
    (fun hs => by
      have hi := alternatingConjugationIndices.2.2.1
      rw [MonoidHom.range_eq_top.mpr hs, Subgroup.index_top] at hi
      exact (by decide : (1 : ℕ) ≠ 2) hi),
    innerAutomorphismsNormal A₆, alternatingConjugationIndices.2.2.2.2,
    alternatingOuterCycleExchange, alternatingOrderThreeClassSizes⟩

-- Proof certificates for the two actions.
open Subgroup
open Arche.Lessons.Cosets

-- quoted result: grp.permutations.normal-subgroups-of-s4
-- The four-group and its order (grp.permutations.klein-four-in-s4) come
-- from alternatingGroup.coe_kleinFour_of_card_eq_four and kleinFour_card_of_card_eq_four.
set_option maxRecDepth 4096 in
private theorem normalOrdersFour (K : Subgroup (Perm (Fin 4))) [K.Normal] :
    (K = ⊥ ∧ Nat.card K = 1) ∨
    (K = (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype ∧
      Nat.card K = 4) ∨
    (K = alternatingGroup (Fin 4) ∧ Nat.card K = 12) ∨ (K = ⊤ ∧ Nat.card K = 24) := by
  by_cases hb : K = ⊥
  · exact .inl ⟨hb, hb ▸ card_bot⟩
  right
  -- In each nonidentity cycle type, multiply by a suitable conjugate
  -- to get a double transposition. Normality then gives the entire four-group.
  have product : ∀ g : Perm (Fin 4), g ≠ 1 → ∃ t : Perm (Fin 4),
      (g * (t * g * t⁻¹)).cycleType = {2, 2} := by decide
  obtain ⟨g, ng⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
  obtain ⟨t, ht⟩ := product g (fun h => ng (Subtype.ext h))
  have mem := K.mul_mem g.property (Subgroup.Normal.conj_mem g.val g.property t)
  let A := alternatingGroup (Fin 4)
  let V := (alternatingGroup.kleinFour (Fin 4)).map A.subtype
  have hc : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have hv : Nat.card V = 4 :=
    (card_map_of_injective A.subtype_injective).trans
      (alternatingGroup.kleinFour_card_of_card_eq_four hc)
  have incl : V ≤ K := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ (alternatingGroup.kleinFour (Fin 4) : Set (alternatingGroup (Fin 4))) at hx
    rw [alternatingGroup.coe_kleinFour_of_card_eq_four hc] at hx
    rcases hx with hx | hx
    · change x = 1 at hx
      rw [hx, map_one]
      exact K.one_mem
    · change x.val.cycleType = {2, 2} at hx
      obtain ⟨s, hs⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (ht.trans hx.symm))
      change x.val ∈ K
      rw [← hs]
      exact Subgroup.Normal.conj_mem _ mem s
  have dv := Subgroup.card_dvd_of_le incl
  rw [hv] at dv
  by_cases hs : Nat.card K ≤ 6
  · have eq := Subgroup.eq_of_le_of_card_ge incl (by rw [hv]; omega)
    exact .inl ⟨eq.symm, eq ▸ hv⟩
  right
  have hi := K.index_mul_card
  rw [Nat.card_perm, Nat.card_fin, show (4 : ℕ).factorial = 24 by decide] at hi
  have hi3 : K.index ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul h (show 7 ≤ Nat.card K by omega)
    omega
  interval_cases h : K.index
  · omega
  · exact .inr ⟨Subgroup.index_eq_one.mp h, by omega⟩
  · exact .inl ⟨eq_alternatingGroup_of_index_eq_two h, by omega⟩
  -- A quotient of order three kills every transposition.
  have hall : K = ⊤ := by
    apply top_unique
    rw [← closure_isSwap, Subgroup.closure_le]
    rintro _ ⟨a, b, _, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    have hp : (QuotientGroup.mk (swap a b) : Perm (Fin 4) ⧸ K) ^ 3 = 1 := by
      rw [← show Nat.card (Perm (Fin 4) ⧸ K) = 3 from h]
      exact pow_card_eq_one'
    simpa [pow_succ, ← QuotientGroup.mk_mul] using hp
  rw [hall, index_top] at h
  omega

private theorem nonidentityCount {G : Type} [Group G] [Finite G] :
    Nat.card {x : G // x ≠ 1} = Nat.card G - 1 := by
  classical
  let := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card, Ne, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

-- kernel, degree three: the conjugate moves the third point.
private theorem normalInsideTwo (H K : Subgroup (Perm (Fin 3))) [K.Normal]
    (hle : K ≤ H) (hc : Nat.card H = 2) : K = ⊥ := by
  by_contra h
  have he := Subgroup.eq_of_le_of_card_ge hle (by
    have := K.one_lt_card_iff_ne_bot.mpr h
    omega)
  rw [← he] at hc
  obtain ⟨τ, ht⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
  have nt : τ.val ≠ 1 := fun e => ht (Subtype.ext e)
  have ho : orderOf τ.val = 2 := by
    have hd := K.orderOf_dvd_natCard τ.property
    rw [hc] at hd
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (mt orderOf_eq_one_iff.mp nt)
  obtain ⟨k, hk, hfit, htau⟩ := (AutOfSn.primeOrderCycleType 3 2 Nat.prime_two τ.val).mp ho
  have hs : τ.val.IsSwap := isSwap_iff_cycleType.mpr (by rw [htau, show k = 1 by omega]; rfl)
  obtain ⟨a,b,ab,hab⟩ := hs
  obtain ⟨c,ac,bc⟩ := (show ∀ a b : Fin 3, ∃ c, a ≠ c ∧ b ≠ c by decide) a b
  have hm := Subgroup.Normal.conj_mem (H := K) τ.val τ.property (swap b c)
  rw [hab, swap_inv, swap_mul_swap_mul_swap ab ac, swap_comm c a] at hm
  have hu := (Nat.card_eq_one_iff_unique.mp
    (show Nat.card {x : K // x ≠ 1} = 1 by rw [nonidentityCount, hc])).1
  have hne : (⟨swap a c, hm⟩ : K) ≠ 1 := by
    intro e
    have heq : swap a c a = a := DFunLike.congr_fun (congrArg Subtype.val e) a
    exact ac (by simpa using heq.symm)
  have eq : swap a c = τ.val := congrArg (fun x : {x : K // x ≠ 1} => x.val.val)
    (hu.elim ⟨⟨_, hm⟩, hne⟩ ⟨τ, ht⟩)
  rw [hab] at eq
  exact bc (by simpa using DFunLike.congr_fun eq.symm a)

private theorem smallNormalFromFive {n : ℕ} (hn : 5 ≤ n) (K : Subgroup (Perm (Fin n)))
    [K.Normal] (small : 2 * Nat.card K < n.factorial) : K = ⊥ := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  rcases (SymmetricNormal.normalSubgroupsFromFive hn K).mp inferInstance with h | h | h
  · exact h
  · rw [h, two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin] at small
    omega
  · rw [h, card_top, Nat.card_perm, Nat.card_fin] at small
    omega

-- s-n-minus-1: extend by fixing j, with inverse restriction to its complement.
private theorem stabilizerOnRemaining {n : ℕ} (j : Fin n) :
    Nonempty (MulAction.stabilizer (Perm (Fin n)) j ≃* Perm (Fin (n - 1))) := by
  let G := Perm (Fin n)
  let f : Perm {a : Fin n // a ≠ j} →* G := ofSubtype
  have he : f.range = MulAction.stabilizer G j := by
    ext g
    constructor
    · rintro ⟨g, rfl⟩
      exact ofSubtype_apply_of_not_mem g (not_not_intro rfl)
    · intro hg
      change g j = j at hg
      have hpres (x : Fin n) : g x ≠ j ↔ x ≠ j :=
        not_congr ⟨fun h => g.injective (h.trans hg.symm), fun h => h ▸ hg⟩
      refine ⟨g.subtypePerm hpres, ofSubtype_subtypePerm hpres (fun x hx e => ?_)⟩
      exact hx (e.symm ▸ hg)
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr ofSubtype_injective,
      MonoidHom.rangeRestrict_surjective _⟩
  let d : {a : Fin n // a ≠ j} ≃ Fin (n - 1) :=
    Fintype.equivFinOfCardEq (by simp [Ne, Fintype.card_subtype_compl])
  exact ⟨(MulEquiv.subgroupCongr he.symm).trans (e.symm.trans d.permCongrHom)⟩

/-- grp.permutations.index-n-subgroup-is-s-n-minus-1.proof-the-coset-action-is-faithful -/
theorem faithfulCosetAction {n : ℕ} (hn : 1 ≤ n) (H : Subgroup (Perm (Fin n)))
    (hi : H.index = n) :
    Function.Bijective (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n) ⧸ H)) ∧
    Nonempty ((Perm (Fin n) ⧸ H) ≃ Fin n) ∧
    (∃ α : ((Perm (Fin n) ⧸ H) ≃ Fin n) → MulAut (Perm (Fin n)),
      (∀ b, (α b).toMonoidHom = b.permCongrHom.toMonoidHom.comp
          (MulAction.toPermHom (Perm (Fin n)) (Perm (Fin n) ⧸ H)) ∧
        H.map (α b).toMonoidHom =
          MulAction.stabilizer (Perm (Fin n)) (b ((1 : Perm (Fin n)) : _ ⧸ H))) ∧
      ∀ b b', α b' = MulAut.conj (b.symm.trans b') * α b ∧
        (α b ∈ MonoidHom.range MulAut.conj ↔ α b' ∈ MonoidHom.range MulAut.conj)) ∧
    Nonempty (H ≃* Perm (Fin (n - 1))) := by
  classical
  let G := Perm (Fin n)
  let θ := MulAction.toPermHom G (G ⧸ H)
  -- coset-action
  have fact : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ m => exact Nat.factorial_succ m
  have size : Nat.card H = (n - 1).factorial := by
    have h := H.index_mul_card
    rw [hi, Nat.card_perm, Nat.card_fin, fact] at h
    exact Nat.eq_of_mul_eq_mul_left hn h
  have le : θ.ker ≤ H := H.normalCore_eq_ker ▸ H.normalCore_le
  have dvd : Nat.card θ.ker ∣ (n - 1).factorial := by
    have h := (Statements.Lagrange.lagrange (θ.ker.subgroupOf H)).2.2.2.2.1
    rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv, size] at h
    exact h
  -- kernel (core)
  have kernel : θ.ker = ⊥ := by
    by_cases large : 5 ≤ n
    · apply smallNormalFromFive large
      rw [fact]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (Nat.factorial_pos _) dvd))
        (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _))
    by_cases four : n = 4
    · subst n
      change Nat.card θ.ker ∣ 6 at dvd
      apply Subgroup.eq_bot_of_card_eq
      rcases normalOrdersFour θ.ker with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      all_goals rw [h] at dvd; norm_num at dvd
    by_cases three : n = 3
    · subst n
      exact normalInsideTwo H θ.ker le size
    have trivial : H = ⊥ := H.eq_bot_of_card_eq (by
      rw [size]; rcases (show n - 1 = 0 ∨ n - 1 = 1 by omega) with e | e <;> rw [e] <;> rfl)
    exact bot_unique (le.trans_eq trivial)
  -- isomorphism
  have count : Nat.card (G ⧸ H) = n := hi
  have bij : Function.Bijective θ := by
    apply (Nat.bijective_iff_injective_and_card θ).mpr
    refine ⟨θ.ker_eq_bot_iff.mp kernel, ?_⟩
    dsimp [G]
    rw [Nat.card_perm, Nat.card_perm, Nat.card_fin, count]
  let b₀ : (G ⧸ H) ≃ Fin n := Fintype.equivFinOfCardEq
    (by simpa [Nat.card_eq_fintype_card] using count)
  -- point-stabiliser
  let α (b : (G ⧸ H) ≃ Fin n) := (MulEquiv.ofBijective θ bij).trans b.permCongrHom
  let base : G ⧸ H := ((1 : G) : G ⧸ H)
  have point (b : (G ⧸ H) ≃ Fin n) :
      H.map (α b).toMonoidHom = MulAction.stabilizer G (b base) := by
    have fix (g : G) : α b g (b base) = b base ↔ g ∈ H := by
      change b (g • b.symm (b base)) = b base ↔ g ∈ H
      rw [b.symm_apply_apply, b.injective.eq_iff]
      change g ∈ MulAction.stabilizer G base ↔ g ∈ H
      rw [MulAction.stabilizer_quotient]
    ext g
    obtain ⟨x, rfl⟩ := (α b).surjective g
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact (fix x).mpr ((α b).injective hxy ▸ hy)
    · exact fun hx => ⟨x, (fix x).mp hx, rfl⟩
  refine ⟨bij, ⟨b₀⟩, ⟨α, fun b => ⟨rfl, point b⟩, ?_⟩, ?_⟩
  -- numbering
  · intro b b'
    let π : Perm (Fin n) := b.symm.trans b'
    have changeNum : α b' = MulAut.conj π * α b := by
      ext g i : 2
      change b' (g • b'.symm i) =
        b' (b.symm (b (g • b.symm (b (b'.symm i)))))
      simp
    refine ⟨changeNum, ?_⟩
    rw [changeNum]
    constructor
    · rintro ⟨σ, e⟩
      exact ⟨π * σ, by rw [map_mul, e]⟩
    · rintro ⟨ρ, e⟩
      exact ⟨π⁻¹ * ρ, by rw [map_mul, map_inv, e, inv_mul_cancel_left]⟩
  -- s-n-minus-1
  · obtain ⟨d⟩ := stabilizerOnRemaining (b₀ base)
    exact ⟨(H.equivMapOfInjective _ (α b₀).injective).trans
      ((MulEquiv.subgroupCongr (point b₀)).trans d)⟩

local notation "S₅" => Perm (Fin 5)
local notation "Y₅" => {Q : Subgroup S₅ // Nat.card Q = 5}
local notation "X₅" => {x : S₅ // orderOf x = 5}

-- six-subgroups: a single length five accounts for all five letters.
private theorem orderFiveShape (x : S₅) :
    orderOf x = 5 ↔ x.cycleType = Multiset.replicate 1 5 := by
  rw [AutOfSn.primeOrderCycleType 5 5 (by decide)]
  constructor
  · rintro ⟨k, hk, hfit, e⟩
    rwa [show k = 1 by omega] at e
  · exact fun h => ⟨1, le_rfl, by decide, h⟩

private theorem generatesFive (Q : Y₅) (x : Q.val) (hx : x ≠ 1) :
    zpowers x.val = Q.val := by
  have gen := (Lagrange.primeOrderBySubgroupDivisors 5 (by decide) Q.property).2.1 x hx
  have h := congrArg (Subgroup.map Q.val.subtype) gen
  rw [MonoidHom.map_zpowers, Subgroup.map_top, range_subtype] at h
  exact h

private theorem fourGenerators (Q : Y₅) :
    Nat.card {x : Q.val // x ≠ 1} = 4 := by
  rw [nonidentityCount, Q.property]

private theorem sixSubgroups : Nat.card Y₅ = 6 := by
  classical
  have count : Nat.card X₅ = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [orderFiveShape]
    rw [AutOfSn.repeatedCycleTypeCard 5 5 1 (by decide) (by decide) (by decide)]
    decide
  let pairs := Σ Q : Y₅, {x : Q.val // x ≠ 1}
  let forget : pairs → X₅ := fun ⟨Q, x⟩ => ⟨x.val.val, by
    rw [← Nat.card_zpowers, generatesFive Q x.val x.property, Q.property]⟩
  have unique : Function.Injective forget := by
    rintro ⟨Q, x⟩ ⟨R, y⟩ h
    have e : x.val.val = y.val.val := congrArg Subtype.val h
    have same : Q = R := Subtype.ext (by
      rw [← generatesFive Q x.val x.property, ← generatesFive R y.val y.property, e])
    subst R
    exact congrArg (Sigma.mk Q) (Subtype.ext (Subtype.ext e))
  have covers : Function.Surjective forget := by
    rintro ⟨x, hx⟩
    let Q : Y₅ := ⟨zpowers x, (Nat.card_zpowers x).trans hx⟩
    let a : Q.val := ⟨x, mem_zpowers x⟩
    have ha : a ≠ 1 := by
      intro h
      have e : x = 1 := congrArg Subtype.val h
      rw [e, orderOf_one] at hx
      omega
    exact ⟨⟨Q, ⟨a, ha⟩⟩, rfl⟩
  let := Fintype.ofFinite Y₅
  have total : Nat.card pairs = 24 :=
    (Nat.card_congr (Equiv.ofBijective forget ⟨unique, covers⟩)).trans count
  dsimp [pairs] at total
  rw [Nat.card_sigma] at total
  simp only [fourGenerators, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at total
  omega

-- transitive: conjugation preserves order and sends generators to generators.
@[instance_reducible] noncomputable def conjugateFive : MulAction S₅ Y₅ where
  smul g Q := ⟨Q.val.map (MulAut.conj g).toMonoidHom,
    (card_map_of_injective (MulAut.conj g).injective).trans Q.property⟩
  one_smul Q := by
    apply Subtype.ext
    change Q.val.map (MulAut.conj (1 : S₅)).toMonoidHom = Q.val
    rw [map_one]
    exact Subgroup.map_id _
  mul_smul g h Q := by
    apply Subtype.ext
    change Q.val.map (MulAut.conj (g * h)).toMonoidHom =
      (Q.val.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom
    rw [map_mul, Subgroup.map_map]
    rfl

attribute [local instance] conjugateFive

private theorem conjugateGenerators : MulAction.IsPretransitive S₅ Y₅ := by
  have gen (Q : Y₅) : ∃ x : S₅, orderOf x = 5 ∧ zpowers x = Q.val := by
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp
      (show 0 < Nat.card {x : Q.val // x ≠ 1} by rw [fourGenerators]; decide)).1
    have e := generatesFive Q x.val x.property
    exact ⟨x.val.val, by rw [← Nat.card_zpowers, e, Q.property], e⟩
  constructor
  intro Q R
  obtain ⟨x,hx,ex⟩ := gen Q
  obtain ⟨y,hy,ey⟩ := gen R
  obtain ⟨g, hg⟩ := isConj_iff.mp ((Conjugacy.conjugacyIffSameCycleType x y).mpr
    (((orderFiveShape x).mp hx).trans ((orderFiveShape y).mp hy).symm))
  refine ⟨g, Subtype.ext ?_⟩
  change Q.val.map (MulAut.conj g).toMonoidHom = R.val
  rw [← ex, MonoidHom.map_zpowers]
  change zpowers (g * x * g⁻¹) = R.val
  rw [hg, ey]

/-- grp.permutations.transitive-s5-in-s6.proof-s5-on-its-six-subgroups-of-order-5.
The action on the subtype is conjugateFive, for every numbering. -/
theorem transitiveByFiveCycles :
    Nat.card Y₅ = 6 ∧ MulAction.IsPretransitive S₅ Y₅ ∧ Nonempty (Y₅ ≃ Fin 6) ∧
    ∀ b : Y₅ ≃ Fin 6, ∃ Φ : S₅ →* S₆,
      (∀ g Q, Φ g (b Q) = b (g • Q)) ∧ Function.Injective Φ ∧
      Nat.card Φ.range = 120 ∧ Φ.range.index = 6 ∧ Nonempty (Φ.range ≃* S₅) ∧
      MulAction.IsPretransitive Φ.range (Fin 6) ∧
      ∀ i : Fin 6, (∃ h : Φ.range, h.val i ≠ i) ∧
        Φ.range ≠ MulAction.stabilizer S₆ i := by
  classical
  -- six-subgroups (core)
  have count := sixSubgroups
  -- transitive
  have transY := conjugateGenerators
  let := Fintype.ofFinite Y₅
  refine ⟨count, transY, ⟨Fintype.equivFinOfCardEq
    (by simpa [Nat.card_eq_fintype_card] using count)⟩, fun b => ?_⟩
  -- kernel
  let Φ := b.permCongrHom.toMonoidHom.comp (MulAction.toPermHom S₅ Y₅)
  have act (g : S₅) (Q : Y₅) : Φ g (b Q) = b (g • Q) := by
    change b (g • b.symm (b Q)) = _
    rw [b.symm_apply_apply]
  have size : Nat.card S₅ = 120 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have inj : Function.Injective Φ := by
    let Q := b.symm 0
    let N := MulAction.stabilizer S₅ Q
    have stab : Nat.card N = 20 := by
      have idx : N.index = 6 := (MulAction.index_stabilizer_of_transitive S₅ Q).trans count
      have h := N.index_mul_card
      rw [idx, size] at h
      omega
    have le : Φ.ker ≤ N := by
      intro g hg
      change g • Q = Q
      exact b.injective ((act g Q).symm.trans (DFunLike.congr_fun (Φ.mem_ker.mp hg) (b Q)))
    have bound := Nat.card_le_card_of_injective (Subgroup.inclusion le)
      (Subgroup.inclusion_injective _)
    apply Φ.ker_eq_bot_iff.mp
    apply smallNormalFromFive (by decide)
    change 2 * Nat.card Φ.ker < 120
    omega
  -- image
  let iso := MulEquiv.ofBijective Φ.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), Φ.rangeRestrict_surjective⟩
  have card : Nat.card Φ.range = 120 := (Nat.card_congr iso.symm.toEquiv).trans size
  have idx : Φ.range.index = 6 := by
    have hi := Φ.range.index_mul_card
    rw [card, Nat.card_perm, Nat.card_fin, show (6 : ℕ).factorial = 720 by decide] at hi
    omega
  have transH : MulAction.IsPretransitive Φ.range (Fin 6) := by
    constructor
    intro i j
    obtain ⟨Q, rfl⟩ := b.surjective i
    obtain ⟨R, rfl⟩ := b.surjective j
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S₅ Q R
    exact ⟨⟨Φ g, g, rfl⟩, (act g Q).trans (congrArg b hg)⟩
  refine ⟨Φ, act, inj, card, idx, ⟨iso.symm⟩, transH, fun i => ?_⟩
  obtain ⟨j, ne⟩ := exists_ne i
  obtain ⟨h, e⟩ := MulAction.exists_smul_eq Φ.range i j
  have moved : h.val i ≠ i := fun he => ne (e.symm.trans he)
  refine ⟨⟨h, moved⟩, fun he => moved ?_⟩
  exact (show h.val ∈ MulAction.stabilizer S₆ i by rw [← he]; exact h.property)

-- Proof-route certificates. As in outerCycleTable, omit the fixed points.
open AutOfSn AutPreservingThreeCycles Arche.Lessons.Homomorphisms.Automorphisms

private theorem cosetImage {n : ℕ} (hn : 1 ≤ n) (H : Subgroup (Perm (Fin n)))
    (hi : H.index = n) :
    ∃ (α : MulAut (Perm (Fin n))) (j : Fin n),
      H.map α.toMonoidHom = MulAction.stabilizer (Perm (Fin n)) j := by
  obtain ⟨_, ⟨b⟩, ⟨α, ha, _⟩, _⟩ := faithfulCosetAction hn H hi
  exact ⟨α b, _, (ha b).2⟩

-- existence
private theorem outerFromTransitive : ∃ φ : MulAut S₆, φ ∉ innerS6 := by
  obtain ⟨_, _, ⟨b⟩, action⟩ := transitiveByFiveCycles
  obtain ⟨f, _, _, _, hi, _, ht, _⟩ := action b
  obtain ⟨α, j, hj⟩ := cosetImage (by decide) f.range hi
  refine ⟨α, ?_⟩
  rintro ⟨σ, rfl⟩
  apply pretransitiveNotPointStabilizer _ ht (σ.symm j)
  apply Subgroup.map_injective (f := (MulAut.conj σ).toMonoidHom) (MulAut.conj σ).injective
  rw [hj, conjugationMapsPointStabilizer, σ.apply_symm_apply]

-- classes
private def sizeOfType (m : Multiset ℕ) :=
  (Finset.univ.filter fun g : S₆ => g.cycleType = m).card

private theorem classCounts : ∀ row ∈ outerCycleTable, sizeOfType row.1 = row.2.2 := by
  have two := (involutionCompareCounts 6 (by decide)).1.2.1
  have three := (orderThreeCompareCounts 6 (by decide)).1.2.2.1
  intro row hr
  simp only [outerCycleTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold sizeOfType; rw [card_of_cycleType]; decide
  · exact (two 1 (by decide) (by decide)).2.trans (by decide)
  · exact (two 2 (by decide) (by decide)).2.trans (by decide)
  · exact (two 3 (by decide) (by decide)).2.trans (by decide)
  · exact (three 1 (by decide) (by decide)).2.trans (by decide)
  · exact (three 2 (by decide) (by decide)).2.trans (by decide)
  all_goals unfold sizeOfType; rw [card_of_cycleType]; decide

private theorem sameOrderRow (φ : MulAut S₆) (x : S₆) :
    (φ x).cycleType ∈ outerCycleTable.map Prod.fst ∧
    (φ x).cycleType.lcm = x.cycleType.lcm ∧ sizeOfType (φ x).cycleType = sizeOfType x.cycleType :=
  ⟨cycleTypeS6Cases _, by simpa only [lcm_cycleType] using (transportClass φ x).2.1,
    (cycleTypeClassCardMap φ x).symm⟩

-- A representative determines the image of its entire class, in both directions.
private theorem classAt (φ : MulAut S₆) (x y : S₆) :
    y.cycleType = x.cycleType ↔ (φ y).cycleType = (φ x).cycleType := by
  rw [← Conjugacy.conjugacyIffSameCycleType, ← Conjugacy.conjugacyIffSameCycleType]
  refine ⟨φ.toMonoidHom.map_isConj, fun h => ?_⟩
  have t := φ.symm.toMonoidHom.map_isConj h
  change IsConj (φ.symm (φ y)) (φ.symm (φ x)) at t
  simpa using t

-- order-two (core)
private theorem involutionImages (φ : MulAut S₆) (ho : φ ∉ innerS6) (x : S₆) :
    (x.cycleType = {2} → (φ x).cycleType = {2,2,2}) ∧
    (x.cycleType = {2,2} → (φ x).cycleType = {2,2}) ∧
    (x.cycleType = {2,2,2} → (φ x).cycleType = {2}) := by
  have a : sizeOfType {2} = 15 := classCounts ({2},{2,2,2},15) (by decide)
  have b : sizeOfType {2,2} = 45 := classCounts ({2,2},{2,2},45) (by decide)
  have c : sizeOfType {2,2,2} = 15 := classCounts ({2,2,2},{2},15) (by decide)
  have row : ∀ m ∈ outerCycleTable.map Prod.fst, m.lcm = 2 →
      m = {2} ∨ m = {2,2} ∨ m = {2,2,2} := by decide
  have first (y : S₆) (hy : y.cycleType = {2}) : (φ y).cycleType = {2,2,2} := by
    obtain ⟨hm, he, hs⟩ := sameOrderRow φ y
    rw [hy, a] at hs
    rw [hy] at he
    have candidates : (φ y).cycleType = {2} ∨ (φ y).cycleType = {2,2,2} := by
      rcases row _ hm (he.trans (by decide)) with h | h | h
      · exact Or.inl h
      · rw [h, b] at hs; exact absurd hs (by decide)
      · exact Or.inr h
    exact candidates.resolve_left fun h => ho (innerOfSwapImage φ y
      (isSwap_iff_cycleType.mpr hy) (isSwap_iff_cycleType.mpr h))
  obtain ⟨hm, he, hs⟩ := sameOrderRow φ x
  refine ⟨first x, ?_, ?_⟩
  · intro hx
    rw [hx, b] at hs
    rw [hx] at he
    rcases row _ hm (he.trans (by decide)) with h | h | h
    · rw [h, a] at hs; exact absurd hs (by decide)
    · exact h
    · rw [h, c] at hs; exact absurd hs (by decide)
  · intro hx
    rw [hx, c] at hs
    rw [hx] at he
    rcases row _ hm (he.trans (by decide)) with h | h | h
    · exact h
    · rw [h, b] at hs; exact absurd hs (by decide)
    · let t : S₆ := swap 0 1
      have ht : t.cycleType = {2} := isSwap_iff_cycleType.mp ⟨0,1,by decide,rfl⟩
      have bad := (classAt φ t x).mpr (h.trans (first t ht).symm)
      rw [hx, ht] at bad
      exact absurd bad (by decide)

-- order-three
private theorem threeImages (φ : MulAut S₆) (ho : φ ∉ innerS6) (x : S₆) :
    (x.cycleType = {3} → (φ x).cycleType = {3,3}) ∧
    (x.cycleType = {3,3} → (φ x).cycleType = {3}) := by
  let t : S₆ := List.formPerm [0,1,2]
  have ht : t.cycleType = {3} := by decide
  have row : ∀ m ∈ outerCycleTable.map Prod.fst, m.lcm = 3 →
      m = {3} ∨ m = {3,3} := by decide
  have image : (φ t).cycleType = {3,3} := by
    obtain ⟨hm, he, _⟩ := sameOrderRow φ t
    rw [ht] at he
    refine (row _ hm (he.trans (by decide))).resolve_left fun h => ho ?_
    obtain ⟨σ, hσ, _⟩ := (overlapInTwoPoints 6).2 (by decide) φ
      (fun y hy => ((classAt φ t y).mp (Eq.trans hy ht.symm)).trans h)
    exact ⟨σ, MulEquiv.ext fun y => (hσ y).symm⟩
  have iff := classAt φ t x
  rw [ht, image] at iff
  refine ⟨iff.mp, fun hx => ?_⟩
  obtain ⟨hm, he, _⟩ := sameOrderRow φ x
  rw [hx] at he
  exact (row _ hm (he.trans (by decide))).resolve_right fun h =>
    (by decide : ({3,3} : Multiset ℕ) ≠ {3}) (hx.symm.trans (iff.mpr h))

-- other-orders: uniqueness of the subgroup of index two.
private theorem alternatingImage (φ : MulAut S₆) : (alternatingGroup (Fin 6)).map φ.toMonoidHom = A₆ :=
  eq_alternatingGroup_of_index_eq_two (((alternatingGroup (Fin 6)).index_map_equiv φ).trans alternatingGroup.index_eq_two)

private theorem remainingFixed (φ : MulAut S₆) (g : S₆)
    (hg : g.cycleType ∈ ([0, {4}, {4,2}, {5}] : List (Multiset ℕ))) :
    (φ g).cycleType = g.cycleType := by
  obtain ⟨hm, he, _⟩ := sameOrderRow φ g
  by_cases single : g.cycleType = 0 ∨ g.cycleType = {5}
  · have unique : ∀ a ∈ ([0,{5}] : List (Multiset ℕ)), ∀ b ∈ outerCycleTable.map Prod.fst,
        b.lcm = a.lcm → b = a := by decide
    exact unique _ (by simpa using single) _ hm he
  have parity : g ∈ alternatingGroup (Fin 6) ↔ φ g ∈ alternatingGroup (Fin 6) := by
    constructor
    · intro h
      rw [← alternatingImage φ]
      exact Subgroup.mem_map_of_mem _ h
    · intro h
      rw [← alternatingImage φ] at h
      obtain ⟨x, hx, hxg⟩ := h
      exact φ.injective hxg ▸ hx
  simp only [mem_alternatingGroup, sign_of_cycleType,
    neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)] at parity
  have four : ∀ a ∈ ([{4},{4,2}] : List (Multiset ℕ)), ∀ b ∈ outerCycleTable.map Prod.fst,
      b.lcm = a.lcm → (Even (a.sum + a.card) ↔ Even (b.sum + b.card)) → b = a := by decide
  exact four _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; tauto) _ hm he parity

private theorem sixImages (φ : MulAut S₆) (ho : φ ∉ innerS6) (g : S₆) :
    (g.cycleType = {6} → (φ g).cycleType = {3,2}) ∧
    (g.cycleType = {3,2} → (φ g).cycleType = {6}) := by
  have row : ∀ m ∈ outerCycleTable.map Prod.fst, m.lcm = 6 → m = {6} ∨ m = {3,2} := by decide
  let t : S₆ := List.formPerm [0,1,2,3,4,5]
  have ht : t.cycleType = {6} := by decide
  have cube := (involutionImages φ ho (t ^ 3)).2.2 ((orderSixPowerTypes t).1 ht).1
  rw [map_pow] at cube
  have image : (φ t).cycleType = {3,2} := by
    obtain ⟨hm, he, _⟩ := sameOrderRow φ t
    rw [ht] at he
    exact (row _ hm (he.trans (by decide))).resolve_left fun h =>
      (by decide : ({2} : Multiset ℕ) ≠ {2,2,2})
        (cube.symm.trans ((orderSixPowerTypes _).1 h).1)
  have iff := classAt φ t g
  rw [ht, image] at iff
  refine ⟨iff.mp, fun hg => ?_⟩
  obtain ⟨hm, he, _⟩ := sameOrderRow φ g
  rw [hg] at he
  exact (row _ hm (he.trans (by decide))).resolve_right fun h =>
    (by decide : ({3,2} : Multiset ℕ) ≠ {6}) (hg.symm.trans (iff.mpr h))

private theorem tableImages (row) (hr : row ∈ outerCycleTable)
    (φ : MulAut S₆) (hφ : φ ∉ innerS6) (g : S₆) :
    g.cycleType = row.1 ↔ (φ g).cycleType = row.2.1 := by
  have forward (φ : MulAut S₆) (hφ : φ ∉ innerS6) (g : S₆) (row)
      (hr : row ∈ outerCycleTable) (hg : g.cycleType = row.1) :
      (φ g).cycleType = row.2.1 := by
    simp only [outerCycleTable, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (remainingFixed φ g (hg ▸ (by decide :
        (0 : Multiset ℕ) ∈ ([0, {4}, {4, 2}, {5}] : List (Multiset ℕ))))).trans hg
    · exact (involutionImages φ hφ g).1 hg
    · exact (involutionImages φ hφ g).2.1 hg
    · exact (involutionImages φ hφ g).2.2 hg
    · exact (threeImages φ hφ g).1 hg
    · exact (threeImages φ hφ g).2 hg
    · exact (remainingFixed φ g (hg ▸ (by decide :
        ({4} : Multiset ℕ) ∈ ([0, {4}, {4, 2}, {5}] : List (Multiset ℕ))))).trans hg
    · exact (remainingFixed φ g (hg ▸ (by decide :
        ({4, 2} : Multiset ℕ) ∈ ([0, {4}, {4, 2}, {5}] : List (Multiset ℕ))))).trans hg
    · exact (remainingFixed φ g (hg ▸ (by decide :
        ({5} : Multiset ℕ) ∈ ([0, {4}, {4, 2}, {5}] : List (Multiset ℕ))))).trans hg
    · exact (sixImages φ hφ g).1 hg
    · exact (sixImages φ hφ g).2 hg
  refine ⟨forward φ hφ g row hr, fun hg => ?_⟩
  have hrev : ∀ r ∈ outerCycleTable, (r.2.1, r.1, r.2.2) ∈ outerCycleTable := by decide
  have hi : φ.symm ∉ innerS6 := fun h => hφ (by simpa using innerS6.inv_mem h)
  simpa using forward φ.symm hi (φ g) _ (hrev row hr) hg

-- composite
private theorem compositeInner (ψ φ : MulAut S₆) (hp : ψ ∉ innerS6) (hf : φ ∉ innerS6) :
    ψ * φ ∈ innerS6 := by
  obtain ⟨σ, hσ⟩ := preservingTranspositionsIsInner 6 (ψ * φ) (fun t ht =>
    isSwap_iff_cycleType.mpr ((involutionImages ψ hp (φ t)).2.2
      ((involutionImages φ hf t).1 (isSwap_iff_cycleType.mp ht))))
  exact ⟨σ, MulEquiv.ext fun x => (hσ x).symm⟩

-- index-two: ψ ∈ Inn φ iff ψ φ⁻¹ ∈ Inn.
private theorem twoCosets :
    innerS6.index = 2 ∧ Nonempty (S₆ ≃* innerS6) ∧ Nat.card (MulAut S₆) = 1440 := by
  obtain ⟨φ, hφ⟩ := outerFromTransitive
  have hi : innerS6.index = 2 := by
    have hinv : φ⁻¹ ∉ innerS6 := fun h => hφ (innerS6.inv_mem_iff.mp h)
    refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨φ⁻¹, hinv, fun ψ => ?_⟩
    by_cases hψ : ψ ∈ innerS6
    · exact Or.inr hψ
    · exact Or.inl (compositeInner ψ φ⁻¹ hψ hinv)
  have hc : Function.Injective (MulAut.conj : S₆ →* MulAut S₆) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    have e : (MulAut.conj : S₆ →* _) = conjugationHom S₆ := by
      ext g x : 2
      rfl
    rw [e, conjugationKernel, Conjugacy.conjCentreFinByRedirecting 6 (by decide)]
  let e := MulEquiv.ofBijective ((MulAut.conj : S₆ →* MulAut S₆).rangeRestrict)
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hc, MonoidHom.rangeRestrict_surjective _⟩
  have hcard : Nat.card innerS6 = 720 := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  have htotal := innerS6.index_mul_card
  rw [hi, hcard] at htotal
  exact ⟨hi, ⟨e⟩, htotal.symm⟩

/-- grp.permutations.outer-automorphism-of-s6.proof-index-two-by-composing.
The last list gives the orders in the order of outerCycleTable. -/
theorem indexTwoByComposing :
    (∃ φ : MulAut S₆, φ ∉ innerS6) ∧
    ((∀ g : S₆, g.cycleType ∈ outerCycleTable.map Prod.fst) ∧
      ∀ row ∈ outerCycleTable,
        (Finset.univ.filter fun g : S₆ => g.cycleType = row.1).card = row.2.2 ∧
        ∀ φ : MulAut S₆, φ ∉ innerS6 → ∀ g : S₆,
          (g.cycleType = row.1 ↔ (φ g).cycleType = row.2.1)) ∧
    (∀ φ ψ : MulAut S₆, φ ∉ innerS6 → ψ ∉ innerS6 → φ * ψ ∈ innerS6) ∧
    (innerS6.index = 2 ∧ Nonempty (S₆ ≃* innerS6) ∧ Nat.card (MulAut S₆) = 1440) ∧
    innerS6.Normal ∧ Nat.card (MulAut S₆ ⧸ innerS6) = 2 ∧
    (outerCycleTable.map fun r => r.1.lcm) = [1,2,2,2,3,3,4,4,5,6,6] :=
  ⟨outerFromTransitive, ⟨cycleTypeS6Cases, fun r h => ⟨classCounts r h, tableImages r h⟩⟩,
    compositeInner, twoCosets,
    innerAutomorphismsNormal S₆, twoCosets.1, by decide⟩

-- point-stabilisers
private abbrev point {n : ℕ} (i : Fin n) := MulAction.stabilizer (Perm (Fin n)) i

private theorem pointFamily (n : ℕ) (i j : Fin n) :
    (point i).index = n ∧ ∃ g : Perm (Fin n), (point i).map (MulAut.conj g).toMonoidHom = point j :=
  ⟨pointStabilizerIndex i, swap i j, by simpa using (stabilizerIntersections n).2 (swap i j) i⟩

-- link (core)
private theorem cosetLink {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (α : MulAut (Perm (Fin n))) (j : Fin n)
    (hα : H.map α.toMonoidHom = MulAction.stabilizer (Perm (Fin n)) j) :
    (∃ i : Fin n, H = MulAction.stabilizer (Perm (Fin n)) i) ↔
      α ∈ (MulAut.conj : Perm (Fin n) →* MulAut (Perm (Fin n))).range := by
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨σ, hσ⟩ := (stabilizerIntersections n).1 α i j hα
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ.symm j, ?_⟩
    apply Subgroup.map_injective (f := (MulAut.conj σ).toMonoidHom) (MulAut.conj σ).injective
    rw [hα, conjugationMapsPointStabilizer, σ.apply_symm_apply]

private theorem linkExistence {n : ℕ} (hn : 1 ≤ n) :
    (∃ H : Subgroup (Perm (Fin n)), H.index = n ∧
      ∀ i : Fin n, H ≠ MulAction.stabilizer (Perm (Fin n)) i) ↔
    (∃ φ : MulAut (Perm (Fin n)),
      φ ∉ (MulAut.conj : Perm (Fin n) →* MulAut (Perm (Fin n))).range) := by
  constructor
  · rintro ⟨H, hH, hnP⟩
    obtain ⟨α, _, hα⟩ := cosetImage hn H hH
    refine ⟨α, fun he => ?_⟩
    obtain ⟨i, hi⟩ := (cosetLink H α _ hα).mpr he
    exact hnP i hi
  · rintro ⟨φ, hφ⟩
    let i : Fin n := ⟨0, by omega⟩
    let H := MulAction.stabilizer (Perm (Fin n)) i
    refine ⟨H.map φ.toMonoidHom, ?_, fun j h => ?_⟩
    · exact (H.index_map_equiv φ).trans (pointStabilizerIndex i)
    · exact hφ ((cosetLink H φ j h).mp ⟨i, rfl⟩)


-- not-six
private theorem ordinaryDegree {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 6)
    (H : Subgroup (Perm (Fin n))) (hH : H.index = n) : ∃ i : Fin n, H = point i := by
  obtain ⟨α, j, hj⟩ := cosetImage hn H hH
  exact (cosetLink H α j hj).mpr ((byTranspositions n hne).1 α)

private theorem ordinaryCount {n : ℕ} (hn : 1 ≤ n) (hne : n ≠ 6) :
    Nat.card {H : Subgroup (Perm (Fin n)) // H.index = n} = if n ≤ 2 then 1 else n := by
  let f (i : Fin n) : {H : Subgroup (Perm (Fin n)) // H.index = n} :=
    ⟨MulAction.stabilizer (Perm (Fin n)) i, pointStabilizerIndex i⟩
  have hs : Function.Surjective f := by
    intro H
    obtain ⟨i, hi⟩ := ordinaryDegree hn hne H.val H.property
    exact ⟨i, Subtype.ext hi.symm⟩
  split_ifs with h
  · have hb (H : {H : Subgroup (Perm (Fin n)) // H.index = n}) : H.val = ⊥ := by
      have hG : Nat.card (Perm (Fin n)) = n := by
        rw [Nat.card_perm, Nat.card_fin]
        interval_cases n <;> decide
      have hc := H.val.index_mul_card
      rw [H.property, hG] at hc
      exact Subgroup.card_eq_one.mp (Nat.mul_left_cancel (by omega : 0 < n) (hc.trans (mul_one n).symm))
    exact Nat.card_eq_one_iff_exists.mpr ⟨f ⟨0, by omega⟩, fun H =>
      Subtype.ext ((hb H).trans (hb _).symm)⟩
  · have hf : Function.Injective f := fun _ _ he =>
      pointStabilizerInjective (by omega) (congrArg Subtype.val he)
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf, hs⟩), Nat.card_fin]

-- six-new
private abbrev other (φ : MulAut S₆) (i : Fin 6) := (point i).map φ.toMonoidHom

private theorem newFamily (φ : MulAut S₆) (ho : φ ∉ innerS6) :
    (∀ i, (other φ i).index = 6) ∧ Function.Injective (other φ) ∧
    (∀ i j, other φ i ≠ point j) ∧
    ∀ g : S₆, ∀ i, (other φ i).map (MulAut.conj g).toMonoidHom = other φ (φ.symm g i) := by
  refine ⟨fun i => ((point i).index_map_equiv φ).trans (pointStabilizerIndex i),
    fun _ _ h => pointStabilizerInjective (by decide)
      (Subgroup.map_injective (f := φ.toMonoidHom) φ.injective h),
    fun i j h => ho ((cosetLink (point i) φ j h).mp ⟨i,rfl⟩), ?_⟩
  intro g i
  have comp : (MulAut.conj g).toMonoidHom.comp φ.toMonoidHom =
      φ.toMonoidHom.comp (MulAut.conj (φ.symm g)).toMonoidHom := by
    ext x
    simp [MulAut.conj_apply]
  unfold other point
  rw [Subgroup.map_map, comp, ← Subgroup.map_map, conjugationMapsPointStabilizer]

-- no-others
private theorem exhaustSix (φ : MulAut S₆) (ho : φ ∉ innerS6) (H : Subgroup S₆)
    (hi : H.index = 6) : (∃ i : Fin 6, H = point i) ∨ ∃ i, H = other φ i := by
  obtain ⟨α, j, hj⟩ := cosetImage (by decide) H hi
  by_cases ha : α ∈ innerS6
  · exact Or.inl ((cosetLink H α j hj).mpr ha)
  obtain ⟨σ, hs⟩ := indexTwoByComposing.2.2.1 α φ ha ho
  refine Or.inr ⟨σ.symm j, ?_⟩
  apply Subgroup.map_injective (f := α.toMonoidHom) α.injective
  rw [hj]
  unfold other point
  rw [Subgroup.map_map]
  change _ = (MulAction.stabilizer S₆ _).map (α * φ).toMonoidHom
  rw [← hs, conjugationMapsPointStabilizer, σ.apply_symm_apply]

private theorem twelve (φ : MulAut S₆) (ho : φ ∉ innerS6) :
    Nat.card {H : Subgroup S₆ // H.index = 6} = 12 := by
  obtain ⟨hi, inj, disj, _⟩ := newFamily φ ho
  let left (i : Fin 6) : {H : Subgroup S₆ // H.index = 6} := ⟨point i, pointStabilizerIndex i⟩
  let right (i : Fin 6) : {H : Subgroup S₆ // H.index = 6} := ⟨other φ i, hi i⟩
  have bij : Function.Bijective (Sum.elim left right) := by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (pointStabilizerInjective (by decide) (congrArg Subtype.val h))
      · exact (disj j i (congrArg Subtype.val h.symm)).elim
      · exact (disj i j (congrArg Subtype.val h)).elim
      · exact congrArg Sum.inr (inj (congrArg Subtype.val h))
    · rintro ⟨H,h⟩
      rcases exhaustSix φ ho H h with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr i,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_sum, Nat.card_fin]

-- transitive
private theorem fiveOrbit (φ : MulAut S₆) (ho : φ ∉ innerS6) (i : Fin 6) :
    MulAction.IsPretransitive (other φ i) (Fin 6) := by
  let Q := other φ i
  obtain ⟨hi, _, disj, _⟩ := newFamily φ ho
  have size (H : Subgroup S₆) (h : H.index = 6) : Nat.card H = 120 := by
    have e := H.index_mul_card
    rw [h, Nat.card_perm, Nat.card_fin] at e
    exact Nat.mul_left_cancel (by decide : 0 < 6) (e.trans (by decide))
  have moves (k : Fin 6) : ∃ g : Q, g.val k ≠ k := by
    by_contra! h
    have le : Q ≤ point k := fun x hx => h ⟨x,hx⟩
    exact disj i k (Subgroup.eq_of_le_of_card_ge le
      ((size _ (pointStabilizerIndex k)).trans (size Q (hi i)).symm).le)
  let t : S₆ := List.formPerm [0,1,2,3,4]
  have ht : t ∈ point (5 : Fin 6) := by change t 5 = 5; decide
  obtain ⟨g,hg⟩ := (pointFamily 6 5 i).2
  let y := (MulAut.conj g) t
  have hy : y ∈ point i := hg ▸ Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom ht
  let x := φ y
  have hx : x ∈ Q := Subgroup.mem_map_of_mem φ.toMonoidHom hy
  have ord : orderOf x = 5 := (φ.orderOf_eq y).trans (((MulAut.conj g).orderOf_eq t).trans
    (by rw [← lcm_cycleType, show t.cycleType = {5} by decide]; decide))
  have row : ∀ m ∈ outerCycleTable.map Prod.fst, m.lcm = 5 → m = {5} := by decide
  have shape := row _ (cycleTypeS6Cases x) (by rw [lcm_cycleType, ord])
  have cyc : x.IsCycle := card_cycleType_eq_one.mp (by rw [shape]; decide)
  have one : x.supportFinsetᶜ.card = 1 := by rw [Finset.card_compl, ← sum_cycleType, shape]; decide
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp one
  have reach (a : Fin 6) : ∃ u : Q, u.val a ∈ x.supportFinset := by
    by_cases h : a ∈ x.supportFinset
    · exact ⟨1,h⟩
    have ak : a = k := Finset.mem_singleton.mp (hk ▸ Finset.mem_compl.mpr h)
    subst a
    obtain ⟨u,hu⟩ := moves k
    exact ⟨u, by
      by_contra hb
      exact hu (Finset.mem_singleton.mp (hk ▸ Finset.mem_compl.mpr hb))⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨u,hu⟩ := reach a
  obtain ⟨v,hv⟩ := reach b
  obtain ⟨m,hm⟩ := cyc.exists_pow_eq (mem_supportFinset_iff.mp hu) (mem_supportFinset_iff.mp hv)
  refine ⟨v⁻¹ * (⟨x,hx⟩ : Q) ^ m * u, ?_⟩
  change v.val.symm ((x ^ m) (u.val a)) = b
  rw [hm, Equiv.symm_apply_apply]

-- exchange
private theorem exchangeFamilies (φ : MulAut S₆) (ho : φ ∉ innerS6)
    (ψ : MulAut S₆) (hp : ψ ∉ innerS6) :
    ∃ a b : S₆, ∀ i : Fin 6, (point i).map ψ.toMonoidHom = other φ (a i) ∧
      (other φ i).map ψ.toMonoidHom = point (b i) := by
  have prod := indexTwoByComposing.2.2.1
  obtain ⟨τ,ht⟩ := prod ψ φ⁻¹ hp (fun h => ho (innerS6.inv_mem_iff.mp h))
  obtain ⟨ρ,hr⟩ := prod ψ φ hp ho
  have eq : MulAut.conj τ * φ = ψ := by rw [ht]; group
  refine ⟨φ.symm τ, ρ, fun i => ⟨?_, ?_⟩⟩
  · rw [← (newFamily φ ho).2.2.2 τ i]
    unfold other
    rw [Subgroup.map_map]
    change _ = (point i).map (MulAut.conj τ * φ).toMonoidHom
    rw [eq]
  · unfold other point
    rw [Subgroup.map_map]
    change (MulAction.stabilizer S₆ i).map (ψ * φ).toMonoidHom = _
    rw [← hr, conjugationMapsPointStabilizer]

/-- grp.permutations.index-n-subgroups.proof-automorphism-from-the-coset-action.
The two injective families are disjoint and exhaustive. Conjugation acts on
the second by φ⁻¹(g), and the exchange uses permutations of both index sets. -/
theorem automorphismFromCosetAction :
    (∀ (n : ℕ) (i j : Fin n),
      (MulAction.stabilizer (Perm (Fin n)) i).index = n ∧
        ∃ σ : Perm (Fin n), (MulAction.stabilizer (Perm (Fin n)) i).map
          (MulAut.conj σ).toMonoidHom = MulAction.stabilizer (Perm (Fin n)) j) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((∃ H : Subgroup (Perm (Fin n)), H.index = n ∧
        ∀ i : Fin n, H ≠ MulAction.stabilizer (Perm (Fin n)) i) ↔
      (∃ φ : MulAut (Perm (Fin n)),
        φ ∉ (MulAut.conj : Perm (Fin n) →* MulAut (Perm (Fin n))).range))) ∧
    (∀ (n : ℕ) (H : Subgroup (Perm (Fin n))) (α : MulAut (Perm (Fin n))) (j : Fin n),
      H.map α.toMonoidHom = MulAction.stabilizer (Perm (Fin n)) j →
        ((∃ i : Fin n, H = MulAction.stabilizer (Perm (Fin n)) i) ↔
          α ∈ (MulAut.conj : Perm (Fin n) →* MulAut (Perm (Fin n))).range)) ∧
    (∀ n : ℕ, 1 ≤ n → n ≠ 6 →
      (∀ H : Subgroup (Perm (Fin n)), H.index = n →
        ∃ i : Fin n, H = MulAction.stabilizer (Perm (Fin n)) i) ∧
      Nat.card {H : Subgroup (Perm (Fin n)) // H.index = n} = if n ≤ 2 then 1 else n) ∧
    (∀ n : ℕ, 3 ≤ n → Function.Injective (point (n := n))) ∧
    ∃ φ : MulAut S₆, φ ∉ innerS6 ∧
      ((∀ i, (other φ i).index = 6) ∧ Function.Injective (other φ) ∧
        (∀ i j, other φ i ≠ point j) ∧
        ∀ g : S₆, ∀ i, (other φ i).map (MulAut.conj g).toMonoidHom = other φ (φ.symm g i)) ∧
      (∀ i j, ∃ g : S₆, (other φ i).map (MulAut.conj g).toMonoidHom = other φ j) ∧
      (∀ H : Subgroup S₆, H.index = 6 → (∃ i : Fin 6, H = point i) ∨ ∃ i, H = other φ i) ∧
      Nat.card {H : Subgroup S₆ // H.index = 6} = 12 ∧
      (∀ H : Subgroup S₆, H.index = 6 → Nonempty (H ≃* S₅)) ∧
      (∀ i, MulAction.IsPretransitive (other φ i) (Fin 6)) ∧
      ∀ ψ : MulAut S₆, ψ ∉ innerS6 → ∃ a b : S₆, ∀ i : Fin 6,
        (point i).map ψ.toMonoidHom = other φ (a i) ∧
        (other φ i).map ψ.toMonoidHom = point (b i) := by
  obtain ⟨φ, ho⟩ := indexTwoByComposing.1
  refine ⟨pointFamily, fun _ => linkExistence, fun _ => cosetLink,
    fun _ hn hne => ⟨ordinaryDegree hn hne, ordinaryCount hn hne⟩,
    fun _ => pointStabilizerInjective, φ, ho, newFamily φ ho, ?_,
    exhaustSix φ ho, twelve φ ho, fun H h => (faithfulCosetAction (by decide) H h).2.2.2,
    fiveOrbit φ ho, exchangeFamilies φ ho⟩
  intro i j
  exact ⟨φ (swap i j), by simpa using (newFamily φ ho).2.2.2 (φ (swap i j)) i⟩

-- restriction. The characteristic restriction has precisely this action.
private theorem restrictionAction (φ : MulAut S₆) :
    (alternatingGroup (Fin 6)).map φ.toMonoidHom = alternatingGroup (Fin 6) ∧
    ∀ a : A₆, (restrictToA6 φ a : S₆) = φ a := ⟨alternatingImage φ, fun _ => rfl⟩

-- injective: restrictToA6Injective uses g⁻¹ φ(g) in the centralizer of A₆.

-- two-classes (core). quoted result: grp.permutations.class-splitting-in-an
-- Degree six specialisation using centralizer_le_alternating_iff. The old
-- unsplit lemma assumes 7 ≤ n. Here the repeated lengths are 1 and 3.
private theorem unsplitSix (x y : A₆)
    (shape : (x : S₆).cycleType = {3} ∨ (x : S₆).cycleType = {3,3}) :
    IsConj x y ↔ (x : S₆).cycleType = (y : S₆).cycleType := by
  rw [← Conjugacy.conjugacyIffSameCycleType]
  constructor
  · exact (alternatingGroup (Fin 6)).subtype.map_isConj
  intro h
  have odd : ¬ Subgroup.centralizer {(x : S₆)} ≤ alternatingGroup (Fin 6) := by
    intro inc
    obtain ⟨_, fixed, distinct⟩ := centralizer_le_alternating_iff.mp inc
    rcases shape with hx | hx
    · simp [hx] at fixed
    · have bound := distinct 3
      simp [hx] at bound
  obtain ⟨z,hz,zo⟩ : ∃ z ∈ Subgroup.centralizer {(x : S₆)}, z ∉ alternatingGroup (Fin 6) := by
    by_contra! h
    exact odd fun z hz => h z hz
  obtain ⟨s,hs⟩ := isConj_iff.mp h
  apply isConj_iff.mpr
  by_cases even : s ∈ alternatingGroup (Fin 6)
  · exact ⟨⟨s,even⟩, Subtype.ext hs⟩
  have he : s * z ∈ alternatingGroup (Fin 6) :=
    (Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two).mpr (iff_of_false even zo)
  refine ⟨⟨s*z,he⟩, Subtype.ext ?_⟩
  change s * z * (x : S₆) * (s * z)⁻¹ = (y : S₆)
  rw [← hs, mul_assoc s z, (Subgroup.mem_centralizer_singleton_iff.mp hz).eq]
  group

private abbrev singleThree (x : A₆) := (x : S₆).cycleType = {3}
private abbrev doubleThree (x : A₆) := (x : S₆).cycleType = {3,3}

private theorem orderThreeSix (x : A₆) : orderOf x = 3 ↔ singleThree x ∨ doubleThree x := by
  rw [← Subgroup.orderOf_coe, (orderThreeCompareCounts 6 (by decide)).1.1]
  constructor
  · rintro ⟨k,hk,hfit,h⟩
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨1,by decide,by decide,h⟩
    · exact ⟨2,by decide,by decide,h⟩

private def sampleThree : A₆ := ⟨List.formPerm [0,1,2], by rw [mem_alternatingGroup]; decide⟩

private theorem secondClass {a b c d : Prop} (first : a ↔ c)
    (left : ¬ (a ∧ b)) (right : ¬ (c ∧ d)) (row : (a ∨ b) ↔ (c ∨ d)) : b ↔ d := by
  tauto

private theorem twoClasses (ψ : MulAut A₆) :
    (∀ x, (singleThree x ↔ singleThree (ψ x)) ∧ (doubleThree x ↔ doubleThree (ψ x))) ∨
    (∀ x, (singleThree x ↔ doubleThree (ψ x)) ∧ (doubleThree x ↔ singleThree (ψ x))) := by
  let t := sampleThree
  have ht : singleThree t := by change (sampleThree : S₆).cycleType = {3}; decide
  have image := transportClass ψ t
  have shape := (orderThreeSix (ψ t)).mp (image.2.1.trans ((orderThreeSix t).mpr (.inl ht)))
  have cls (x : A₆) : singleThree x ↔ (ψ t : S₆).cycleType = (ψ x : S₆).cycleType := by
    rw [← unsplitSix _ _ shape]
    change singleThree x ↔ ψ x ∈ {y | IsConj (ψ t) y}
    rw [← image.1, ψ.injective.mem_set_image, Set.mem_ofPred, unsplitSix _ _ (.inl ht), show (t : S₆).cycleType = {3} from ht]
    exact eq_comm
  have row (x : A₆) : (singleThree x ∨ doubleThree x) ↔
      (singleThree (ψ x) ∨ doubleThree (ψ x)) := by
    rw [← orderThreeSix, ← orderThreeSix, ψ.orderOf_eq]
  have excl (x : A₆) : ¬ (singleThree x ∧ doubleThree x) :=
    fun h => (by decide : ({3} : Multiset ℕ) ≠ {3,3}) (h.1.symm.trans h.2)
  rcases shape with h | h
  · left
    intro x
    have e : singleThree x ↔ singleThree (ψ x) := by
      rw [cls, show (ψ t : S₆).cycleType = {3} from h]; exact eq_comm
    have a := excl x
    have b := excl (ψ x)
    have c := row x
    exact ⟨e, secondClass e a b c⟩
  · right
    intro x
    have e : singleThree x ↔ doubleThree (ψ x) := by
      rw [cls, show (ψ t : S₆).cycleType = {3,3} from h]; exact eq_comm
    have a := excl x
    have b := excl (ψ x)
    have c := row x
    exact ⟨e, secondClass e a (fun h => b h.symm) (c.trans or_comm)⟩

-- onto
private theorem preservingCase (ψ : MulAut A₆) (h : ∀ a, singleThree a → singleThree (ψ a)) :
    ∃ σ : S₆, ψ = conjugationOnA6 σ := by
  obtain ⟨σ,hσ,_⟩ := (overlapInTwoPoints 6).1 (by decide) ψ h
  exact ⟨σ, MulEquiv.ext fun a => Subtype.ext (hσ a)⟩

private theorem ontoByComposition : Function.Surjective restrictToA6 := by
  intro ψ
  have lift (τ : MulAut A₆) (h : ∀ a, singleThree a → singleThree (τ a)) :
      ∃ s : S₆, restrictToA6 (MulAut.conj s) = τ := by
    obtain ⟨s,hs⟩ := preservingCase τ h
    exact ⟨s, (DFunLike.congr_fun conjugationOnA6IsRestriction s).trans hs.symm⟩
  rcases twoClasses ψ with keep | exchange
  · obtain ⟨s,hs⟩ := lift ψ (fun a => (keep a).1.mp)
    exact ⟨MulAut.conj s,hs⟩
  obtain ⟨φ,ho⟩ := indexTwoByComposing.1
  obtain ⟨s,hs⟩ := lift (ψ * restrictToA6 φ) (fun a ha =>
    (exchange (restrictToA6 φ a)).2.mp (by
      unfold doubleThree
      rw [(restrictionAction φ).2]
      exact (threeImages φ ho a).1 ha))
  exact ⟨MulAut.conj s * φ⁻¹, by rw [map_mul, map_inv, hs, mul_inv_cancel_right]⟩

-- orders
private theorem restrictionOrders :
    Nat.card (MulAut A₆) = 1440 ∧
    Function.Injective conjugationOnA6 ∧ Nat.card ↥conjugationOnA6.range = 720 ∧
    conjugationOnA6.range.index = 2 ∧
    (conjugationOnA6.comp (alternatingGroup (Fin 6)).subtype).range =
      (MulAut.conj : A₆ →* MulAut A₆).range ∧
    (MulAut.conj : A₆ →* MulAut A₆).range.index = 4 := by
  have bij : Function.Bijective restrictToA6 := ⟨restrictToA6Injective, ontoByComposition⟩
  have data := indexTwoByComposing.2.2.2.1
  have total : Nat.card (MulAut A₆) = 1440 :=
    (Nat.card_congr (Equiv.ofBijective _ bij)).symm.trans data.2.2
  have image : innerS6.map restrictToA6 = conjugationOnA6.range := by
    unfold innerS6
    rw [MonoidHom.map_range, conjugationOnA6IsRestriction]
  have idx : conjugationOnA6.range.index = 2 := by
    rw [← image, Subgroup.index_map_of_bijective bij, data.1]
  have size : Nat.card ↥conjugationOnA6.range = 720 := by
    have h := conjugationOnA6.range.index_mul_card
    rw [idx, total] at h
    omega
  have inj : Function.Injective conjugationOnA6 := by
    apply MonoidHom.rangeRestrict_injective_iff.mp
    apply ((Nat.bijective_iff_surjective_and_card _).mpr
      ⟨MonoidHom.rangeRestrict_surjective _, ?_⟩).injective
    rw [size, Nat.card_perm, Nat.card_fin]
    decide
  have even : conjugationOnA6.comp (alternatingGroup (Fin 6)).subtype =
      (MulAut.conj : A₆ →* MulAut A₆) := MonoidHom.ext fun _ => MulAut.conjNormal_val
  have inner : (alternatingGroup (Fin 6)).map conjugationOnA6 =
      (MulAut.conj : A₆ →* MulAut A₆).range := by
    rw [← even, ← MonoidHom.map_range, Subgroup.range_subtype]
  have rel := Subgroup.relIndex_map_map_of_injective (alternatingGroup (Fin 6)) ⊤ inj
  rw [inner, Subgroup.map_top, Subgroup.relIndex_top_right, alternatingGroup.index_eq_two] at rel
  have inc : (MulAut.conj : A₆ →* MulAut A₆).range ≤ conjugationOnA6.range := by
    rw [← inner]
    exact Subgroup.map_le_range _ _
  have tower := ((Statements.IndexMultiplicative.indexMultiplicative _ _ inc).2.2.1
    inferInstance).2.2.2
  rw [idx, rel] at tower
  exact ⟨total, inj, size, idx, congrArg MonoidHom.range even, tower⟩

-- outside
private theorem outsideByClasses (ψ : MulAut A₆) :
    (ψ ∉ conjugationOnA6.range ↔
      ∃ a : A₆, (a : S₆).cycleType = {3} ∧ (ψ a : S₆).cycleType = {3, 3}) ∧
    (ψ ∉ conjugationOnA6.range → ∀ a : A₆,
      ((a : S₆).cycleType = {3} ↔ (ψ a : S₆).cycleType = {3, 3}) ∧
      ((a : S₆).cycleType = {3, 3} ↔ (ψ a : S₆).cycleType = {3})) := by
  have exchange (h : ψ ∉ conjugationOnA6.range) :
      ∀ a, (singleThree a ↔ doubleThree (ψ a)) ∧ (doubleThree a ↔ singleThree (ψ a)) := by
    refine (twoClasses ψ).resolve_left fun keep => h ?_
    obtain ⟨s,hs⟩ := preservingCase ψ (fun a => (keep a).1.mp)
    exact ⟨s,hs.symm⟩
  refine ⟨⟨fun h => ?_, ?_⟩, exchange⟩
  · let a : A₆ := ⟨List.formPerm [0, 1, 2], by rw [mem_alternatingGroup]; decide⟩
    have ha : (a : S₆).cycleType = {3} := by decide
    exact ⟨a, ha, (exchange h a).1.mp ha⟩
  · rintro ⟨a, ha, hψa⟩ ⟨s, hs⟩
    rw [← hs] at hψa
    change (s * (a : S₆) * s⁻¹).cycleType = {3, 3} at hψa
    rw [cycleType_conj, ha] at hψa
    exact (by decide : ({3} : Multiset ℕ) ≠ {3, 3}) hψa

private theorem classSizesInSix :
    Nat.card {a : A₆ // (a : S₆).cycleType = {3}} = 40 ∧
    Nat.card {a : A₆ // (a : S₆).cycleType = {3, 3}} = 40 := by
  have count (m : Multiset ℕ) (hm : m = {3} ∨ m = {3, 3})
      (hc : (Finset.univ.filter fun g : S₆ => g.cycleType = m).card = 40) :
      Nat.card {a : A₆ // (a : S₆).cycleType = m} = 40 := by
    let T := Finset.univ.filter fun g : S₆ => g.cycleType = m
    let e : {a : A₆ // (a : S₆).cycleType = m} ≃ T :=
      { toFun := fun a => ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩⟩
        invFun := fun g => ⟨⟨g, by
          have hg := (Finset.mem_filter.mp g.property).2
          rw [mem_alternatingGroup, sign_of_cycleType, hg]
          rcases hm with rfl | rfl <;> decide⟩, (Finset.mem_filter.mp g.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hc
  exact ⟨count {3} (Or.inl rfl) (classCounts ({3}, {3, 3}, 40) (by decide)),
    count {3, 3} (Or.inr rfl) (classCounts ({3, 3}, {3}, 40) (by decide))⟩

/-- grp.permutations.aut-of-a6.proof-restrict-the-automorphisms-of-s6. -/
theorem restrictTheAutomorphismsOfS6 :
    (∀ φ : MulAut S₆, (alternatingGroup (Fin 6)).map φ.toMonoidHom = alternatingGroup (Fin 6) ∧
      ∀ a : A₆, (restrictToA6 φ a : S₆) = φ a) ∧
    Function.Bijective restrictToA6 ∧ Nat.card (MulAut A₆) = 1440 ∧
    restrictToA6.comp (MulAut.conj : S₆ →* MulAut S₆) = conjugationOnA6 ∧
    (Function.Injective conjugationOnA6 ∧
      Nat.card ↥conjugationOnA6.range = 720 ∧ conjugationOnA6.range.index = 2 ∧
      (conjugationOnA6.comp (alternatingGroup (Fin 6)).subtype).range = (MulAut.conj : A₆ →* MulAut A₆).range ∧
      (MulAut.conj : A₆ →* MulAut A₆).range.index = 4) ∧
    ¬ Function.Surjective conjugationOnA6 ∧
    (MulAut.conj : A₆ →* MulAut A₆).range.Normal ∧
    Nat.card (MulAut A₆ ⧸ (MulAut.conj : A₆ →* MulAut A₆).range) = 4 ∧
    (∀ ψ : MulAut A₆,
      (ψ ∉ conjugationOnA6.range ↔
        ∃ a : A₆, (a : S₆).cycleType = {3} ∧ (ψ a : S₆).cycleType = {3, 3}) ∧
      (ψ ∉ conjugationOnA6.range → ∀ a : A₆,
        ((a : S₆).cycleType = {3} ↔ (ψ a : S₆).cycleType = {3, 3}) ∧
        ((a : S₆).cycleType = {3, 3} ↔ (ψ a : S₆).cycleType = {3}))) ∧
    Nat.card {a : A₆ // (a : S₆).cycleType = {3}} = 40 ∧
    Nat.card {a : A₆ // (a : S₆).cycleType = {3, 3}} = 40 :=
  ⟨restrictionAction, ⟨restrictToA6Injective, ontoByComposition⟩, restrictionOrders.1,
    conjugationOnA6IsRestriction, restrictionOrders.2,
    (fun hs => by
      have hi := restrictionOrders.2.2.2.1
      rw [MonoidHom.range_eq_top.mpr hs, Subgroup.index_top] at hi
      exact (by decide : (1 : ℕ) ≠ 2) hi),
    innerAutomorphismsNormal A₆, restrictionOrders.2.2.2.2.2,
    outsideByClasses, classSizesInSix⟩

end Arche.Lessons.Permutations.AutOfS6
