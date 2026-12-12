import Mathlib

namespace Arche.Lessons.Permutations.AutOfS6

open Equiv

/-- grp.permutations.automorphisms-preserving-point-stabilisers, part 2. -/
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

/-- grp.permutations.automorphisms-preserving-point-stabilisers, part 1.
After identifying the point stabilizers with the points, use equivariance under
conjugation directly, in place of reconstructing transpositions by intersections. -/
theorem preservingPointStabilizerIsInner {n : ℕ} (φ : MulAut (Perm (Fin n)))
    (i j : Fin n)
    (hij : (MulAction.stabilizer (Perm (Fin n)) i).map φ.toMonoidHom =
      MulAction.stabilizer (Perm (Fin n)) j) :
    ∃ σ : Perm (Fin n), φ = MulAut.conj σ := by
  classical
  by_cases hn : 3 ≤ n
  · let P (a : Fin n) := MulAction.stabilizer (Perm (Fin n)) a
    have hP : Function.Injective P := by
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
      rw [hab] at hs
      change swap b c b = b at hs
      exact hbc (by simpa using hs.symm)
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
    choose f hf using hex
    have hfinj : Function.Injective f := by
      intro a b h
      apply hP
      apply (Subgroup.map_injective (f := φ.toMonoidHom) φ.injective)
      rw [hf, hf, h]
    let σ : Perm (Fin n) := Equiv.ofBijective f
      ⟨hfinj, Finite.surjective_of_injective hfinj⟩
    refine ⟨σ, ?_⟩
    apply MulEquiv.ext
    intro g
    apply Equiv.ext
    intro x
    have he (a : Fin n) : σ (g a) = φ g (σ a) :=
      hP ((hf (g a)).symm.trans (transport g a (f a) (hf a)))
    change φ g x = σ (g (σ.symm x))
    rw [he, σ.apply_symm_apply]
  · have hip := i.isLt
    have hn' : n = 1 ∨ n = 2 := by omega
    obtain (rfl | rfl) := hn'
    · have hsmall : ∀ g : Perm (Fin 1), g = 1 := by decide
      exact ⟨1, by ext g; rw [hsmall g, map_one, map_one]⟩
    · have hsmall : ∀ g : Perm (Fin 2), g = 1 ∨ g = swap 0 1 := by decide
      have hs : (swap (0 : Fin 2) 1 : Perm (Fin 2)) ≠ 1 := by decide
      refine ⟨1, ?_⟩
      apply MulEquiv.ext
      intro g
      obtain (rfl | rfl) := hsmall g
      · simp
      · obtain (he | he) := hsmall (φ (swap 0 1))
        · exact (hs (φ.injective (he.trans (map_one φ).symm))).elim
        · simpa using he

/-- grp.permutations.automorphisms-preserving-point-stabilisers, both directions. -/
theorem pointStabilizerAutomorphisms (n : ℕ) :
    (∀ (φ : MulAut (Perm (Fin n))) (i j : Fin n),
      (MulAction.stabilizer (Perm (Fin n)) i).map φ.toMonoidHom =
        MulAction.stabilizer (Perm (Fin n)) j →
      ∃ σ : Perm (Fin n), φ = MulAut.conj σ) ∧
    (∀ (σ : Perm (Fin n)) (i : Fin n),
      (MulAction.stabilizer (Perm (Fin n)) i).map (MulAut.conj σ).toMonoidHom =
        MulAction.stabilizer (Perm (Fin n)) (σ i)) :=
  ⟨preservingPointStabilizerIsInner, conjugationMapsPointStabilizer⟩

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
  classical
  let G := Perm (Fin n)
  let f := MulAction.toPermHom G (G ⧸ H)
  have hinj : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply actionKernelEqBot hn f H
    · exact H.normalCore_eq_ker ▸ H.normalCore_le
    · omega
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

end Arche.Lessons.Permutations.AutOfS6
