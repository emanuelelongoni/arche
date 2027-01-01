import Mathlib

/-! Certificate of `x.grp.pgroups.normalisers-grow.08.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.FixedCosetsInS4

namespace Ex10

abbrev S4 := Equiv.Perm (Fin 4)

/-- The subgroup of permutations of `Fin 4` fixing `3` (representing the point `4`). -/
def K : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)

abbrev X := S4 ⧸ K

/-- The coset `K` itself, i.e. `1 • K`. -/
def q0 : X := QuotientGroup.mk (1 : S4)

/-- The number of left cosets of `K` fixed by every element of `K`. -/
noncomputable def fixedCount : ℕ := Nat.card (MulAction.fixedPoints K X)

lemma mem_K_iff (σ : S4) : σ ∈ K ↔ σ 3 = 3 := by
  rw [K, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]

lemma eval_welldef {a b : S4} (h : QuotientGroup.leftRel K a b) : a 3 = b 3 := by
  rw [QuotientGroup.leftRel_apply] at h
  have hfix : (a⁻¹ * b) 3 = 3 := (mem_K_iff _).1 h
  have h2 : a ((a⁻¹ * b) 3) = a 3 := by rw [hfix]
  simpa [Equiv.Perm.mul_apply] using h2.symm

/-- Evaluation at the fixed point `3` identifies the cosets `S4 ⧸ K` with `Fin 4`. -/
def evalMap : X → Fin 4 :=
  Quotient.lift (fun a : S4 => a 3) fun _ _ h => eval_welldef h

@[simp] lemma evalMap_mk (a : S4) : evalMap (QuotientGroup.mk a) = a 3 := rfl

lemma evalMap_eq_iff (a b : S4) :
    (QuotientGroup.mk a : X) = QuotientGroup.mk b ↔ a 3 = b 3 := by
  constructor
  · intro h
    have := congrArg evalMap h
    simpa using this
  · intro h
    rw [QuotientGroup.eq, mem_K_iff]
    rw [Equiv.Perm.mul_apply, ← h]
    simp

noncomputable def evalEquiv : X ≃ Fin 4 where
  toFun := evalMap
  invFun j := QuotientGroup.mk (Equiv.swap (3 : Fin 4) j)
  left_inv q := by
    refine QuotientGroup.induction_on q ?_
    intro a
    rw [evalMap_eq_iff]
    simp [Equiv.swap_apply_left]
  right_inv j := by
    simp [Equiv.swap_apply_left]

lemma natCard_X : Nat.card X = 4 := by
  rw [Nat.card_congr evalEquiv, Nat.card_fin]

lemma smul_mk (k : K) (a : S4) :
    k • (QuotientGroup.mk a : X) = QuotientGroup.mk ((k : S4) * a) := by
  rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul]

lemma q0_fixed : ∀ k : K, k • q0 = q0 := by
  intro k
  rw [q0, smul_mk, mul_one]
  exact (evalMap_eq_iff _ _).2 (by
    simpa using (mem_K_iff (k : S4)).1 k.property)

lemma q0_mem_fixed : q0 ∈ MulAction.fixedPoints K X := q0_fixed

lemma fixed_of_mem_K_eq_three (j : Fin 4)
    (h : ∀ σ : S4, σ ∈ K → σ j = j) : j = 3 := by
  by_contra hj
  let l : Fin 4 := if j = 0 then 1 else 0
  have hl_j : l ≠ j := by
    unfold l
    split_ifs with h0
    · subst h0; decide
    · intro hlj; exact h0 hlj.symm
  have hl3 : l ≠ 3 := by
    unfold l
    split_ifs <;> decide
  have hσ : Equiv.swap j l ∈ K := by
    rw [mem_K_iff]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (Ne.symm hl3)
  have := h (Equiv.swap j l) hσ
  rw [Equiv.swap_apply_left] at this
  exact hl_j this

lemma fixedPoints_eq_singleton : MulAction.fixedPoints K X = {q0} := by
  ext q
  constructor
  · intro hq
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have hfix : a 3 = 3 := by
      apply fixed_of_mem_K_eq_three
      intro σ hσ
      have hσfix : (⟨σ, hσ⟩ : K) • (QuotientGroup.mk a : X) =
          QuotientGroup.mk a := MulAction.mem_fixedPoints.1 hq ⟨σ, hσ⟩
      rw [smul_mk] at hσfix
      have he := (evalMap_eq_iff (σ * a) a).1 hσfix
      simpa [Equiv.Perm.mul_apply] using he
    have : (QuotientGroup.mk a : X) = q0 := by
      rw [q0]
      exact (evalMap_eq_iff a 1).2 (by simpa using hfix)
    exact Set.mem_singleton_iff.2 this
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    rw [hq]
    exact q0_mem_fixed

lemma fixedCount_eq_one : fixedCount = 1 := by
  rw [fixedCount, fixedPoints_eq_singleton]
  simp

/-- The fixed-point congruence modulo `p` for groups of order a power of the prime `p`. -/
def FixedPointCongruence : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (G : Type*) [Group G] [Finite G] (α : Type*) [MulAction G α] [Finite α],
      (∃ n : ℕ, Nat.card G = p ^ n) →
        Nat.card α ≡ Nat.card (MulAction.fixedPoints G α) [MOD p]

/-- The valid inference in step (6): at least two fixed cosets force a nontrivial normaliser. -/
def Step6Implication : Prop :=
  ∀ H : Subgroup S4,
    2 ≤ Nat.card (MulAction.fixedPoints H (S4 ⧸ H)) →
      (∃ a : S4, a ∉ H ∧ a ∈ Subgroup.normalizer (H : Set S4)) ∧
        H < Subgroup.normalizer (H : Set S4)

/-- The orbit decomposition claimed in the solution. -/
def OrbitDecomposition : Prop :=
  ∃ q1 : X,
    q1 ≠ q0 ∧
      MulAction.orbit K q0 = {q0} ∧
      MulAction.orbit K q1 = {q : X | q ≠ q0} ∧
      Nat.card (MulAction.orbit K q1) = 3 ∧
      (∀ q : X, q ∈ MulAction.orbit K q0 ∨ q ∈ MulAction.orbit K q1) ∧
      Disjoint (MulAction.orbit K q0) (MulAction.orbit K q1) ∧
      Nat.card (MulAction.orbitRel.Quotient K X) = 2

lemma fixedPointCongruence : FixedPointCongruence := by
  intro p hp G _ _ α _ _ h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := h
  exact (IsPGroup.of_card hn).card_modEq_card_fixedPoints α

/-- Corollary of the fixed-point congruence: a `p`-group acting on a set of cardinality
 divisible by `p` with a fixed point has strictly more than one fixed point. -/
def PgroupFixedPointCorollary : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (G : Type*) [Group G] [Finite G] (α : Type*) [MulAction G α] [Finite α],
      (∃ n : ℕ, Nat.card G = p ^ n) → p ∣ Nat.card α →
        (MulAction.fixedPoints G α).Nonempty →
          1 < Nat.card (MulAction.fixedPoints G α)

lemma pgroupFixedPointCorollary : PgroupFixedPointCorollary := by
  intro p hp G _ _ α _ _ hG hdvd hfix
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := hfix
  have : Nonempty (MulAction.fixedPoints G α) := ⟨⟨x, hx⟩⟩
  have : Finite (MulAction.fixedPoints G α) := inferInstance
  obtain ⟨n, hn⟩ := hG
  have hcongr := (IsPGroup.of_card (p := p) hn).card_modEq_card_fixedPoints α
  have hF : Nat.card (MulAction.fixedPoints G α) ≡ Nat.card α [MOD p] := hcongr.symm
  have hdvdF : p ∣ Nat.card (MulAction.fixedPoints G α) :=
    Nat.modEq_zero_iff_dvd.1 (hF.trans (Nat.modEq_zero_iff_dvd.2 hdvd))
  have hle := Nat.le_of_dvd Nat.card_pos hdvdF
  have h2 := hp.two_le
  omega

def fin3EquivSubtype : Fin 3 ≃ {x : Fin 4 // x ≠ 3} where
  toFun i := ⟨⟨i.val, by omega⟩, by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega⟩
  invFun x := ⟨x.1.val, by
    have hlt : x.1.val < 4 := x.1.isLt
    have hne : x.1.val ≠ 3 := fun h => x.2 (Fin.ext h)
    omega⟩
  left_inv i := by apply Fin.ext; rfl
  right_inv x := by apply Subtype.ext; apply Fin.ext; rfl

lemma K_preserves_ne_three (k : K) (x : Fin 4) : (k : S4) x ≠ 3 ↔ x ≠ 3 := by
  constructor
  · intro h hx
    apply h
    rw [hx]
    exact (mem_K_iff (k : S4)).1 k.property
  · intro h hx
    exact h ((k : S4).injective (by
      rw [hx, (mem_K_iff (k : S4)).1 k.property]))

def KsubPerm (k : K) : Equiv.Perm {x : Fin 4 // x ≠ 3} :=
  (k : S4).subtypePerm (p := fun x : Fin 4 => x ≠ 3) (K_preserves_ne_three k)

def KtoPermSubtype : K →* Equiv.Perm {x : Fin 4 // x ≠ 3} where
  toFun := KsubPerm
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    apply Subtype.ext
    rfl
  map_mul' := by
    intro a b
    apply Equiv.Perm.ext
    intro x
    apply Subtype.ext
    rfl

noncomputable def KEquivPermSubtype :
    K ≃* Equiv.Perm {x : Fin 4 // x ≠ 3} where
  toFun := KtoPermSubtype
  invFun f := ⟨Equiv.Perm.ofSubtype f, by
    rw [mem_K_iff]
    exact Equiv.Perm.ofSubtype_apply_of_not_mem f (by decide : ¬ ((3 : Fin 4) ≠ 3))⟩
  left_inv k := by
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype_subtypePerm (K_preserves_ne_three k) (by
      intro x hx h3
      apply hx
      rw [h3]
      exact (mem_K_iff (k : S4)).1 k.property)
  right_inv f := by
    apply Equiv.Perm.ext
    intro x
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype_apply_coe f x
  map_mul' := KtoPermSubtype.map_mul

noncomputable def KEquivPermFin3 : K ≃* Equiv.Perm (Fin 3) :=
  KEquivPermSubtype.trans fin3EquivSubtype.permCongrHom.symm

lemma natCard_K : Nat.card K = 6 := by
  rw [Nat.card_congr KEquivPermFin3.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  norm_num

lemma index_K : K.index = 4 := by
  simpa [Subgroup.index, X] using natCard_X

lemma not_card_K_pow_two : ¬ ∃ n : ℕ, Nat.card K = 2 ^ n := by
  rintro ⟨n, hn⟩
  rw [natCard_K] at hn
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hnlt : n < 6 := by omega
  interval_cases n <;> norm_num at hn

lemma four_mod_two_imp (n : ℕ) (h : n ≡ 4 [MOD 2]) (h1 : 1 ≤ n) :
    Even n ∧ 2 ≤ n := by
  have hev : Even n := by
    rw [Nat.even_iff]
    simpa [Nat.ModEq] using h
  refine ⟨hev, ?_⟩
  obtain ⟨k, rfl⟩ := hev
  omega

lemma fixed_coset_iff_mem_normalizer {H : Subgroup S4} (a : S4) :
    (QuotientGroup.mk a : S4 ⧸ H) ∈ MulAction.fixedPoints H (S4 ⧸ H) ↔
      a ∈ Subgroup.normalizer (H : Set S4) :=
  Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer

lemma mk_eq_one_iff {H : Subgroup S4} (a : S4) :
    (QuotientGroup.mk a : S4 ⧸ H) = QuotientGroup.mk (1 : S4) ↔ a ∈ H := by
  rw [QuotientGroup.eq]
  simp [H.inv_mem_iff]

lemma step6_implication : Step6Implication := by
  classical
  intro H hcard
  rw [Nat.card_eq_fintype_card] at hcard
  have hgt : 1 < Fintype.card (MulAction.fixedPoints H (S4 ⧸ H)) := by omega
  have hq0mem : (QuotientGroup.mk (1 : S4) : S4 ⧸ H) ∈
      MulAction.fixedPoints H (S4 ⧸ H) := by
    rw [fixed_coset_iff_mem_normalizer]
    exact Subgroup.one_mem _
  obtain ⟨⟨x, hx⟩, hxne⟩ := Fintype.exists_ne_of_one_lt_card hgt
    ⟨(QuotientGroup.mk (1 : S4) : S4 ⧸ H), hq0mem⟩
  have hxq0 : x ≠ (QuotientGroup.mk (1 : S4) : S4 ⧸ H) := by
    intro h
    exact hxne (Subtype.ext h)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  have haN : a ∈ Subgroup.normalizer (H : Set S4) :=
    (fixed_coset_iff_mem_normalizer a).1 hx
  have haH : a ∉ H := by
    intro ha
    exact hxq0 ((mk_eq_one_iff a).2 ha)
  refine ⟨⟨a, haH, haN⟩, ?_⟩
  refine lt_of_le_of_ne Subgroup.le_normalizer ?_
  intro heq
  apply haH
  rw [← heq] at haN
  exact haN

lemma normalizer_K_eq : Subgroup.normalizer (K : Set S4) = K := by
  apply le_antisymm
  · intro a ha
    rw [mem_K_iff]
    apply fixed_of_mem_K_eq_three (a 3)
    intro σ hσ
    have ha' : a⁻¹ ∈ Subgroup.normalizer (K : Set S4) := inv_mem ha
    have hσ' : a⁻¹ * σ * a ∈ K := by
      simpa using (Subgroup.mem_normalizer_iff.mp ha' σ).mp hσ
    have hfix := (mem_K_iff (a⁻¹ * σ * a)).mp hσ'
    calc σ (a 3) = a ((a⁻¹ * σ * a) 3) := by simp [Equiv.Perm.mul_apply]
      _ = a 3 := by rw [hfix]
  · intro a ha
    exact Subgroup.le_normalizer ha

lemma not_exists_normalizer_outside :
    ¬ ∃ a : S4, a ∉ K ∧ a ∈ Subgroup.normalizer (K : Set S4) := by
  rintro ⟨a, haK, haN⟩
  rw [normalizer_K_eq] at haN
  exact haK haN

lemma not_strict_normalizer : ¬ K < Subgroup.normalizer (K : Set S4) := by
  rw [normalizer_K_eq]
  exact lt_irrefl K

lemma fixedCount_not_modEq_X : ¬ (fixedCount ≡ Nat.card X [MOD 2]) := by
  rw [fixedCount_eq_one, natCard_X]
  decide

lemma fixedCount_not_modEq_four : ¬ (fixedCount ≡ 4 [MOD 2]) := by
  rw [fixedCount_eq_one]
  decide

lemma fixedCount_not_even : ¬ Even fixedCount := by
  rw [fixedCount_eq_one]
  norm_num

lemma not_even_and_two : ¬ (Even fixedCount ∧ 2 ≤ fixedCount) := by
  rw [fixedCount_eq_one]
  norm_num

def q1 : X := QuotientGroup.mk (Equiv.swap (3 : Fin 4) 0)

lemma q1_ne_q0 : q1 ≠ q0 := by
  intro h
  have := congrArg evalMap h
  simp [q1, q0, evalMap, Equiv.swap_apply_left] at this

lemma orbit_q0 : MulAction.orbit K q0 = {q0} := by
  ext q
  constructor
  · intro hq
    obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.1 hq
    simpa using q0_fixed k
  · intro hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact MulAction.mem_orbit_self q0

lemma orbit_q1 : MulAction.orbit K q1 = {q : X | q ≠ q0} := by
  ext q
  constructor
  · intro hq
    obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.1 hq
    intro h
    have he := congrArg evalMap h
    rw [q0] at he
    simp at he
    have hk3 : (k : S4) 3 = 3 := (mem_K_iff (k : S4)).1 k.property
    have h03 : (0 : Fin 4) = 3 := (k : S4).injective (he.trans hk3.symm)
    exact absurd h03 (by decide)
  · intro hq
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have hne : a 3 ≠ 3 := by
      intro h3
      apply hq
      rw [q0]
      exact (evalMap_eq_iff a 1).2 (by simpa using h3)
    let k : K := ⟨Equiv.swap (0 : Fin 4) (a 3), by
      rw [mem_K_iff]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hne)⟩
    refine MulAction.mem_orbit_iff.2 ⟨k, ?_⟩
    rw [q1, smul_mk]
    apply (evalMap_eq_iff _ _).2
    simp [k, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

lemma evalEquiv_q0 : evalEquiv q0 = (3 : Fin 4) := by
  simp [evalEquiv, q0, evalMap]

noncomputable def nonq0Equiv : {q : X // q ≠ q0} ≃ {j : Fin 4 // j ≠ 3} where
  toFun q := ⟨evalEquiv q.1, fun hj =>
    q.2 (evalEquiv.injective (by rw [hj, evalEquiv_q0]))⟩
  invFun j := ⟨evalEquiv.symm j.1, by
    intro hq
    apply j.2
    have := congrArg evalEquiv hq
    simpa [evalEquiv_q0] using this⟩
  left_inv q := by apply Subtype.ext; simp
  right_inv j := by apply Subtype.ext; simp

lemma orbit_q1_card : Nat.card (MulAction.orbit K q1) = 3 := by
  rw [orbit_q1]
  calc Nat.card {q : X | q ≠ q0} = Nat.card {j : Fin 4 // j ≠ 3} :=
        Nat.card_congr nonq0Equiv
    _ = Nat.card (Fin 3) := (Nat.card_congr fin3EquivSubtype).symm
    _ = 3 := Nat.card_fin 3

noncomputable def orbitClassFun : X → Fin 2 := by
  classical
  exact fun q => if q = q0 then 0 else 1

lemma orbitClassFun_eq {a b : X} (h : MulAction.orbitRel K X a b) :
    orbitClassFun a = orbitClassFun b := by
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.1 h
  by_cases hb : b = q0
  · subst hb
    have hk : k • q0 = q0 := q0_fixed k
    simp [orbitClassFun, hk]
  · have hkb : k • b ≠ q0 := by
      intro hk
      apply hb
      have h1 : k⁻¹ • (k • b) = k⁻¹ • q0 := by rw [hk]
      rw [inv_smul_smul] at h1
      exact h1.trans (q0_fixed k⁻¹)
    simp [orbitClassFun, hb, hkb]

noncomputable def orbitClass : MulAction.orbitRel.Quotient K X → Fin 2 :=
  Quotient.lift orbitClassFun fun _ _ h => orbitClassFun_eq h

noncomputable def orbitFinFun : Fin 2 → MulAction.orbitRel.Quotient K X :=
  fun i => if i = 0 then Quotient.mk'' q0 else Quotient.mk'' q1

noncomputable def orbitQuotEquivFin2 :
    MulAction.orbitRel.Quotient K X ≃ Fin 2 where
  toFun := orbitClass
  invFun := orbitFinFun
  left_inv c := by
    refine Quotient.inductionOn c ?_
    intro q
    by_cases hq : q = q0
    · subst hq
      simp [orbitClass, orbitClassFun, orbitFinFun]
    · have hmem : q ∈ MulAction.orbit K q1 := by
        rw [orbit_q1]; exact hq
      have hqe : (Quotient.mk'' q : MulAction.orbitRel.Quotient K X) = Quotient.mk'' q1 :=
        Quotient.sound hmem
      simp [orbitClass, orbitClassFun, orbitFinFun, hq, hqe]
  right_inv i := by
    fin_cases i
    · simp [orbitClass, orbitClassFun, orbitFinFun]
    · simp [orbitClass, orbitClassFun, orbitFinFun, q1_ne_q0]

lemma natCard_orbitQuot : Nat.card (MulAction.orbitRel.Quotient K X) = 2 := by
  rw [Nat.card_congr orbitQuotEquivFin2, Nat.card_fin]

lemma orbit_decomposition : OrbitDecomposition := by
  refine ⟨q1, q1_ne_q0, orbit_q0, orbit_q1, orbit_q1_card, ?_, ?_, natCard_orbitQuot⟩
  · intro q
    by_cases hq : q = q0
    · left
      rw [orbit_q0, Set.mem_singleton_iff]
      exact hq
    · right
      rw [orbit_q1]
      exact hq
  · rw [orbit_q0, orbit_q1, Set.disjoint_left]
    intro x hx hy
    rw [Set.mem_singleton_iff] at hx
    exact hy hx

end Ex10

open Ex10

theorem main :
    -- K is the subgroup of permutations fixing 3 (=4), is isomorphic to S_3,
    -- has order 6 and index 4, and X has four left cosets.
    (∀ σ : S4, σ ∈ K ↔ σ 3 = 3) ∧
    Nonempty (K ≃* Equiv.Perm (Fin 3)) ∧
    Nat.card K = 6 ∧
    K.index = 4 ∧
    Nat.card X = 4 ∧
    -- (1) K acts on X by left multiplication.
    (∀ (k : K) (a : S4),
      k • (QuotientGroup.mk a : X) = QuotientGroup.mk ((k : S4) * a)) ∧
    -- (2) the coset K is fixed by every element of K.
    (∀ k : K, k • q0 = q0) ∧
    q0 ∈ MulAction.fixedPoints K X ∧
    -- Only one coset is fixed: the fixed set is {K} and has cardinality 1.
    fixedCount = 1 ∧
    MulAction.fixedPoints K X = {q0} ∧
    -- (3) is false, and K has order 6, not a power of 2.
    ¬ (fixedCount ≡ Nat.card X [MOD 2]) ∧
    ¬ (fixedCount ≡ 4 [MOD 2]) ∧
    ¬ Even fixedCount ∧
    FixedPointCongruence ∧
    PgroupFixedPointCorollary ∧
    ¬ (∃ n : ℕ, Nat.card K = 2 ^ n) ∧
    -- (4) is a valid implication, but its conclusion is false here.
    (∀ n : ℕ, n ≡ 4 [MOD 2] → 1 ≤ n → Even n ∧ 2 ≤ n) ∧
    ¬ (Even fixedCount ∧ 2 ≤ fixedCount) ∧
    -- (5) is true.
    (∀ a : S4,
      (QuotientGroup.mk a : X) ∈ MulAction.fixedPoints K X ↔
        a ∈ Subgroup.normalizer (K : Set S4)) ∧
    -- (6) is a valid implication, but its conclusion is false here.
    Step6Implication ∧
    ¬ (∃ a : S4, a ∉ K ∧ a ∈ Subgroup.normalizer (K : Set S4)) ∧
    ¬ K < Subgroup.normalizer (K : Set S4) ∧
    Subgroup.normalizer (K : Set S4) = K ∧
    -- Orbit decomposition: {K} and the other three cosets together.
    OrbitDecomposition :=
  ⟨mem_K_iff, ⟨KEquivPermFin3⟩, natCard_K, index_K, natCard_X, smul_mk,
    q0_fixed, q0_mem_fixed, fixedCount_eq_one, fixedPoints_eq_singleton,
    fixedCount_not_modEq_X, fixedCount_not_modEq_four, fixedCount_not_even,
    fixedPointCongruence, pgroupFixedPointCorollary, not_card_K_pow_two,
    four_mod_two_imp, not_even_and_two,
    fun a => fixed_coset_iff_mem_normalizer (H := K) a, step6_implication,
    not_exists_normalizer_outside, not_strict_normalizer, normalizer_K_eq,
    orbit_decomposition⟩

end Arche.Lessons.EasyPieces.FixedCosetsInS4
