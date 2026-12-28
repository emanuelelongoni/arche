import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.TwoTransitive
import Arche.Lessons.CertFour.LinIwasawa.Iwasawa

/-! The points `1, …, 5` of the atom are `0, …, 4 : Fin 5` here; the point `5` is `4`. -/

namespace Arche.Lessons.CertFour.LinIwasawa.AlternatingFive

open MulAction Shared Equiv Equiv.Perm
open scoped commutatorElement

abbrev A5 := alternatingGroup (Fin 5)

/-- A product of two disjoint transpositions. -/
def Double (σ : Perm (Fin 5)) : Prop :=
  ∃ a b c d : Fin 5, [a, b, c, d].Nodup ∧ σ = swap a b * swap c d

theorem Double.even {σ : Perm (Fin 5)} (h : Double σ) : σ ∈ A5 := by
  obtain ⟨a, b, c, d, hn, rfl⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  rw [mem_alternatingGroup, Perm.sign_mul, sign_swap hn.1.1, sign_swap hn.2.2.1]
  rfl

/-- Conjugation relabels the points. -/
theorem Double.conj {σ : Perm (Fin 5)} (h : Double σ) (τ : Perm (Fin 5)) :
    Double (τ * σ * τ⁻¹) := by
  obtain ⟨a, b, c, d, hn, rfl⟩ := h
  refine ⟨τ a, τ b, τ c, τ d, ?_, ?_⟩
  · simpa using (List.nodup_map_iff τ.injective).2 hn
  · rw [swap_apply_apply, swap_apply_apply]; group

theorem double_conj_iff {σ : Perm (Fin 5)} (τ : Perm (Fin 5)) :
    Double (τ * σ * τ⁻¹) ↔ Double σ := by
  refine ⟨fun h => ?_, fun h => h.conj τ⟩
  have := h.conj τ⁻¹
  rwa [show τ⁻¹ * (τ * σ * τ⁻¹) * τ⁻¹⁻¹ = σ by group] at this

def v1 : Perm (Fin 5) := swap 0 1 * swap 2 3
def v2 : Perm (Fin 5) := swap 0 2 * swap 1 3
def v3 : Perm (Fin 5) := swap 0 3 * swap 1 2

theorem double_v1 : Double v1 := ⟨0, 1, 2, 3, by decide, rfl⟩
theorem double_v2 : Double v2 := ⟨0, 2, 1, 3, by decide, rfl⟩
theorem double_v3 : Double v3 := ⟨0, 3, 1, 2, by decide, rfl⟩

/-- The products of two disjoint transpositions that fix the last point. -/
theorem double_fix {σ : Perm (Fin 5)} : (Double σ ∧ σ 4 = 4) ↔ σ = v1 ∨ σ = v2 ∨ σ = v3 := by
  constructor
  · rintro ⟨⟨a, b, c, d, hn, rfl⟩, h⟩
    revert a b c d
    decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨double_v1, by decide⟩
    · exact ⟨double_v2, by decide⟩
    · exact ⟨double_v3, by decide⟩

/-- The four-group `V`. -/
def V : Subgroup A5 where
  carrier := {g | (g : Perm (Fin 5)) ∈ ({1, v1, v2, v3} : Set (Perm (Fin 5)))}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro ⟨a, ha'⟩ ⟨b, hb'⟩ ha hb
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    change a * b = _ ∨ a * b = _ ∨ a * b = _ ∨ a * b = _
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    rintro ⟨a, ha'⟩ ha
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    change a⁻¹ = _ ∨ a⁻¹ = _ ∨ a⁻¹ = _ ∨ a⁻¹ = _
    rcases ha with rfl | rfl | rfl | rfl <;> decide

theorem mem_V {g : A5} : g ∈ V ↔ g = 1 ∨ (Double g ∧ (g : Perm (Fin 5)) 4 = 4) := by
  rw [double_fix]
  change (g : Perm (Fin 5)) = 1 ∨ _ ↔ _
  rw [OneMemClass.coe_eq_one]
  rfl

/-- `V_j`: the identity and the products of two disjoint transpositions that fix `j`. -/
def Vj (j : Fin 5) : Set A5 := {g | g = 1 ∨ (Double g ∧ (g : Perm (Fin 5)) j = j)}

/-! ### Statement 1 -/

theorem twoTransitive : TwoTransitive A5 (Fin 5) := by
  refine ⟨⟨0, 1, by decide⟩, fun a b c d hab hcd => ?_⟩
  -- a permutation that does it
  obtain ⟨σ, h1, h2⟩ : ∃ σ : Perm (Fin 5), σ a = c ∧ σ b = d := by
    have hne : c ≠ swap a c b := fun e => hab ((swap a c).injective (by rw [swap_apply_left, ← e]))
    exact ⟨swap (swap a c b) d * swap a c, by
      rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hne hcd], by
      rw [Perm.mul_apply, swap_apply_left]⟩
  rcases Int.units_eq_one_or (sign σ) with hs | hs
  · exact ⟨⟨σ, hs⟩, h1, h2⟩
  · -- if it is odd, correct it by a transposition of two other points
    obtain ⟨p, q, hpq, hap, haq, hbp, hbq⟩ :
        ∃ p q : Fin 5, p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q := by
      clear h1 h2 hs
      revert a b; decide
    refine ⟨⟨σ * swap p q, ?_⟩, ?_, ?_⟩
    · rw [mem_alternatingGroup, Perm.sign_mul, hs, sign_swap hpq]; rfl
    · change σ (swap p q a) = c
      rw [swap_apply_of_ne_of_ne hap haq, h1]
    · change σ (swap p q b) = d
      rw [swap_apply_of_ne_of_ne hbp hbq, h2]

theorem kernel_trivial : kernel A5 (Fin 5) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => Subtype.ext (Equiv.ext fun x => ?_)
  exact mem_kernel.1 hg x

/-! ### Statement 2 -/

/-- A permutation of the first four points as one of the five points. -/
def extend : Perm (Fin 4) →* Perm (Fin 5) := extendDomainHom (finSuccAboveEquiv (Fin.last 4))

theorem extend_castSucc (σ : Perm (Fin 4)) (i : Fin 4) : extend σ i.castSucc = (σ i).castSucc := by
  have := Equiv.Perm.extendDomain_apply_image σ (finSuccAboveEquiv (Fin.last 4)) i
  rw [finSuccAboveEquiv_apply, finSuccAboveEquiv_apply] at this
  change extend σ ((Fin.last 4).succAbove i) = (Fin.last 4).succAbove (σ i) at this
  rwa [Fin.succAbove_last_apply, Fin.succAbove_last_apply] at this

theorem extend_last (σ : Perm (Fin 4)) : extend σ 4 = 4 :=
  Equiv.Perm.extendDomain_apply_not_subtype σ _ (by simp)

theorem sign_extend (σ : Perm (Fin 4)) : sign (extend σ) = sign σ := sign_extendDomain _ _

theorem extend_injective : Function.Injective extend := extendDomainHom_injective _

/-- A permutation that fixes the last point comes from the first four. -/
theorem exists_extend (g : Perm (Fin 5)) (h : g 4 = 4) : ∃ σ, extend σ = g := by
  have hp : ∀ x, g x ≠ Fin.last 4 ↔ x ≠ Fin.last 4 := fun x =>
    not_congr ⟨fun e => g.injective (e.trans h.symm), fun e => (congrArg g e).trans h⟩
  refine ⟨(finSuccAboveEquiv (Fin.last 4)).symm.permCongr (g.subtypePerm hp), Equiv.ext fun x => ?_⟩
  induction x using Fin.lastCases with
  | last => exact (extend_last _).trans h.symm
  | cast i =>
    rw [extend_castSucc]
    have := congrArg Subtype.val ((finSuccAboveEquiv (Fin.last 4)).apply_symm_apply
      (g.subtypePerm hp (finSuccAboveEquiv (Fin.last 4) i)))
    rw [finSuccAboveEquiv_apply] at this
    change (Fin.last 4).succAbove _ = g ((Fin.last 4).succAbove i) at this
    rwa [Fin.succAbove_last_apply, Fin.succAbove_last_apply] at this

theorem stabiliser_eq :
    (stabilizer A5 (4 : Fin 5)).map (alternatingGroup (Fin 5)).subtype =
      (alternatingGroup (Fin 4)).map extend := by
  ext g
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_extend g hg
    exact ⟨σ, by
      have := g.2
      rw [mem_alternatingGroup, ← hσ, sign_extend] at this
      exact this, hσ⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨extend σ, (sign_extend σ).trans hσ⟩, extend_last σ, rfl⟩

theorem V_abelian : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a := by
  rintro ⟨a, ha'⟩ ha ⟨b, hb'⟩ hb
  apply Subtype.ext
  change a = _ ∨ a = _ ∨ a = _ ∨ a = _ at ha
  change b = _ ∨ b = _ ∨ b = _ ∨ b = _ at hb
  change a * b = b * a
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide

/-- `g V g⁻¹ = V_{g(5)}`. -/
theorem conj_V (g : A5) : {y : A5 | ∃ a ∈ V, y = g * a * g⁻¹} = Vj (g • (4 : Fin 5)) := by
  have hfix : ∀ a : A5, ((g * a * g⁻¹ : A5) : Perm (Fin 5)) (g • (4 : Fin 5)) = g • (4 : Fin 5) ↔
      (a : Perm (Fin 5)) 4 = 4 := by
    intro a
    change (g : Perm (Fin 5)) ((a : Perm (Fin 5)) ((g : Perm (Fin 5))⁻¹ ((g : Perm (Fin 5)) 4))) =
      (g : Perm (Fin 5)) 4 ↔ _
    rw [show (g : Perm (Fin 5))⁻¹ ((g : Perm (Fin 5)) 4) = 4 from Equiv.symm_apply_apply _ _,
      (g : Perm (Fin 5)).injective.eq_iff]
  have hmem : ∀ a : A5, a ∈ V ↔ g * a * g⁻¹ ∈ Vj (g • (4 : Fin 5)) := by
    intro a
    rw [mem_V]
    change _ ↔ g * a * g⁻¹ = 1 ∨ _
    rw [conj_eq_one_iff, hfix a]
    exact or_congr_right (and_congr_left' (double_conj_iff (g : Perm (Fin 5))).symm)
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (hmem a).1 ha
  · intro hy
    have e : y = g * (g⁻¹ * y * g) * g⁻¹ := by group
    exact ⟨g⁻¹ * y * g, (hmem _).2 (e ▸ hy), e⟩

theorem V_normalIn : NormalIn V (stabilizer A5 (4 : Fin 5)) := by
  constructor
  · intro g hg
    rcases mem_V.1 hg with rfl | h
    · exact Subgroup.one_mem _
    · exact h.2
  · intro s hs a ha
    have h1 : s * a * s⁻¹ ∈ Vj (s • (4 : Fin 5)) := conj_V s ▸ ⟨a, ha, rfl⟩
    rw [mem_stabilizer_iff.1 hs] at h1
    exact mem_V.2 h1

/-! ### Statement 3 -/

theorem conjugates_V :
    {S : Set A5 | ∃ g : A5, S = {y | ∃ a ∈ V, y = g * a * g⁻¹}} = Set.range Vj := by
  ext S
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, (conj_V g).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨g, rfl⟩ := TwoTransitive.transitive twoTransitive 4 j
    exact ⟨g, (conj_V g).symm⟩

/-- The three products of two disjoint transpositions that fix `j`. -/
def T (j : Fin 5) : Set A5 := {g | Double g ∧ (g : Perm (Fin 5)) j = j}

theorem T_four : Nat.card (T 4) = 3 := by
  have e : T 4 = {⟨v1, double_v1.even⟩, ⟨v2, double_v2.even⟩, ⟨v3, double_v3.even⟩} := by
    ext g
    simp only [T, Set.mem_ofPred_eq, double_fix, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.ext_iff]
  rw [Nat.card_coe_set_eq, e]
  exact Set.ncard_eq_three.2 ⟨_, _, _, by decide, by decide, by decide, rfl⟩

theorem one_not_double : ¬ Double 1 := by
  rintro ⟨a, b, c, d, hn, h⟩
  revert a b c d
  decide

theorem T_eq (j : Fin 5) : T j = Vj j \ {1} := by
  ext g
  constructor
  · intro h
    exact ⟨Or.inr h, fun e => one_not_double (by
      have := h.1; rw [Set.mem_singleton_iff.1 e] at this; exact this)⟩
  · rintro ⟨h | h, h1⟩
    · exact absurd h h1
    · exact h

theorem T_card (j : Fin 5) : Nat.card (T j) = 3 := by
  obtain ⟨g, rfl⟩ := TwoTransitive.transitive twoTransitive 4 j
  rw [← T_four]
  have h4 : (V : Set A5) = Vj 4 := Set.ext fun g => mem_V
  refine (Nat.card_congr ((MulAut.conj g).toEquiv.subtypeEquiv fun a => ?_)).symm
  change a ∈ T 4 ↔ g * a * g⁻¹ ∈ T _
  rw [T_eq, T_eq, ← h4, ← conj_V]
  refine and_congr ⟨fun h => ⟨a, h, rfl⟩, ?_⟩ (not_congr conj_eq_one_iff.symm)
  rintro ⟨b, hb, h⟩
  rwa [mul_left_cancel (mul_right_cancel h)]

/-- A product of two disjoint transpositions fixes exactly one point. -/
theorem Double.unique {σ : Perm (Fin 5)} (h : Double σ) : ∃ j, σ j = j ∧ ∀ k, σ k = k → k = j := by
  obtain ⟨a, b, c, d, hn, rfl⟩ := h
  revert a b c d
  decide

theorem Vj_injective : Function.Injective Vj := by
  intro i j hij
  have : Nonempty (T i) := (Nat.card_pos_iff.1 (by rw [T_card]; norm_num)).1
  obtain ⟨g, hg⟩ := this
  have hg' : g ∈ T j := by rw [T_eq, ← hij, ← T_eq]; exact hg
  obtain ⟨k, -, hk⟩ := hg.1.unique
  exact (hk i hg.2).trans (hk j hg'.2).symm

theorem union_Vj : ⋃ j, Vj j = {1} ∪ {g : A5 | Double g} := by
  ext g
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, h | h⟩
    · exact Or.inl h
    · exact Or.inr h.1
  · rintro (h | h)
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨j, hj, -⟩ := h.unique
      exact ⟨j, Or.inr ⟨h, hj⟩⟩

theorem fifteen : Nat.card {g : A5 | Double g} = 15 := by
  have e : (Σ j, T j) ≃ {g : A5 | Double g} :=
    Equiv.ofBijective (fun x => ⟨x.2.1, x.2.2.1⟩) (by
      constructor
      · rintro ⟨i, g, hg⟩ ⟨j, g', hg'⟩ h
        obtain rfl : g = g' := congrArg Subtype.val h
        obtain ⟨k, -, hk⟩ := hg.1.unique
        obtain rfl : i = j := (hk i hg.2).trans (hk j hg'.2).symm
        rfl
      · rintro ⟨g, hg⟩
        obtain ⟨j, hj, -⟩ := Double.unique hg
        exact ⟨⟨j, g, hg, hj⟩, rfl⟩)
  rw [← Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun j _ => T_card j]
  rfl

/-- They generate `A₅`, because `(a b)(d e) · (b c)(d e) = (a b c)`. -/
theorem generate : Subgroup.closure {g : A5 | Double g} = ⊤ := by
  have h3 : ∀ σ : Perm (Fin 5), σ.IsThreeCycle →
      σ ∈ (Subgroup.closure {g : A5 | Double g}).map (alternatingGroup (Fin 5)).subtype := by
    intro σ hσ
    obtain ⟨a, ha⟩ : σ.supportFinset.Nonempty := by
      rw [← Finset.card_pos, hσ.card_supportFinset]; norm_num
    have hn := hσ.nodup_iff_mem_supportFinset.2 ha
    have hσ' := hσ.eq_swap_mul_swap_iff_mem_supportFinset.2 ha
    generalize σ (σ a) = c at hn hσ'
    generalize σ a = b at hn hσ'
    obtain ⟨d, e, h1, h2, h3⟩ : ∃ d e : Fin 5, [a, b, d, e].Nodup ∧ [b, c, d, e].Nodup ∧
        swap a b * swap b c = (swap a b * swap d e) * (swap b c * swap d e) := by
      clear hσ' ha
      revert a b c; decide
    rw [hσ', h3]
    have m1 : Double (swap a b * swap d e) := ⟨a, b, d, e, h1, rfl⟩
    have m2 : Double (swap b c * swap d e) := ⟨b, c, d, e, h2, rfl⟩
    exact Subgroup.mul_mem _ ⟨⟨_, m1.even⟩, Subgroup.subset_closure m1, rfl⟩
      ⟨⟨_, m2.even⟩, Subgroup.subset_closure m2, rfl⟩
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  have hg : (g : Perm (Fin 5)) ∈ Subgroup.closure {σ : Perm (Fin 5) | σ.IsThreeCycle} := by
    rw [closure_three_cycles_eq_alternating]; exact g.2
  obtain ⟨g', hg', e⟩ := (Subgroup.closure_le _).2 (fun σ hσ => h3 σ hσ) hg
  rwa [← Subtype.ext e]

/-! ### Statement 4 -/

def x : A5 := ⟨swap 0 1 * swap 1 2, (by decide : sign _ = 1)⟩
def y : A5 := ⟨swap 0 1 * swap 1 3, (by decide : sign _ = 1)⟩

theorem commutator_xy : ((⁅x, y⁆ : A5) : Perm (Fin 5)) = swap 0 1 * swap 2 3 := by decide

/-- Every product of two disjoint transpositions is conjugate in `A₅` to `(1 2)(3 4)`. -/
theorem Double.conjugate {t : Perm (Fin 5)} (h : Double t) :
    ∃ σ ∈ A5, σ * (swap 0 1 * swap 2 3) * σ⁻¹ = t := by
  obtain ⟨a, b, c, d, hn, rfl⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, [a, b, c, d, j].Nodup := by revert a b c d; decide
  have hinj : Function.Injective ![a, b, c, d, j] := by
    rw [← List.nodup_ofFn]; simpa using hj
  let σ : Perm (Fin 5) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  have hσ : σ * (swap 0 1 * swap 2 3) * σ⁻¹ = swap a b * swap c d := by
    have : σ * (swap 0 1 * swap 2 3) * σ⁻¹ = (σ * swap 0 1 * σ⁻¹) * (σ * swap 2 3 * σ⁻¹) := by group
    rw [this, ← swap_apply_apply, ← swap_apply_apply]
    rfl
  rcases Int.units_eq_one_or (sign σ) with hs | hs
  · exact ⟨σ, hs, hσ⟩
  · refine ⟨σ * swap 0 1, ?_, ?_⟩
    · rw [mem_alternatingGroup, Perm.sign_mul, hs, sign_swap (by decide)]; rfl
    · rw [← hσ]
      have hc : swap (0 : Fin 5) 1 * (swap 0 1 * swap 2 3) * (swap 0 1)⁻¹ = swap 0 1 * swap 2 3 := by
        decide
      calc σ * swap 0 1 * (swap 0 1 * swap 2 3) * (σ * swap 0 1)⁻¹
          = σ * (swap 0 1 * (swap 0 1 * swap 2 3) * (swap 0 1)⁻¹) * σ⁻¹ := by group
        _ = _ := by rw [hc]

theorem perfect : commutator A5 = ⊤ := by
  rw [← top_le_iff, ← generate, Subgroup.closure_le]
  intro t ht
  obtain ⟨σ, hσ, h⟩ := Double.conjugate ht
  have hxy : ⁅x, y⁆ ∈ commutator A5 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have e : t = ⟨σ, hσ⟩ * ⁅x, y⁆ * (⟨σ, hσ⟩ : A5)⁻¹ := by
    apply Subtype.ext
    rw [← h, ← commutator_xy]
    rfl
  rw [e]
  exact (inferInstance : (commutator A5).Normal).conj_mem _ hxy _

/-! ### Statement 5 -/

theorem conjugatesGenerate : ConjugatesGenerate V := by
  unfold ConjugatesGenerate
  rw [← top_le_iff, ← generate]
  refine Subgroup.closure_mono fun t ht => ?_
  obtain ⟨j, hj, -⟩ := Double.unique ht
  obtain ⟨g, rfl⟩ := TwoTransitive.transitive twoTransitive 4 j
  have : t ∈ Vj (g • (4 : Fin 5)) := Or.inr ⟨ht, hj⟩
  rw [← conj_V] at this
  exact ⟨g, this⟩

theorem simple : IsSimpleGroup A5 := by
  have h := (Iwasawa.criterion (TwoTransitive.byTranslate twoTransitive) 4 V V_normalIn V_abelian
    conjugatesGenerate).2 perfect
  have e : A5 ⧸ kernel A5 (Fin 5) ≃* A5 :=
    (QuotientGroup.quotientMulEquivOfEq kernel_trivial).trans QuotientGroup.quotientBot
  exact e.symm.isSimpleGroup

/-- Source: grp.linear.a5-by-iwasawa.proof-check-the-hypotheses. -/
theorem checkTheHypotheses :
    (TwoTransitive A5 (Fin 5) ∧ Primitive A5 (Fin 5) ∧ kernel A5 (Fin 5) = ⊥) ∧
    ((∀ σ i, extend σ (Fin.castSucc i) = Fin.castSucc (σ i)) ∧ (∀ σ, extend σ 4 = 4) ∧
      Function.Injective extend ∧
      (stabilizer A5 (4 : Fin 5)).map (alternatingGroup (Fin 5)).subtype =
        (alternatingGroup (Fin 4)).map extend ∧
      (∀ g : A5, g ∈ V ↔ (g : Perm (Fin 5)) ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
        swap 0 3 * swap 1 2} : Set (Perm (Fin 5)))) ∧
      NormalIn V (stabilizer A5 (4 : Fin 5)) ∧ ∀ a ∈ V, ∀ b ∈ V, a * b = b * a) ∧
    ({S : Set A5 | ∃ g : A5, S = {y | ∃ a ∈ V, y = g * a * g⁻¹}} = Set.range Vj ∧
      Function.Injective Vj ∧
      (∀ j, Vj j = {1} ∪ {g : A5 | Double g ∧ (g : Perm (Fin 5)) j = j} ∧
        Nat.card {g : A5 | Double g ∧ (g : Perm (Fin 5)) j = j} = 3) ∧
      ⋃ j, Vj j = {1} ∪ {g : A5 | Double g} ∧ Nat.card {g : A5 | Double g} = 15 ∧
      Subgroup.closure {g : A5 | Double g} = ⊤) ∧
    ((x : Perm (Fin 5)) = c[0, 1, 2] ∧ (y : Perm (Fin 5)) = c[0, 1, 3] ∧
      ((⁅x, y⁆ : A5) : Perm (Fin 5)) = swap 0 1 * swap 2 3 ∧ commutator A5 = ⊤) ∧
    IsSimpleGroup A5 :=
  ⟨⟨twoTransitive, TwoTransitive.byTranslate twoTransitive, kernel_trivial⟩,
    ⟨extend_castSucc, extend_last, extend_injective, stabiliser_eq, fun _ => Iff.rfl, V_normalIn,
      V_abelian⟩,
    ⟨conjugates_V, Vj_injective, fun j => ⟨rfl, T_card j⟩, union_Vj, fifteen, generate⟩,
    ⟨by decide, by decide, commutator_xy, perfect⟩, simple⟩

end Arche.Lessons.CertFour.LinIwasawa.AlternatingFive
