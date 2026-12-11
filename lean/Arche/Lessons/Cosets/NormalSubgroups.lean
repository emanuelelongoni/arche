import Mathlib
import Arche.Lessons.Cosets.SubgroupProducts
import Arche.Lessons.Cosets.Conjugation

namespace Arche.Lessons.Cosets.NormalSubgroups

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

def normalityConjugation (g x : G) : G := g * x * g⁻¹
def normalityImage (g : G) (s : Set G) : Set G := normalityConjugation g '' s
def normalityClass (x : G) : Set G := Set.range (fun g => normalityConjugation g x)

private theorem normalityConjugationOne (x : G) : normalityConjugation 1 x = x := by
  simp [normalityConjugation]

private theorem normalityConjugationMul (g x y : G) :
    normalityConjugation g (x * y) = normalityConjugation g x * normalityConjugation g y := by
  unfold normalityConjugation
  group

private theorem normalityConjugationInverse (g x : G) :
    normalityConjugation g x⁻¹ = (normalityConjugation g x)⁻¹ := by
  unfold normalityConjugation
  group

private theorem normalityConjugationProduct (g h x : G) :
    normalityConjugation (g * h) x = normalityConjugation g (normalityConjugation h x) := by
  unfold normalityConjugation
  group

private theorem normalityImageOne (S : Set G) : normalityImage 1 S = S := by
  unfold normalityImage
  rw [show normalityConjugation (1 : G) = id from funext normalityConjugationOne, Set.image_id]

private theorem normalityImageProduct (g h : G) (S : Set G) :
    normalityImage (g * h) S = normalityImage g (normalityImage h S) := by
  simp only [normalityImage, Set.image_image]
  congr 1
  funext x
  exact normalityConjugationProduct g h x

private theorem conjugationInclusionsGiveEquality {H : Subgroup G} {g : G}
    (forward : normalityImage g (H : Set G) ⊆ H)
    (backward : normalityImage g⁻¹ (H : Set G) ⊆ H) :
    normalityImage g (H : Set G) = H := by
  have reverse := Set.image_mono (f := normalityConjugation g) backward
  change normalityImage g (normalityImage g⁻¹ (H : Set G)) ⊆ normalityImage g (H : Set G) at reverse
  rw [← normalityImageProduct, mul_inv_cancel, normalityImageOne] at reverse
  exact Set.Subset.antisymm forward reverse

-- grp.cosets.move-past-normal.proof-solve-for-the-new-element
theorem movePastNormalBySolving (H : Subgroup G) [H.Normal] (a : G) {n : G} (hn : n ∈ H) :
    (a * n = (a * n * a⁻¹) * a ∧ a * n * a⁻¹ ∈ H) ∧
      (n * a = a * (a⁻¹ * n * a) ∧ a⁻¹ * n * a ∈ H) := by
  have normal : H.Normal := inferInstance
  refine ⟨⟨by group, normal.conj_mem n hn a⟩, ?_⟩
  exact ⟨by group, by simpa only [inv_inv] using normal.conj_mem n hn a⁻¹⟩

private theorem normalityTwoToOne (H : Subgroup G) (h : H.Normal) :
    ∀ g, normalityImage g (H : Set G) = H := by
  intro g
  apply conjugationInclusionsGiveEquality
  · rintro _ ⟨x, hx, rfl⟩
    exact h.conj_mem x hx g
  · rintro _ ⟨x, hx, rfl⟩
    exact h.conj_mem x hx g⁻¹

private theorem normalityOneToThree (H : Subgroup G) (h : ∀ g, normalityImage g (H : Set G) = H) :
    ∀ g : G, g • (H : Set G) = op g • (H : Set G) := by
  intro g
  have same : g • (H : Set G) = op g • normalityImage g (H : Set G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hx
      exact Set.mem_smul_set.mpr ⟨normalityConjugation g a, ⟨a, ha, rfl⟩,
        by simp [normalityConjugation]⟩
    · intro hx
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hx
      exact Set.mem_smul_set.mpr ⟨a, ha, by simp [normalityConjugation]⟩
  rw [h] at same
  exact same

private theorem pointThroughLeftCoset (H : Subgroup G) (a : G) : a ∈ a • (H : Set G) :=
  Set.mem_smul_set.mpr ⟨1, H.one_mem, mul_one _⟩

private theorem pointThroughRightCoset (H : Subgroup G) (a : G) : a ∈ op a • (H : Set G) :=
  Set.mem_smul_set.mpr ⟨1, H.one_mem, one_mul _⟩

private theorem normalityFourLeftToThree (H : Subgroup G)
    (h : ∀ g : G, ∃ k : G, g • (H : Set G) = op k • (H : Set G)) :
    ∀ g : G, g • (H : Set G) = op g • (H : Set G) := by
  intro g
  obtain ⟨k, e⟩ := h g
  have hg := pointThroughLeftCoset H g
  rw [e] at hg
  rw [e, rightCoset_eq_iff H]
  exact (mem_rightCoset_iff k).mp hg

private theorem normalityFourRightToThree (H : Subgroup G)
    (h : ∀ g : G, ∃ k : G, op g • (H : Set G) = k • (H : Set G)) :
    ∀ g : G, g • (H : Set G) = op g • (H : Set G) := by
  intro g
  obtain ⟨k, e⟩ := h g
  have hg := pointThroughRightCoset H g
  rw [e] at hg
  rw [e, eq_comm, leftCoset_eq_iff H]
  exact (mem_leftCoset_iff k).mp hg

private theorem normalityThreeToTwo (H : Subgroup G)
    (h : ∀ g : G, g • (H : Set G) = op g • (H : Set G)) : H.Normal := by
  constructor
  intro x hx g
  have mem : g * x ∈ g • (H : Set G) := Set.mem_smul_set.mpr ⟨x, hx, rfl⟩
  rw [h] at mem
  exact (mem_rightCoset_iff g).mp mem

private theorem normalityTwoToSix (H : Subgroup G) (h : H.Normal) :
    ∀ a b : G, a * b ∈ H ↔ b * a ∈ H := by
  have swap (a b : G) (hm : a * b ∈ H) : b * a ∈ H := by
    have mem := h.conj_mem (a * b) hm a⁻¹
    simpa only [inv_inv, inv_mul_cancel_left] using mem
  exact fun a b => ⟨swap a b, swap b a⟩

private theorem normalitySixToTwo (H : Subgroup G) (h : ∀ a b : G, a * b ∈ H ↔ b * a ∈ H) :
    H.Normal := by
  constructor
  intro x hx g
  have mem : (x * g⁻¹) * g ∈ H := by simpa only [inv_mul_cancel_right] using hx
  simpa only [← mul_assoc] using (h _ _).mp mem

private theorem normalityThreeCosetProduct (H : Subgroup G)
    (h : ∀ g : G, g • (H : Set G) = op g • (H : Set G)) (a b : G) :
    (a • (H : Set G)) * (b • (H : Set G)) = (a * b) • (H : Set G) := by
  let : H.Normal := normalityThreeToTwo H h
  ext x
  constructor
  · intro hm
    obtain ⟨_, hmU, _, hmV, rfl⟩ := Set.mem_mul.mp hm
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hmU
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hmV
    have move := (movePastNormalBySolving H b (n := u) hu).2
    exact Set.mem_smul_set.mpr ⟨(b⁻¹ * u * b) * v, H.mul_mem move.2 hv, by
      change (a * b) * ((b⁻¹ * u * b) * v) = (a * u) * (b * v)
      calc
        _ = a * (b * (b⁻¹ * u * b)) * v := by simp only [mul_assoc]
        _ = _ := by rw [← move.1]; simp only [mul_assoc]⟩
  · intro hm
    obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hm
    exact Set.mem_mul.mpr ⟨a, pointThroughLeftCoset H a, b * v, Set.mem_smul_set.mpr ⟨v, hv, rfl⟩,
      (mul_assoc a b v).symm⟩

private theorem normalitySevenToTwo (H : Subgroup G)
    (h : ∀ a b : G, ∃ c : G, (a • (H : Set G)) * (b • (H : Set G)) = c • (H : Set G)) :
    H.Normal := by
  constructor
  intro x hx a
  obtain ⟨c, e⟩ := h a a⁻¹
  have one : (1 : G) ∈ (a • (H : Set G)) * (a⁻¹ • (H : Set G)) :=
    Set.mem_mul.mpr ⟨a, pointThroughLeftCoset H a, a⁻¹, pointThroughLeftCoset H a⁻¹, mul_inv_cancel _⟩
  rw [e] at one
  have equal : c • (H : Set G) = (H : Set G) := by
    have hc : c⁻¹ ∈ H := by simpa using (mem_leftCoset_iff c).mp one
    exact leftCoset_mem_leftCoset H (by simpa using H.inv_mem hc)
  have incl : a * x * a⁻¹ ∈ (a • (H : Set G)) * (a⁻¹ • (H : Set G)) :=
    Set.mem_mul.mpr ⟨a * x, Set.mem_smul_set.mpr ⟨x, hx, rfl⟩, a⁻¹, pointThroughLeftCoset H a⁻¹, rfl⟩
  rw [e, equal] at incl
  exact incl

-- grp.cosets.normal-subgroup.proof-cycle-of-implications
theorem normalityByCycleOfImplications (H : Subgroup G) :
    (H.Normal ↔ ∀ g, normalityImage g (H : Set G) = H) ∧
    (H.Normal ↔ ∀ g : G, g • (H : Set G) = op g • (H : Set G)) ∧
    (H.Normal ↔ ∀ g : G, ∃ k : G, g • (H : Set G) = op k • (H : Set G)) ∧
    (H.Normal ↔ ∀ g : G, ∃ k : G, op g • (H : Set G) = k • (H : Set G)) ∧
    (H.Normal ↔ ∀ x ∈ H, normalityClass x ⊆ H) ∧
    (H.Normal ↔ ∀ a b : G, a * b ∈ H ↔ b * a ∈ H) ∧
    (H.Normal ↔ ∀ a b : G, ∃ c : G, (a • (H : Set G)) * (b • (H : Set G)) = c • (H : Set G)) := by
  have cosets (h : H.Normal) := normalityOneToThree H (normalityTwoToOne H h)
  refine ⟨⟨normalityTwoToOne H, ?_⟩, ⟨cosets, normalityThreeToTwo H⟩,
    ⟨fun h g => ⟨g, cosets h g⟩, fun h => normalityThreeToTwo H (normalityFourLeftToThree H h)⟩,
    ⟨fun h g => ⟨g, (cosets h g).symm⟩, fun h => normalityThreeToTwo H (normalityFourRightToThree H h)⟩,
    ⟨?_, ?_⟩, ⟨normalityTwoToSix H, normalitySixToTwo H⟩, ⟨?_, normalitySevenToTwo H⟩⟩
  · intro eq
    constructor
    intro x hx g
    change normalityConjugation g x ∈ (H : Set G)
    rw [← eq g]
    exact ⟨x, hx, rfl⟩
  · rintro h x hx _ ⟨g, rfl⟩
    exact h.conj_mem x hx g
  · exact fun h => ⟨fun x hx g => h x hx ⟨g, rfl⟩⟩
  · exact fun h a b => ⟨a * b, normalityThreeCosetProduct H (cosets h) a b⟩

-- grp.cosets.abelian-all-normal.proof-conjugation-is-trivial
theorem centralSubgroupsAreNormal (H : Subgroup G) (central : ∀ x ∈ H, ∀ g : G, g * x = x * g) :
    H.Normal := by
  apply (normalityByCycleOfImplications H).1.mpr
  intro g
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [normalityConjugation, central x hx g, mul_inv_cancel_right] using hx
  · intro hy
    exact ⟨y, hy, by rw [normalityConjugation, central y hy, mul_inv_cancel_right]⟩

theorem trivialAndWholeAreNormal : (⊥ : Subgroup G).Normal ∧ (⊤ : Subgroup G).Normal := by
  refine ⟨⟨?_⟩, ⟨fun _ _ _ => mem_top _⟩⟩
  intro x hx g
  have e := mem_bot.mp hx
  simp [e]

theorem abelianSubgroupsAreNormal {G : Type*} [CommGroup G] (H : Subgroup G) : H.Normal :=
  centralSubgroupsAreNormal H (fun x _ g => mul_comm g x)

section

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev subgroupConjugate (g : G) (H : Subgroup G) :=
  H.map (MulAut.conj g).toMonoidHom

private theorem coeSubgroupConjugate (g : G) (H : Subgroup G) :
    (subgroupConjugate g H : Set G) = normalityImage g (H : Set G) := rfl

private theorem containsConjugateOfGenerated (S : Set G) (g : G)
    (test : ∀ s ∈ S, normalityConjugation g s ∈ closure S) :
    normalityImage g (closure S : Set G) ⊆ closure S := by
  change (closure S).map (MulAut.conj g).toMonoidHom ≤ closure S
  rw [MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨s, hs, rfl⟩
  exact test s hs

-- grp.cosets.normality-on-generators.proof-conjugators-form-a-subgroup
private def normalizingConjugators (H : Subgroup G) : Subgroup G where
  carrier := {g | normalityImage g (H : Set G) = H}
  one_mem' := normalityImageOne (H : Set G)
  mul_mem' := by
    intro x y hx hy
    change normalityImage (x * y) (H : Set G) = H
    change normalityImage x (H : Set G) = H at hx
    change normalityImage y (H : Set G) = H at hy
    rw [normalityImageProduct, hy, hx]
  inv_mem' := by
    intro x hx
    change normalityImage x (H : Set G) = H at hx
    change normalityImage x⁻¹ (H : Set G) = H
    conv_lhs => rw [← hx, ← normalityImageProduct, inv_mul_cancel, normalityImageOne]

private theorem normalOfGeneratorsNormalize (H : Subgroup G) (T : Set G) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, normalityImage t (H : Set G) = H) : H.Normal := by
  have large : closure T ≤ normalizingConjugators H := (Subgroup.closure_le _).mpr test
  rw [gen] at large
  apply (normalityByCycleOfImplications H).1.mpr
  intro g
  change g ∈ normalizingConjugators H
  exact large (mem_top g)

theorem normalityOnGeneratorsByNormalizer (S T : Set G) (gen : closure T = ⊤) :
    (closure S).Normal ↔
      ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S ∧ normalityConjugation t⁻¹ s ∈ closure S := by
  constructor
  · intro hn t _ s hs
    exact ⟨hn.conj_mem s (subset_closure hs) t, hn.conj_mem s (subset_closure hs) t⁻¹⟩
  · intro test
    apply normalOfGeneratorsNormalize (closure S) T gen
    intro t ht
    exact conjugationInclusionsGiveEquality
      (containsConjugateOfGenerated S t (fun s hs => (test t ht s hs).1))
      (containsConjugateOfGenerated S t⁻¹ (fun s hs => (test t ht s hs).2))

private theorem preservingProduct (H : Subgroup G) {g h : G}
    (pg : normalityImage g (H : Set G) ⊆ H) (ph : normalityImage h (H : Set G) ⊆ H) :
    normalityImage (g * h) (H : Set G) ⊆ H := by
  rw [normalityImageProduct]
  exact (Set.image_mono ph).trans pg

theorem normalityOnGeneratorsByPositiveWords (S T : Set G) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S)
    (back : ∀ t ∈ T, ∃ word : List G, (∀ a ∈ word, a ∈ T) ∧ word.prod = t⁻¹) :
    (closure S).Normal := by
  apply (normalityOnGeneratorsByNormalizer S T gen).mpr
  have forward (t : G) (ht : t ∈ T) :=
    containsConjugateOfGenerated S t (test t ht)
  have everyWord (word : List G) (letters : ∀ a ∈ word, a ∈ T) :
      normalityImage word.prod (closure S : Set G) ⊆ closure S := by
    induction word with
    | nil =>
      rw [List.prod_nil, normalityImageOne]
    | cons a word ih =>
      rw [List.prod_cons]
      exact preservingProduct (closure S) (forward a (letters a (by simp)))
        (ih fun b hb => letters b (List.mem_cons_of_mem _ hb))
  intro t ht s hs
  obtain ⟨word, letters, prod⟩ := back t ht
  exact ⟨test t ht s hs, prod ▸ everyWord word letters ⟨s, subset_closure hs, rfl⟩⟩

theorem normalityOnGeneratorsWithFiniteOrder (S T : Set G) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S)
    (orders : ∀ t ∈ T, IsOfFinOrder t) : (closure S).Normal := by
  apply normalityOnGeneratorsByPositiveWords S T gen test
  intro t ht
  have positive : 0 < orderOf t := (orders t ht).orderOf_pos
  refine ⟨List.replicate (orderOf t - 1) t, ?_, ?_⟩
  · intro a ha
    obtain rfl := List.eq_of_mem_replicate ha
    exact ht
  · rw [List.prod_replicate]
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ', Nat.sub_add_cancel positive, pow_orderOf_eq_one]

theorem normalityOnGeneratorsWithInverses (S T : Set G) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S)
    (back : ∀ t ∈ T, t⁻¹ ∈ T) : (closure S).Normal := by
  apply normalityOnGeneratorsByPositiveWords S T gen test
  intro t ht
  exact ⟨[t⁻¹], by simpa using back t ht, by simp⟩

private theorem subgroupConjugateCard (g : G) (H : Subgroup G) :
    Nat.card (subgroupConjugate g H) = Nat.card H :=
  Nat.card_congr (H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm.toEquiv

theorem normalityOnGeneratorsOfFiniteSubgroup (S T : Set G) [Finite (closure S)]
    (gen : closure T = ⊤) (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S) :
    (closure S).Normal := by
  apply normalOfGeneratorsNormalize (closure S) T gen
  intro t ht
  have inc : subgroupConjugate t (closure S) ≤ closure S :=
    containsConjugateOfGenerated S t (test t ht)
  have eq := Subgroup.eq_of_le_of_card_ge inc (subgroupConjugateCard t (closure S)).ge
  exact congrArg (fun H : Subgroup G => (H : Set G)) eq

theorem normalityOnGeneratorsOfFiniteIndex (S T : Set G)
    (idx : (closure S).index ≠ 0) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S) : (closure S).Normal := by
  apply normalOfGeneratorsNormalize (closure S) T gen
  intro t ht
  have inc : subgroupConjugate t (closure S) ≤ closure S :=
    containsConjugateOfGenerated S t (test t ht)
  have tower := relIndex_mul_index inc
  have mapped : (subgroupConjugate t (closure S)).index = (closure S).index :=
    (closure S).index_map_equiv (MulAut.conj t)
  rw [mapped] at tower
  have re : (subgroupConjugate t (closure S)).relIndex (closure S) = 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero idx) (tower.trans (one_mul _).symm)
  exact congrArg (fun H : Subgroup G => (H : Set G)) (le_antisymm inc (relIndex_eq_one.mp re))

-- Used for both levels of the word proof.
private theorem normalityGeneratedWords (S : Set G) {x : G} (hx : x ∈ closure S) :
    ∃ word : List G, (∀ a ∈ word, a ∈ S ∨ a⁻¹ ∈ S) ∧ word.prod = x := by
  induction hx using Subgroup.closure_induction with
  | mem z hz => exact ⟨[z], by simpa using Or.inl hz, by simp⟩
  | one => exact ⟨[], by simp, rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha, rfl⟩ := ihx
    obtain ⟨b, hb, rfl⟩ := ihy
    refine ⟨a ++ b, ?_, List.prod_append⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (ha z) (hb z)
  | inv x _ ih =>
    obtain ⟨a, ha, rfl⟩ := ih
    refine ⟨(a.map Inv.inv).reverse, ?_, (List.prod_inv_reverse a).symm⟩
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    simpa only [inv_inv] using (ha u hu).symm

-- grp.cosets.normality-on-generators.proof-induct-on-word-length
theorem normalityOnGeneratorsByWordInduction (S T : Set G) (gen : closure T = ⊤) :
    (closure S).Normal ↔
      ∀ t ∈ T, ∀ s ∈ S, normalityConjugation t s ∈ closure S ∧ normalityConjugation t⁻¹ s ∈ closure S := by
  constructor
  · intro hn t _ s hs
    exact ⟨hn.conj_mem s (subset_closure hs) t, hn.conj_mem s (subset_closure hs) t⁻¹⟩
  · intro test
    have oneLetter (u : G) (hu : u ∈ T ∨ u⁻¹ ∈ T) (n : G) (hn : n ∈ closure S) :
        normalityConjugation u n ∈ closure S := by
      have movePositive (s : G) (hs : s ∈ S) : normalityConjugation u s ∈ closure S := by
        rcases hu with h | h
        · exact (test u h s hs).1
        · simpa only [inv_inv] using (test u⁻¹ h s hs).2
      obtain ⟨word, letters, rfl⟩ := normalityGeneratedWords S hn
      clear hn
      induction word with
      | nil =>
        simp [normalityConjugation]
      | cons a word ih =>
        rw [List.prod_cons, normalityConjugationMul]
        apply (closure S).mul_mem
        · rcases letters a (by simp) with h | h
          · exact movePositive a h
          · have mv := (closure S).inv_mem (movePositive a⁻¹ h)
            rwa [normalityConjugationInverse, inv_inv] at mv
        · exact ih (fun b hb => letters b (List.mem_cons_of_mem _ hb))
    constructor
    intro n hn g
    change normalityConjugation g n ∈ closure S
    obtain ⟨word, letters, rfl⟩ := normalityGeneratedWords T (x := g) (gen ▸ mem_top g)
    induction word with
    | nil => simpa only [List.prod_nil, normalityConjugationOne] using hn
    | cons a word ih =>
      rw [List.prod_cons, normalityConjugationProduct]
      exact oneLetter a (letters a (by simp)) _ (ih (fun b hb => letters b (List.mem_cons_of_mem _ hb)))

end

section

open Subgroup
open scoped BigOperators Cardinal Pointwise

variable {G : Type*} [Group G]

theorem finiteConjugateInclusionGivesEquality (H : Subgroup G) [Finite H] (g : G)
    (inc : normalityImage g (H : Set G) ⊆ H) :
    normalityImage g (H : Set G) = H := by
  have sub : subgroupConjugate g H ≤ H := inc
  exact congrArg (fun K : Subgroup G => (K : Set G))
    (eq_of_le_of_card_ge sub (subgroupConjugateCard g H).ge)

private noncomputable def quotientMapByAutomorphism (H : Subgroup G) (f : G ≃* G) :
    (G ⧸ H) ≃ (G ⧸ H.map f.toMonoidHom) := by
  let K := H.map f.toMonoidHom
  have rel (a b : G) : (f a)⁻¹ * f b ∈ K ↔ a⁻¹ * b ∈ H := by
    rw [← map_inv, ← map_mul]
    exact (Subgroup.mem_map_equiv (f := f)).trans (by rw [f.symm_apply_apply])
  let map : (G ⧸ H) → (G ⧸ K) := Quotient.lift (fun x => QuotientGroup.mk (f x))
    (fun a b r => QuotientGroup.eq.mpr ((rel a b).mpr (QuotientGroup.leftRel_apply.mp r)))
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y he
    exact QuotientGroup.eq.mpr ((rel x y).mp (QuotientGroup.eq.mp he))
  · intro c
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨QuotientGroup.mk (f.symm y), ?_⟩
    change QuotientGroup.mk (f (f.symm y)) = (y : G ⧸ K)
    rw [f.apply_symm_apply]

-- grp.cosets.unique-subgroup-of-its-order-normal.proof-conjugate-has-the-same-order
theorem uniqueCardinalitySubgroupIsFixedByAutomorphisms (H : Subgroup G)
    (unique : ∀ K : Subgroup G, #(↥K) = #(↥H) → K = H) (f : G ≃* G) :
    H.map f.toMonoidHom = H :=
  unique _ (Cardinal.mk_congr (H.equivMapOfInjective f.toMonoidHom f.injective).symm.toEquiv)

theorem uniqueCardinalIndexSubgroupIsFixedByAutomorphisms (H : Subgroup G)
    (unique : ∀ K : Subgroup G, #(G ⧸ K) = #(G ⧸ H) → K = H) (f : G ≃* G) :
    H.map f.toMonoidHom = H :=
  unique _ (Cardinal.mk_congr (quotientMapByAutomorphism H f).symm)

theorem uniqueGroupTypeSubgroupIsFixedByAutomorphisms (H : Subgroup G)
    (unique : ∀ K : Subgroup G, Nonempty (H ≃* K) → K = H) (f : G ≃* G) :
    H.map f.toMonoidHom = H :=
  unique _ ⟨H.equivMapOfInjective f.toMonoidHom f.injective⟩

theorem subgroupWithoutRivalsIsNormal (H : Subgroup G) :
    ((∀ K : Subgroup G, #(↥K) = #(↥H) → K = H) → H.Normal) ∧
    ((∀ K : Subgroup G, #(G ⧸ K) = #(G ⧸ H) → K = H) → H.Normal) ∧
    ((∀ K : Subgroup G, Nonempty (H ≃* K) → K = H) → H.Normal) := by
  have byFixedAutomorphisms (fixed : ∀ f : G ≃* G, H.map f.toMonoidHom = H) : H.Normal := by
    apply (normalityByCycleOfImplications H).1.mpr
    intro g
    rw [← coeSubgroupConjugate]
    exact congrArg (fun K : Subgroup G => (K : Set G)) (fixed (MulAut.conj g))
  exact ⟨fun h => byFixedAutomorphisms (uniqueCardinalitySubgroupIsFixedByAutomorphisms H h),
    fun h => byFixedAutomorphisms (uniqueCardinalIndexSubgroupIsFixedByAutomorphisms H h),
    fun h => byFixedAutomorphisms (uniqueGroupTypeSubgroupIsFixedByAutomorphisms H h)⟩

private theorem normalityClassContainsOwnPoint (x : G) : x ∈ normalityClass x :=
  ⟨1, normalityConjugationOne x⟩

private theorem normalityClassRenamed {x y : G} (hy : y ∈ normalityClass x) :
    normalityClass y = normalityClass x := by
  obtain ⟨g, rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, normalityConjugationProduct h g x⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h * g⁻¹, ?_⟩
    change normalityConjugation (h * g⁻¹) (normalityConjugation g x) = normalityConjugation h x
    rw [← normalityConjugationProduct, mul_assoc, inv_mul_cancel, mul_one]

private abbrev internalClasses (H : Subgroup G) : Set (Set G) :=
  Set.range (fun x : H => normalityClass x.val)

private theorem normalityClassOfIdentity : normalityClass (1 : G) = {1} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    simp [normalityConjugation]
  · intro h
    exact (Set.mem_singleton_iff.mp h).symm ▸ normalityClassContainsOwnPoint 1

-- grp.cosets.normal-union-of-classes.proof-unwind-the-definition
theorem normalSubgroupDisjointUnionOfClasses (H : Subgroup G) (hn : H.Normal) :
    (H : Set G) = ⋃ C ∈ internalClasses H, C ∧
      (internalClasses H).PairwiseDisjoint id ∧ ({1} : Set G) ∈ internalClasses H := by
  have incl (x : H) : normalityClass x.val ⊆ H :=
    (normalityByCycleOfImplications H).2.2.2.2.1.mp hn x.val x.property
  refine ⟨?_, ?_, ⟨⟨1, H.one_mem⟩, normalityClassOfIdentity⟩⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨normalityClass x, ⟨⟨x, hx⟩, rfl⟩, normalityClassContainsOwnPoint x⟩
    · rintro ⟨_, ⟨a, rfl⟩, hx⟩
      exact incl a hx
  · rintro A ⟨a, rfl⟩ B ⟨b, rfl⟩ neq
    apply Set.disjoint_left.mpr
    intro z za zb
    exact neq ((normalityClassRenamed za).symm.trans (normalityClassRenamed zb))

private noncomputable def normalSubgroupClassPartition (H : Subgroup G) (hn : H.Normal) :
    (Σ C : internalClasses H, ↥C.val) ≃ H :=
  Equiv.ofBijective
    (fun x => ⟨x.2.val, by
      have h := (normalSubgroupDisjointUnionOfClasses H hn).1
      change x.2.val ∈ (H : Set G)
      rw [h]
      exact Set.mem_iUnion.mpr ⟨x.1.val, Set.mem_iUnion.mpr ⟨x.1.property, x.2.property⟩⟩⟩)
    (by
      constructor
      · rintro ⟨C, x⟩ ⟨D, y⟩ same
        have eq : x.val = y.val := congrArg Subtype.val same
        have ce : C = D := by
          apply Subtype.ext
          by_contra ne
          have dis := (normalSubgroupDisjointUnionOfClasses H hn).2.1 C.property D.property ne
          exact Set.disjoint_left.mp dis x.property (eq.symm ▸ y.property)
        subst D
        exact congrArg (Sigma.mk C) (Subtype.ext eq)
      · intro x
        exact ⟨⟨⟨normalityClass x.val, x, rfl⟩, ⟨x.val, normalityClassContainsOwnPoint x.val⟩⟩,
          Subtype.ext rfl⟩)

theorem finiteNormalSubgroupClassSum (H : Subgroup G) [Finite H] (hn : H.Normal) :
    ∃ _instances : Fintype (internalClasses H),
      Nat.card H = ∑ C : internalClasses H, Nat.card C.val := by
  let onto : H → internalClasses H := fun x => ⟨normalityClass x.val, x, rfl⟩
  have surjective : Function.Surjective onto := by
    rintro ⟨S, x, rfl⟩
    exact ⟨x, rfl⟩
  let : Finite (internalClasses H) := Finite.of_surjective _ surjective
  let : Fintype (internalClasses H) := Fintype.ofFinite _
  let f := normalSubgroupClassPartition H hn
  let : ∀ C : internalClasses H, Finite C.val := fun C =>
    Finite.of_injective (fun z : C.val => f ⟨C, z⟩) (by
      intro x y he
      have eq := f.injective he
      exact Subtype.ext (congrArg (fun z : Σ i : internalClasses H, ↥i.val => z.2.val) eq))
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_congr f.symm, Nat.card_sigma]

theorem finiteNormalSubgroupClassSumDivides [Finite G] (H : Subgroup G) (hn : H.Normal) :
    (∃ _instances : Fintype (internalClasses H),
      Nat.card H = ∑ C : internalClasses H, Nat.card C.val) ∧ Nat.card H ∣ Nat.card G :=
  ⟨finiteNormalSubgroupClassSum H hn, H.card_subgroup_dvd_card⟩

end

section

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

theorem subgroupsOfTheCenterAreNormal (H : Subgroup G) (inside : H ≤ center G) : H.Normal :=
  centralSubgroupsAreNormal H (fun _ hx => mem_center_iff.mp (inside hx))

theorem normalCosetProductsByAssociativity (H : Subgroup G)
    (commute : ∀ g : G, g • (H : Set G) = op g • (H : Set G)) (a b : G) :
    (a • (H : Set G)) * (b • (H : Set G)) = (a * b) • (H : Set G) := by
  let S : Set G := H
  have move : S * {b} = {b} * S := by
    rw [Set.mul_singleton, Set.singleton_mul]
    exact (commute b).symm
  have idempotent : S * S = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx
      exact H.mul_mem hu hv
    · intro hx
      exact Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul x⟩
  have own (g : G) : g • S = {g} * S := by rw [Set.singleton_mul]; rfl
  change (a • S) * (b • S) = (a * b) • S
  rw [own a, own b, own (a * b)]
  calc
    _ = {a} * (S * {b}) * S := by simp only [mul_assoc]
    _ = {a} * ({b} * S) * S := by rw [move]
    _ = ({a} * {b}) * (S * S) := by simp only [mul_assoc]
    _ = _ := by rw [Set.singleton_mul_singleton, idempotent]

theorem identityClassIsOneSummand (H : Subgroup G) :
    ∃ C : internalClasses H, C.val = {(1 : G)} ∧ Nat.card C.val = 1 := by
  let c : internalClasses H := ⟨normalityClass (1 : G), ⟨1, H.one_mem⟩, rfl⟩
  refine ⟨c, normalityClassOfIdentity, ?_⟩
  change Nat.card ↑(normalityClass (1 : G)) = 1
  rw [normalityClassOfIdentity]
  exact Set.ncard_singleton _

end

section

open Finset Subgroup
open scoped Pointwise

private def nsConj {G : Type*} [Group G] (g x : G) : G := g * x * g⁻¹
private abbrev NSTableD4 := DihedralGroup 4
private abbrev NSTableS3 := Equiv.Perm (Fin 3)
private def nsTableR : NSTableD4 := DihedralGroup.r 1
private def nsTableS : NSTableD4 := DihedralGroup.sr 0
private def nsTableRots : Finset NSTableD4 := {1, nsTableR, nsTableR ^ 2, nsTableR ^ 3}
private def nsTableRefl : Finset NSTableD4 := {nsTableS, nsTableR * nsTableS,
  nsTableR ^ 2 * nsTableS, nsTableR ^ 3 * nsTableS}
private def nsTableRefSub : Finset NSTableD4 := {1, nsTableS}

-- grp.cosets.pair-rotations-and-a-reflection-in-d4. Check the square's labels.
theorem normalSquarePermutationLabels :
    let r : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    r * s = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ r ^ 2 * s = Equiv.swap 0 2 ∧
    r ^ 3 * s = Equiv.swap 0 3 * Equiv.swap 1 2 ∧ s * r = r ^ 3 * s ∧
    nsConj r s = Equiv.swap 0 2 := by decide

theorem squareRotationCosetsAndConjugates :
    let r := nsTableR
    let s := nsTableS
    let R := nsTableRots
    let F := nsTableRefl
    (Finset.univ : Finset NSTableD4).image (fun g => R.image (g * ·)) = {R, F} ∧
    (Finset.univ : Finset NSTableD4).image (fun g => R.image (· * g)) = {R, F} ∧
    R.image (s * ·) = F ∧ R.image (· * s) = F ∧
    R.image (s * ·) = {s, s * r, s * r ^ 2, s * r ^ 3} ∧
    R * R = R ∧ R * F = F ∧ F * R = F ∧ F * F = R ∧
    nsConj s r = r ^ 3 ∧ (∀ g : NSTableD4, R.image (nsConj g) = R) := by
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

theorem squareReflectionCosetsAndConjugates :
    let r := nsTableR
    let s := nsTableS
    let H := nsTableRefSub
    let X : Finset NSTableD4 := {r, r * s}
    List.ofFn (fun j : Fin 4 => H.image (r ^ j.val * ·)) =
      [H, X, {r ^ 2, r ^ 2 * s}, {r ^ 3, r ^ 3 * s}] ∧
    List.ofFn (fun j : Fin 4 => H.image (· * r ^ j.val)) =
      [H, {r, r ^ 3 * s}, {r ^ 2, r ^ 2 * s}, {r ^ 3, r * s}] ∧
    X ∉ (univ : Finset NSTableD4).image (fun g => H.image (· * g)) ∧
    r * r = r ^ 2 ∧ r * (r * s) = r ^ 2 * s ∧ (r * s) * r = s ∧ (r * s) * (r * s) = 1 ∧
    X * X = {1, r ^ 2, s, r ^ 2 * s} ∧ (X * X).card = 4 ∧
    (∀ g : NSTableD4, X * X ≠ H.image (g * ·)) ∧
    nsConj r s = r ^ 2 * s ∧ H.image (nsConj r) = {1, r ^ 2 * s} ∧
    r ^ 2 * s ∉ H := by
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

private def nsTableT12 : NSTableS3 := Equiv.swap 0 1
private def nsTableT13 : NSTableS3 := Equiv.swap 0 2
private def nsTableT23 : NSTableS3 := Equiv.swap 1 2
private def nsTableC3 : NSTableS3 := nsTableT12 * nsTableT23
private def nsTableA3 : Finset NSTableS3 := {1, nsTableC3, nsTableC3⁻¹}

-- grp.cosets.eg-product-of-cosets-in-s3.
theorem symmetricThreeCosetSquareFailsForTranspositionSubgroup :
    let H : Finset NSTableS3 := {1, nsTableT12}
    let a := nsTableT13
    let X := H.image (a * ·)
    a * nsTableT12 = nsTableC3 ∧ X = {a, nsTableC3} ∧
    a * a = 1 ∧ a * nsTableC3 = nsTableT12 ∧ nsTableC3 * a = nsTableT23 ∧
    nsTableC3 * nsTableC3 = nsTableC3⁻¹ ∧ X * X = {1, nsTableT12, nsTableT23, nsTableC3⁻¹} ∧
    (X * X).card = 4 ∧ (∀ g : NSTableS3, (H.image (g * ·)).card = 2 ∧ (H.image (· * g)).card = 2) ∧
    nsTableA3.image (a * ·) * nsTableA3.image (a * ·) = nsTableA3 := by
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

-- grp.cosets.false-every-subgroup-normal, grp.cosets.false-normal-means-elementwise-commuting.
theorem transpositionsConjugateButAlternatingThreeDoesNotCommuteElementwise :
    (↑(alternatingGroup (Fin 3)) : Set NSTableS3) = (nsTableA3 : Set NSTableS3) ∧
    nsConj nsTableT13 nsTableT12 = nsTableT23 ∧ nsTableT23 ∉ ({1, nsTableT12} : Finset NSTableS3) ∧
    nsTableT12 * nsTableC3 = nsTableT23 ∧ nsTableC3 * nsTableT12 = nsTableT13 ∧
    nsTableT12 * nsTableC3 ≠ nsTableC3 * nsTableT12 ∧
    nsTableT12 * nsTableC3 = nsTableC3⁻¹ * nsTableT12 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  ext g
  show g ∈ alternatingGroup (Fin 3) ↔ g ∈ nsTableA3
  rw [Equiv.Perm.mem_alternatingGroup]
  exact (by decide : ∀ g : NSTableS3, g.sign = 1 ↔ g ∈ nsTableA3) g

-- grp.cosets.eg-not-normal, point stabilizers and the exhibited move of (1 2).
theorem symmetricFourPointStabilizerMovedBySwap :
    let s : Equiv.Perm (Fin 4) := Equiv.swap 0 3
    let r : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let T := MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)
    (fun p => nsConj s p) '' (T : Set (Equiv.Perm (Fin 4))) =
      (MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) : Set (Equiv.Perm (Fin 4))) ∧
    r ∈ T ∧ nsConj s r = Equiv.swap 3 1 ∧ nsConj s r ∉ T ∧ ¬ T.Normal := by
  intro s r T
  have move (p : Equiv.Perm (Fin 4)) : nsConj s p 0 = s (p 3) := by
    change s (p (s.symm 0)) = s (p 3)
    rw [show s.symm 0 = 3 by decide]
  have moving : r ∈ T ∧ nsConj s r = Equiv.swap 3 1 ∧ nsConj s r ∉ T := by
    change r 3 = 3 ∧ nsConj s r = Equiv.swap 3 1 ∧ ¬ nsConj s r 3 = 3
    exact ⟨by decide, by decide, by decide⟩
  refine ⟨?_, moving.1, moving.2.1, moving.2.2, fun n => moving.2.2 (n.conj_mem r moving.1 s)⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change nsConj s q 0 = 0
    rw [move, show q 3 = 3 from hq]
    decide
  · intro hp
    have e : nsConj s (nsConj s⁻¹ p) = p := by simp [nsConj, mul_assoc]
    refine ⟨nsConj s⁻¹ p, ?_, e⟩
    change s.symm (p (s 3)) = 3
    rw [show s 3 = 0 by decide, show p 0 = 0 from hp]
    decide

-- grp.cosets.false-union-of-classes-is-normal-subgroup, the two cited witnesses.
theorem unionOfClassesMayFailClosure :
    let U : Finset (ZMod 4) := {0, 1}
    let s : DihedralGroup 6 := DihedralGroup.sr 0
    let r : DihedralGroup 6 := DihedralGroup.r 1
    let C : Finset (DihedralGroup 6) := {s, s * r ^ 2, s * r ^ 4}
    let V : Finset (DihedralGroup 6) := insert 1 C
    U.card = 2 ∧ U.card ∣ 4 ∧ (1 : ZMod 4) + 1 ∉ U ∧
    (Finset.univ : Finset (DihedralGroup 6)).image (fun g => nsConj g s) = C ∧
    (∀ g : DihedralGroup 6, V.image (nsConj g) = V) ∧
    V.card = 4 ∧ V.card ∣ 12 ∧ s * (s * r ^ 2) = r ^ 2 ∧ r ^ 2 ∉ V := by
  dsimp only
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end

section

open Subgroup

-- grp.cosets.eg-normal-subgroups, multiplicativity of sign and determinant.
theorem alternatingNormalBySign (n : ℕ) : (alternatingGroup (Fin n)).Normal where
  conj_mem p hp g := by
    rw [Equiv.Perm.mem_alternatingGroup] at hp ⊢
    simp [hp]

theorem determinantOneNormalByMultiplicativity (ι F : Type*) [Fintype ι] [DecidableEq ι] [Field F] :
    (Matrix.SpecialLinearGroup.toGL :
      Matrix.SpecialLinearGroup ι F →* Matrix.GeneralLinearGroup ι F).range.Normal := by
  rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
  constructor
  intro x hx g
  let d : Matrix.GeneralLinearGroup ι F →* Fˣ := Matrix.GeneralLinearGroup.det
  change d x = 1 at hx
  change d (g * x * g⁻¹) = 1
  simp [hx]

private theorem nsDihedralRotationPower {n : ℕ} [NeZero n] (i : ZMod n) :
    (DihedralGroup.r (1 : ZMod n)) ^ i.val = DihedralGroup.r i := by
  rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val]

theorem dihedralRotationsNormalByGenerators (n : ℕ) [NeZero n] :
    let r : DihedralGroup n := DihedralGroup.r 1
    let s : DihedralGroup n := DihedralGroup.sr 0
    closure ({r, s} : Set (DihedralGroup n)) = ⊤ ∧
    r * r * r⁻¹ = r ∧ s * r * s⁻¹ = r⁻¹ ∧ (zpowers r).Normal := by
  intro r s
  have rr : r * r * r⁻¹ = r := by simp
  have sr : s * r * s⁻¹ = r⁻¹ := by simp [r, s]
  let M := closure ({r, s} : Set (DihedralGroup n))
  have hr : r ∈ M := subset_closure (by simp)
  have hs : s ∈ M := subset_closure (by simp)
  have all : M = ⊤ := by
    apply top_unique
    intro x _
    cases x with
    | r i => exact nsDihedralRotationPower i ▸ M.pow_mem hr i.val
    | sr i =>
      have e : s * r ^ i.val = DihedralGroup.sr i := by
        change DihedralGroup.sr (0 : ZMod n) * (DihedralGroup.r (1 : ZMod n)) ^ i.val = _
        rw [nsDihedralRotationPower, DihedralGroup.sr_mul_r, zero_add]
      exact e ▸ M.mul_mem hs (M.pow_mem hr i.val)
  refine ⟨all, rr, sr, (normalizer_eq_top_iff (H := zpowers r)).mp ?_⟩
  apply top_unique
  rw [← all]
  apply (Subgroup.closure_le _).2
  intro g hg
  change g ∈ normalizer (zpowers r : Set (DihedralGroup n))
  rw [mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  rcases (show g = r ∨ g = s by simpa [Set.mem_insert_iff] using hg) with rfl | rfl
  · change zpowers (r * r * r⁻¹) = zpowers r
    rw [rr]
  · change zpowers (s * r * s⁻¹) = zpowers r
    rw [sr, zpowers_inv]

-- grp.cosets.eg-not-normal, with the upper-triangular subgroup of GL₂ constructed.
private abbrev NSGeneralMatrix := Matrix (Fin 2) (Fin 2) ℚ
private abbrev NSGeneralGL := Matrix.GeneralLinearGroup (Fin 2) ℚ

private def nsUpperTriangularGroup : Subgroup NSGeneralGL :=
  Subgroup.ofDiv {M | M.val 1 0 = 0} ⟨1, by simp⟩ (by
    intro x hx y hy
    change x.val 1 0 = 0 at hx
    change y.val 1 0 = 0 at hy
    have e0 := congrArg (fun M : NSGeneralMatrix => M 1 0) y.val_inv
    have e1 := congrArg (fun M : NSGeneralMatrix => M 1 1) y.val_inv
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, hy] at e0 e1
    have y11 : y.val 1 1 ≠ 0 := by
      intro h
      rw [h, zero_mul] at e1
      norm_num at e1
    have yi10 : (y.val)⁻¹ 1 0 = 0 := e0.resolve_left y11
    change (x.val * y.inv) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, yi10])

private def nsUpperUnit : NSGeneralGL where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private def nsSwitchUnit : NSGeneralGL where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem upperTriangularGroupNotNormalBySwitch :
    nsUpperUnit ∈ nsUpperTriangularGroup ∧
    (nsSwitchUnit * nsUpperUnit * nsSwitchUnit⁻¹).val = !![1, 0; 1, 1] ∧
    nsSwitchUnit * nsUpperUnit * nsSwitchUnit⁻¹ ∉ nsUpperTriangularGroup ∧
    ¬ nsUpperTriangularGroup.Normal := by
  have u : nsUpperUnit ∈ nsUpperTriangularGroup := rfl
  have eq : (nsSwitchUnit * nsUpperUnit * nsSwitchUnit⁻¹).val = !![1, 0; 1, 1] := by
    change (!![0, 1; 1, 0] : NSGeneralMatrix) * !![1, 1; 0, 1] * !![0, 1; 1, 0] = !![1, 0; 1, 1]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have no : nsSwitchUnit * nsUpperUnit * nsSwitchUnit⁻¹ ∉ nsUpperTriangularGroup := by
    change (nsSwitchUnit * nsUpperUnit * nsSwitchUnit⁻¹).val 1 0 ≠ 0
    rw [eq]
    exact one_ne_zero
  exact ⟨u, eq, no, fun h => no (h.conj_mem _ u _)⟩

end

section

open Finset Subgroup

private abbrev NSS4Class := Equiv.Perm (Fin 4)

private def nsS4ClassRep : Fin 4 → NSS4Class :=
  ![Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1,
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 1 2]

private def nsS4ClassPart (i : Fin 4) : Finset NSS4Class :=
  univ.image (fun g => g * nsS4ClassRep i * g⁻¹)

private def nsS4ClassUnion (mask : Fin 4 → Bool) : Finset NSS4Class :=
  insert 1 (univ.biUnion (fun i => if mask i then nsS4ClassPart i else ∅))

private def nsS4ClassSum (mask : Fin 4 → Bool) : ℕ :=
  1 + (if mask 0 then 3 else 0) + (if mask 1 then 6 else 0) +
    (if mask 2 then 6 else 0) + (if mask 3 then 8 else 0)

private def nsS4KleinFinset : Finset NSS4Class :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}

private def nsS4EvenFinset : Finset NSS4Class :=
  univ.filter (fun g => g.sign = 1)

private def nsS4KleinGroup : Subgroup NSS4Class :=
  Subgroup.ofDiv nsS4KleinFinset ⟨1, by decide⟩ (by decide)

-- The three double transpositions form one class. The entire Klein group is invariant.
theorem symmetricFourKleinNormalByFullConjugacyClass :
    nsS4ClassPart 0 = nsS4KleinFinset.erase 1 ∧ nsS4KleinGroup.Normal := by
  refine ⟨by decide, ⟨?_⟩⟩
  intro x hx g
  exact (by decide : ∀ g x : NSS4Class, x ∈ nsS4KleinFinset → g * x * g⁻¹ ∈ nsS4KleinFinset) g x hx

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 15000 in
theorem symmetricFourNormalOrderCandidates :
    (List.ofFn (fun i => (nsS4ClassPart i).card)) = [3, 6, 6, 8] ∧
    (∀ mask : Fin 4 → Bool, (nsS4ClassUnion mask).card = nsS4ClassSum mask) ∧
    (univ : Finset (Fin 4 → Bool)).image nsS4ClassSum =
      {1, 4, 7, 9, 10, 12, 13, 15, 16, 18, 21, 24} ∧
    (∀ mask : Fin 4 → Bool, nsS4ClassSum mask ∣ 24 →
      mask = ![false, false, false, false] ∨ mask = ![true, false, false, false] ∨
      mask = ![true, false, false, true] ∨ mask = ![true, true, true, true]) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

private theorem symmetricFourNormalCarrierIsUnion (H : Subgroup NSS4Class) (normal : H.Normal) :
    ∃ mask : Fin 4 → Bool, (H : Set NSS4Class) = (nsS4ClassUnion mask : Set NSS4Class) := by
  classical
  let mask : Fin 4 → Bool := fun i => decide (nsS4ClassRep i ∈ H)
  refine ⟨mask, ?_⟩
  have covers : nsS4ClassUnion ![true, true, true, true] = univ := by decide
  have inClass (i : Fin 4) {p : NSS4Class} (hp : p ∈ nsS4ClassPart i) :
      p ∈ H ↔ nsS4ClassRep i ∈ H := by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
    constructor
    · intro h
      have m := normal.conj_mem _ h g⁻¹
      simpa [mul_assoc] using m
    · intro h
      exact normal.conj_mem _ h g
  ext p
  constructor
  · intro hp
    have hc : p ∈ nsS4ClassUnion ![true, true, true, true] := by rw [covers]; exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Finset.mem_insert_self _ _
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
      have hi' : p ∈ nsS4ClassPart i := by
        fin_cases i <;> exact hi
      have selected : mask i = true := decide_eq_true ((inClass i hi').mp hp)
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [selected] using hi'⟩
  · intro hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact H.one_mem
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      cases hm : mask i
      · simp [hm] at hi
      · have hi' : p ∈ nsS4ClassPart i := by simpa [hm] using hi
        exact (inClass i hi').mpr (of_decide_eq_true hm)

-- grp.cosets.eg-normal-subgroups-of-s4. Restrict the selections by Lagrange.
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 15000 in
theorem symmetricFourNormalSubgroupsByClassSizes (H : Subgroup NSS4Class) :
    H.Normal ↔
      H = ⊥ ∨ H = nsS4KleinGroup ∨ H = alternatingGroup (Fin 4) ∨ H = ⊤ := by
  constructor
  · intro h
    obtain ⟨mask, carrier⟩ := symmetricFourNormalCarrierIsUnion H h
    have hc : Nat.card H = (nsS4ClassUnion mask).card := by
      change Nat.card ↥(H : Set NSS4Class) = _
      rw [carrier]
      change Nat.card (nsS4ClassUnion mask) = _
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have dvd := H.card_subgroup_dvd_card
    have size : Nat.card NSS4Class = 24 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [size, hc, symmetricFourNormalOrderCandidates.2.1 mask] at dvd
    rcases symmetricFourNormalOrderCandidates.2.2.2 mask dvd with e | e | e | e
    · left
      apply SetLike.coe_injective
      rw [carrier, e, show nsS4ClassUnion ![false, false, false, false] = {1} by decide]
      simp
    · right; left
      apply SetLike.coe_injective
      rw [carrier, e, show nsS4ClassUnion ![true, false, false, false] = nsS4KleinFinset by decide]
      rfl
    · right; right; left
      apply SetLike.coe_injective
      rw [carrier, e, show nsS4ClassUnion ![true, false, false, true] = nsS4EvenFinset by decide]
      ext g
      simp [nsS4EvenFinset, Equiv.Perm.mem_alternatingGroup]
    · right; right; right
      apply SetLike.coe_injective
      rw [carrier, e, show nsS4ClassUnion ![true, true, true, true] = univ by decide]
      simp
  · rintro (rfl | rfl | rfl | rfl)
    · infer_instance
    · exact symmetricFourKleinNormalByFullConjugacyClass.2
    · infer_instance
    · infer_instance

end

section

open Finset Subgroup

private abbrev NSQuaternion := QuaternionGroup 2
private def nsQuaternionZ : NSQuaternion := QuaternionGroup.a 2
private def nsQuaternionI : NSQuaternion := QuaternionGroup.a 1
private def nsQuaternionJ : NSQuaternion := QuaternionGroup.xa 0
private def nsQuaternionK : NSQuaternion := nsQuaternionI * nsQuaternionJ
private def nsQuaternionCyclic (x : NSQuaternion) : Finset NSQuaternion :=
  {1, nsQuaternionZ, x, nsQuaternionZ * x}

private def nsQuaternionCarrierList : Finset (Finset NSQuaternion) :=
  {{1}, {1, nsQuaternionZ}, nsQuaternionCyclic nsQuaternionI,
    nsQuaternionCyclic nsQuaternionJ, nsQuaternionCyclic nsQuaternionK, univ}

private def nsQuaternionClosedCarriers : Finset (Finset NSQuaternion) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
theorem quaternionNormalSubgroupCarriersAndConjugacyClasses :
    nsQuaternionClosedCarriers = nsQuaternionCarrierList ∧
    (Finset.univ : Finset NSQuaternion).image (fun g => g * nsQuaternionZ * g⁻¹) = {nsQuaternionZ} ∧
    (Finset.univ : Finset NSQuaternion).image (fun g => g * nsQuaternionI * g⁻¹) =
      {nsQuaternionI, nsQuaternionZ * nsQuaternionI} ∧
    (Finset.univ : Finset NSQuaternion).image (fun g => g * nsQuaternionJ * g⁻¹) =
      {nsQuaternionJ, nsQuaternionZ * nsQuaternionJ} ∧
    (Finset.univ : Finset NSQuaternion).image (fun g => g * nsQuaternionK * g⁻¹) =
      {nsQuaternionK, nsQuaternionZ * nsQuaternionK} ∧
    nsQuaternionJ * nsQuaternionI = nsQuaternionZ * nsQuaternionK ∧
    nsQuaternionI * nsQuaternionJ ≠ nsQuaternionJ * nsQuaternionI ∧
    nsQuaternionJ * nsQuaternionI * nsQuaternionJ⁻¹ = nsQuaternionI ^ (3 : ℕ) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem quaternionEveryCarrierConjugationClosed (S : Finset NSQuaternion)
    (hs : S ∈ nsQuaternionCarrierList) : ∀ g : NSQuaternion, S.image (fun x => g * x * g⁻¹) = S := by
  simp only [nsQuaternionCarrierList, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- grp.cosets.false-all-subgroups-normal-implies-abelian.
theorem quaternionEightEverySubgroupNormalButNotCommutative :
    (∀ S : Subgroup NSQuaternion, S.Normal) ∧ nsQuaternionI * nsQuaternionJ ≠ nsQuaternionJ * nsQuaternionI := by
  classical
  refine ⟨?_, by decide⟩
  intro H
  let S : Finset NSQuaternion := univ.filter (fun x => x ∈ H)
  have e (x : NSQuaternion) : x ∈ S ↔ x ∈ H := by simp [S]
  have hs : S ∈ nsQuaternionClosedCarriers :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (e 1).mpr H.one_mem, fun x hx y hy => (e _).mpr (H.mul_mem ((e x).mp hx) (H.inv_mem ((e y).mp hy)))⟩
  rw [quaternionNormalSubgroupCarriersAndConjugacyClasses.1] at hs
  constructor
  intro x hx g
  apply (e _).mp
  rw [← quaternionEveryCarrierConjugationClosed S hs g]
  exact Finset.mem_image.mpr ⟨x, (e x).mpr hx, rfl⟩

private theorem smallGroupCyclicFromPrimeOrder {G : Type*} [Group G] (p : ℕ) (prime : p.Prime)
    (order : Nat.card G = p) : IsCyclic G := by
  let : Fact p.Prime := ⟨prime⟩
  exact isCyclic_of_prime_card order

theorem groupsOfOrderLessThanSixCommutative {G : Type*} [Group G] [Finite G]
    (small : Nat.card G < 6) : IsMulCommutative G := by
  have pos : 0 < Nat.card G := Nat.card_pos
  rcases (show Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 by omega)
    with one | two | three | four | five
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp one).1
    exact (inferInstance : IsCyclic G).isMulCommutative
  · exact (smallGroupCyclicFromPrimeOrder 2 (by decide) two).isMulCommutative
  · exact (smallGroupCyclicFromPrimeOrder 3 (by decide) three).isMulCommutative
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) four
  · exact (smallGroupCyclicFromPrimeOrder 5 (by decide) five).isMulCommutative

private theorem orderSixWithAllSubgroupsNormalIsCommutative {G : Type*} [Group G] [Finite G]
    (order : Nat.card G = 6) (all : ∀ H : Subgroup G, H.Normal) : IsMulCommutative G := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have d2 : 2 ∣ Nat.card G := order ▸ (by decide : 2 ∣ 6)
  obtain ⟨z, oz⟩ := exists_prime_orderOf_dvd_card' 2 d2
  have zne : z ≠ 1 := fun e => by simp [e] at oz
  have zc : z ∈ center G := by
    refine Subgroup.mem_center_iff.mpr (fun g => ?_)
    have h := (all (zpowers z)).conj_mem z (mem_zpowers _) g
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
    have e := zpow_mod_orderOf z k
    rw [oz] at e
    change z ^ (k % (2 : ℤ)) = z ^ k at e
    have mod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases mod with hm | hm
    · rw [hm, zpow_zero] at e
      have impossible : g * z * g⁻¹ = 1 := hk.symm.trans e.symm
      have eq := mul_inv_eq_iff_eq_mul.mp impossible
      exact False.elim (zne (mul_left_cancel (a := g) (by simpa using eq)))
    · rw [hm, zpow_one] at e
      exact mul_inv_eq_iff_eq_mul.mp (hk.symm.trans e.symm)
  have incl : zpowers z ≤ center G := zpowers_le.mpr zc
  have c := Nat.card_le_card_of_injective (Subgroup.inclusion incl) (Subgroup.inclusion_injective incl)
  rw [Nat.card_zpowers, oz] at c
  have groups := (center G).card_mul_index
  rw [order] at groups
  have ub := Nat.mul_le_mul_right (center G).index c
  have le3 : (center G).index ≤ 3 := by omega
  have ip : 0 < (center G).index := (center G).index_pos
  have qsize : Nat.card (G ⧸ center G) ≤ 3 := le3
  have qp : 0 < Nat.card (G ⧸ center G) := ip
  let : IsCyclic (G ⧸ center G) := by
    rcases (show Nat.card (G ⧸ center G) = 1 ∨
      Nat.card (G ⧸ center G) = 2 ∨ Nat.card (G ⧸ center G) = 3 by omega) with one | two | three
    · have : Subsingleton (G ⧸ center G) := (Nat.card_eq_one_iff_unique.mp one).1
      infer_instance
    · exact smallGroupCyclicFromPrimeOrder 2 (by decide) two
    · exact smallGroupCyclicFromPrimeOrder 3 (by decide) three
  exact isMulCommutative_of_isCyclic_quotient_center_self G

theorem smallerThanQuaternionNormalSubgroupsForceCommutativity {G : Type*} [Group G] [Finite G]
    (small : Nat.card G < 8) (all : ∀ H : Subgroup G, H.Normal) : IsMulCommutative G := by
  by_cases lt : Nat.card G < 6
  · exact groupsOfOrderLessThanSixCommutative lt
  · rcases (show Nat.card G = 6 ∨ Nat.card G = 7 by omega) with six | seven
    · exact orderSixWithAllSubgroupsNormalIsCommutative six all
    · exact (smallGroupCyclicFromPrimeOrder 7 (by decide) seven).isMulCommutative

end

section

open Subgroup
open scoped Cardinal

private abbrev NSAffineQ := ℚ ≃ᵃ[ℚ] ℚ
private def nsAffineTranslation (b : ℚ) : NSAffineQ := AffineEquiv.constVAdd ℚ ℚ b
private def nsAffineDouble : NSAffineQ :=
  AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 2 (by norm_num))

-- On the rational line every affine automorphism
-- has a nonzero slope, and every such affine formula comes from one.
theorem rationalAffineEquivalencesExactlyNonzeroSlope (f : ℚ → ℚ) :
    (∃ e : NSAffineQ, (e : ℚ → ℚ) = f) ↔
      ∃ (a b : ℚ), a ≠ 0 ∧ ∀ q, f q = a * q + b := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.linear 1, e 0, ?_, ?_⟩
    · intro hz
      have h : e.linear 1 = e.linear 0 := by rw [map_zero]; exact hz
      exact one_ne_zero (e.linear.injective h)
    · intro q
      have formula := e.map_vadd (0 : ℚ) q
      have slope := e.linear.map_smul q (1 : ℚ)
      change e (q + 0) = e.linear q + e 0 at formula
      simp only [smul_eq_mul, mul_one] at slope
      rw [add_zero, slope, mul_comm q] at formula
      exact formula
  · rintro ⟨a, b, ha, formula⟩
    let scale : NSAffineQ := AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (Units.mk0 a ha)
    refine ⟨nsAffineTranslation b * scale, funext fun q => ?_⟩
    rw [formula]
    change b + (a * (q - 0) + 0) = a * q + b
    ring

theorem affineCompositionAndInverseFormula (f g : NSAffineQ) (a b c d : ℚ)
    (an : a ≠ 0) (hf : ∀ q, f q = a * q + b) (hg : ∀ q, g q = c * q + d) (q : ℚ) :
    (f * g) q = (a * c) * q + (a * d + b) ∧
    f⁻¹ q = a⁻¹ * q - a⁻¹ * b := by
  constructor
  · change f (g q) = _
    rw [hf, hg]
    ring
  · apply f.injective
    change f (f.symm q) = f (a⁻¹ * q - a⁻¹ * b)
    rw [f.apply_symm_apply, hf]
    field_simp
    ring

private theorem nsAffineDoubleApply (q : ℚ) : nsAffineDouble q = 2 * q := by
  change (2 : ℚ) * (q - 0) + 0 = 2 * q
  ring

private theorem nsAffineDoubleInverse (q : ℚ) : nsAffineDouble⁻¹ q = q / 2 := by
  apply nsAffineDouble.injective
  change nsAffineDouble (nsAffineDouble.symm q) = nsAffineDouble (q / 2)
  rw [nsAffineDouble.apply_symm_apply, nsAffineDoubleApply]
  ring

private theorem nsAffineTranslationPower (m : ℤ) (q : ℚ) :
    (nsAffineTranslation 1 ^ m) q = q + m := by
  rw [nsAffineTranslation, ← AffineEquiv.constVAdd_zsmul]
  change m • (1 : ℚ) + q = q + m
  rw [zsmul_eq_mul, mul_one, add_comm]

private theorem nsAffineScalingTranslation (m : ℤ) :
    nsAffineDouble * nsAffineTranslation 1 ^ m * nsAffineDouble⁻¹ =
      nsAffineTranslation 1 ^ (2 * m : ℤ) := by
  ext q
  change nsAffineDouble ((nsAffineTranslation 1 ^ m) (nsAffineDouble⁻¹ q)) = _
  rw [nsAffineDoubleInverse, nsAffineTranslationPower, nsAffineDoubleApply,
    nsAffineTranslationPower, Int.cast_mul, Int.cast_ofNat]
  ring

private theorem nsAffineConverseTranslation (q : ℚ) :
    (nsAffineDouble⁻¹ * nsAffineTranslation 1 * nsAffineDouble) q = q + 1 / 2 := by
  change nsAffineDouble⁻¹ (1 + nsAffineDouble q) = _
  rw [nsAffineDoubleApply, nsAffineDoubleInverse]
  ring

private def nsAffineH : Subgroup NSAffineQ := zpowers (nsAffineTranslation 1)
private def nsAffineEvenH : Subgroup NSAffineQ :=
  nsAffineH.map (MulAut.conj nsAffineDouble).toMonoidHom

private theorem nsAffineEvenHMembership (x : NSAffineQ) :
    x ∈ nsAffineEvenH ↔ ∃ m : ℤ, nsAffineTranslation 1 ^ (2 * m : ℤ) = x := by
  rw [nsAffineEvenH, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hy
    exact ⟨m, (nsAffineScalingTranslation m).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨nsAffineTranslation 1 ^ m, zpow_mem (mem_zpowers _) _, ?_⟩
    exact nsAffineScalingTranslation m

private theorem nsAffinePowersInjective :
    Function.Injective (fun m : ℤ => nsAffineTranslation 1 ^ m) := by
  intro m n e
  have v := congrArg (fun f : NSAffineQ => f 0) e
  simp only [nsAffineTranslationPower, zero_add] at v
  exact_mod_cast v

-- grp.cosets.false-one-sided-containment, including the inverse conjugation.
theorem rationalAffineConjugationProperWithEqualCountableCardinality :
    nsAffineEvenH < nsAffineH ∧
    nsAffineDouble * nsAffineTranslation 1 * nsAffineDouble⁻¹ =
      nsAffineTranslation 1 ^ (2 : ℤ) ∧
    (nsAffineDouble⁻¹ * nsAffineTranslation 1 * nsAffineDouble) ∉ nsAffineH ∧
    Cardinal.mk nsAffineH = ℵ₀ ∧ Cardinal.mk nsAffineEvenH = ℵ₀ := by
  have hlt : nsAffineEvenH < nsAffineH := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      obtain ⟨m, rfl⟩ := (nsAffineEvenHMembership x).mp hx
      exact zpow_mem (mem_zpowers _) _
    · intro e
      have hm : nsAffineTranslation 1 ∈ nsAffineEvenH := e ▸ (mem_zpowers _)
      obtain ⟨m, hm⟩ := (nsAffineEvenHMembership _).mp hm
      have impossible := nsAffinePowersInjective (hm.trans (zpow_one _).symm)
      omega
  have inverseNot : (nsAffineDouble⁻¹ * nsAffineTranslation 1 * nsAffineDouble) ∉ nsAffineH := by
    intro hm
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp hm
    have v := congrArg (fun f : NSAffineQ => f 0) hm
    simp only [nsAffineConverseTranslation, nsAffineTranslationPower, zero_add] at v
    have v' : ((2 * m : ℤ) : ℚ) = 1 := by push_cast; linarith
    have v'' : (2 * m : ℤ) = 1 := by exact_mod_cast v'
    omega
  let c : ℤ → nsAffineH := fun m => ⟨nsAffineTranslation 1 ^ m, zpow_mem (mem_zpowers _) _⟩
  let d : ℤ → nsAffineEvenH := fun m =>
    ⟨nsAffineTranslation 1 ^ (2 * m : ℤ), (nsAffineEvenHMembership _).mpr ⟨m, rfl⟩⟩
  have ec : Function.Bijective c := by
    constructor
    · intro m n e
      exact nsAffinePowersInjective (congrArg Subtype.val e)
    · rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hx
      exact ⟨m, rfl⟩
  have ed : Function.Bijective d := by
    constructor
    · intro m n e
      have v : 2 * m = 2 * n := nsAffinePowersInjective (congrArg Subtype.val e)
      omega
    · rintro ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := (nsAffineEvenHMembership _).mp hx
      exact ⟨m, rfl⟩
  refine ⟨hlt, ?_, inverseNot, ?_, ?_⟩
  · simpa only [zpow_one, mul_one] using nsAffineScalingTranslation 1
  · rw [← Cardinal.mk_congr (Equiv.ofBijective c ec), Cardinal.mk_int]
  · rw [← Cardinal.mk_congr (Equiv.ofBijective d ed), Cardinal.mk_int]

-- grp.cosets.eg-normal-subgroups, conjugation rescales a general translation.
private def nsAllTranslations : Subgroup NSAffineQ :=
  (AffineEquiv.constVAddHom ℚ ℚ).range

theorem affineRescalesTranslationsByItsSlope (g : NSAffineQ) (a c b : ℚ)
    (an : a ≠ 0) (hg : ∀ q, g q = a * q + c) :
    g * nsAffineTranslation b * g⁻¹ = nsAffineTranslation (a * b) := by
  ext q
  have inv : g⁻¹ q = a⁻¹ * q - a⁻¹ * c :=
    (affineCompositionAndInverseFormula g 1 a c 1 0 an hg (by simp) q).2
  change g (b + g⁻¹ q) = a * b + q
  rw [inv, hg]
  field_simp
  ring

theorem allRationalTranslationsAreNormal : nsAllTranslations.Normal where
  conj_mem t ht g := by
    obtain ⟨b, rfl⟩ := ht
    obtain ⟨a, c, an, hg⟩ :=
      (rationalAffineEquivalencesExactlyNonzeroSlope (g : ℚ → ℚ)).mp ⟨g, rfl⟩
    exact ⟨Multiplicative.ofAdd (a * b.toAdd), (affineRescalesTranslationsByItsSlope g a c b.toAdd an hg).symm⟩

private theorem nsGeneratedIndexInfiniteFromPowerSeparation {G : Type*} [Group G]
    (H K : Subgroup G) (a : G) (ha : a ∈ K) (separation : ∀ k : ℤ, a ^ k ∈ H → k = 0) :
    Infinite (K ⧸ H.subgroupOf K) := by
  let f : ℤ → K ⧸ H.subgroupOf K := fun k => QuotientGroup.mk (⟨a ^ k, K.zpow_mem ha k⟩ : K)
  apply Infinite.of_injective f
  intro i j e
  have left : f i = QuotientGroup.mk (⟨a ^ i, K.zpow_mem ha i⟩ : K) := rfl
  have right : f j = QuotientGroup.mk (⟨a ^ j, K.zpow_mem ha j⟩ : K) := rfl
  have h : (a ^ i)⁻¹ * a ^ j ∈ H :=
    (QuotientGroup.eq (s := H.subgroupOf K)).mp (left.symm.trans (e.trans right))
  rw [← zpow_neg, ← zpow_add] at h
  have sep := separation _ h
  omega

private theorem nsNonNormalInGeneratedAmbient {G : Type*} [Group G]
    {H K : Subgroup G} {a b : G} (ha : a ∈ K) (hb : b ∈ K) (hbH : b ∈ H)
    (fails : a⁻¹ * b * a ∉ H) : ¬ (H.subgroupOf K).Normal := by
  intro normal
  have h := normal.conj_mem (⟨b, hb⟩ : K) hbH ((⟨a, ha⟩ : K)⁻¹)
  change a⁻¹ * b * a⁻¹⁻¹ ∈ H at h
  rw [inv_inv] at h
  exact fails h

private def nsAffineGeneratingPair : Set NSAffineQ := {nsAffineDouble, nsAffineTranslation 1}
private def nsAffineGenerated : Subgroup NSAffineQ := closure nsAffineGeneratingPair

private theorem nsAffineDoublePower (m : ℤ) (q : ℚ) :
    (nsAffineDouble ^ m) q = (2 : ℚ) ^ m * q := by
  let u := Units.mk0 (2 : ℚ) (by norm_num)
  change ((AffineEquiv.homothetyUnitsMulHom (0 : ℚ) u) ^ m) q = _
  rw [← map_zpow]
  change (((u ^ m : ℚˣ) : ℚ) * (q - 0) + 0) = _
  rw [sub_zero, add_zero, Units.val_zpow_eq_zpow_val]
  rfl

private theorem nsAffinePositiveWord (f : NSAffineQ)
    (hf : f ∈ Submonoid.closure nsAffineGeneratingPair) :
    ∃ (m : ℕ) (b : ℚ), ∀ q, f q = (2 : ℚ) ^ m * q + b := by
  induction hf using Submonoid.closure_induction with
  | mem x hx =>
    rcases (show x = nsAffineDouble ∨ x = nsAffineTranslation 1 by
      simpa [nsAffineGeneratingPair] using hx) with rfl | rfl
    · exact ⟨1, 0, fun q => by simp [nsAffineDoubleApply]⟩
    · refine ⟨0, 1, fun q => ?_⟩
      change 1 + q = (2 : ℚ) ^ (0 : ℕ) * q + 1
      simp [add_comm]
  | one => exact ⟨0, 0, fun q => by simp⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨i, b, fx⟩ := ihx
    obtain ⟨j, c, fy⟩ := ihy
    refine ⟨i + j, 2 ^ i * c + b, fun q => ?_⟩
    change x (y q) = _
    rw [fx, fy, pow_add]
    ring

-- grp.cosets.false-generator-test-without-inverses, first witness.
theorem affineGeneratorTestCounterexampleWithAllThreeGaps :
    let a := nsAffineDouble
    let b := nsAffineTranslation 1
    let G := nsAffineGenerated
    let N := zpowers b
    N ≤ G ∧ (∀ t ∈ nsAffineGeneratingPair, t * b * t⁻¹ ∈ N) ∧
    ¬ (N.subgroupOf G).Normal ∧ Infinite N ∧ Infinite (G ⧸ N.subgroupOf G) ∧
    a⁻¹ ∉ Submonoid.closure nsAffineGeneratingPair := by
  intro a b G N
  have ha : a ∈ G := subset_closure (by simp [nsAffineGeneratingPair, a])
  have hb : b ∈ G := subset_closure (by simp [nsAffineGeneratingPair, b])
  have sub : N ≤ G := zpowers_le.mpr hb
  have bad : a⁻¹ * b * a ∉ N := rationalAffineConjugationProperWithEqualCountableCardinality.2.2.1
  refine ⟨sub, ?_, nsNonNormalInGeneratedAmbient ha hb (mem_zpowers _) bad, ?_, ?_, ?_⟩
  · intro t ht
    rcases (show t = a ∨ t = b by simpa [nsAffineGeneratingPair, a, b] using ht) with rfl | rfl
    · rw [show a * b * a⁻¹ = b ^ (2 : ℤ) from rationalAffineConjugationProperWithEqualCountableCardinality.2.1]
      exact zpow_mem (mem_zpowers _) _
    · change b * b * b⁻¹ ∈ zpowers b
      simp
  · exact Infinite.of_injective (fun m : ℤ => (⟨b ^ m, zpow_mem (mem_zpowers _) _⟩ : N))
      (fun _ _ h => nsAffinePowersInjective (congrArg Subtype.val h))
  · apply nsGeneratedIndexInfiniteFromPowerSeparation N G a ha
    intro k hk
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp hk
    have e (q : ℚ) := congrArg (fun x : NSAffineQ => x q) hm
    have zero := e 0
    have one := e 1
    change (nsAffineTranslation 1 ^ m) 0 = (nsAffineDouble ^ k) 0 at zero
    change (nsAffineTranslation 1 ^ m) 1 = (nsAffineDouble ^ k) 1 at one
    rw [nsAffineTranslationPower, nsAffineDoublePower] at zero one
    apply zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)
    change (2 : ℚ) ^ k = (2 : ℚ) ^ (0 : ℤ)
    rw [zpow_zero]
    linarith
  · intro hf
    obtain ⟨m, c, formula⟩ := nsAffinePositiveWord _ hf
    have pos : (1 : ℚ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have e0 := formula 0
    have e1 := formula 1
    change nsAffineDouble⁻¹ 0 = _ at e0
    change nsAffineDouble⁻¹ 1 = _ at e1
    rw [nsAffineDoubleInverse] at e0 e1
    linarith

private def nsShiftHom : Multiplicative ℤ →* Equiv.Perm ℤ where
  toFun n :=
    { toFun := fun q => q + n.toAdd
      invFun := fun q => q - n.toAdd
      left_inv := fun q => by dsimp; omega
      right_inv := fun q => by dsimp; omega }
  map_one' := Equiv.ext (by intro q; change q + 0 = q; omega)
  map_mul' m n := Equiv.ext (by
    intro q
    change q + (m.toAdd + n.toAdd) = q + n.toAdd + m.toAdd
    omega)

private def nsShift : Equiv.Perm ℤ := nsShiftHom (Multiplicative.ofAdd 1)
private def nsShiftTranspositions : Set (Equiv.Perm ℤ) :=
  {p | ∃ i : ℤ, 0 ≤ i ∧ p = Equiv.swap i (i + 1)}
private def nsShiftGenerators : Set (Equiv.Perm ℤ) := insert nsShift nsShiftTranspositions
private def nsShiftN : Subgroup (Equiv.Perm ℤ) := closure nsShiftTranspositions
private def nsShiftG : Subgroup (Equiv.Perm ℤ) := closure nsShiftGenerators

private theorem nsShiftPower (m q : ℤ) : (nsShift ^ m) q = q + m := by
  rw [nsShift, ← map_zpow]
  change q + m • (1 : ℤ) = q + m
  simp

private theorem nsShiftNegativesFixed {p : Equiv.Perm ℤ} (hp : p ∈ nsShiftN) :
    ∀ q : ℤ, q < 0 → p q = q := by
  change p ∈ closure nsShiftTranspositions at hp
  induction hp using Subgroup.closure_induction with
  | mem p hp =>
    obtain ⟨i, hi, rfl⟩ := hp
    intro q hq
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  | one => exact fun _ _ => rfl
  | mul p s hp hs ip is =>
    intro q hq
    change p (s q) = q
    rw [is q hq, ip q hq]
  | inv p hp ih =>
    intro q hq
    apply p.injective
    change p (p.symm q) = p q
    rw [p.apply_symm_apply, ih q hq]

private theorem nsShiftForwardRelabel (i : ℤ) :
    nsShift * Equiv.swap i (i + 1) * nsShift⁻¹ = Equiv.swap (i + 1) (i + 1 + 1) :=
  (Equiv.swap_apply_apply nsShift i (i + 1)).symm

private theorem nsShiftBackwardZero :
    nsShift⁻¹ * Equiv.swap (0 : ℤ) 1 * nsShift = Equiv.swap (-1 : ℤ) 0 := by
  have eq := (Equiv.swap_apply_apply nsShift⁻¹ (0 : ℤ) 1).symm
  rw [inv_inv] at eq
  have z : nsShift⁻¹ (0 : ℤ) = -1 := rfl
  have o : nsShift⁻¹ (1 : ℤ) = 0 := rfl
  rwa [z, o] at eq

private theorem nsShiftAdjacentOrders (i : ℤ) : orderOf (Equiv.swap i (i + 1)) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply orderOf_eq_prime
  · rw [pow_two, Equiv.swap_mul_self]
  · intro eq
    have e := congrArg (fun p : Equiv.Perm ℤ => p i) eq
    rw [Equiv.swap_apply_left] at e
    change i + 1 = i at e
    omega

private theorem nsShiftPositiveWordsPreserveNonnegative (p : Equiv.Perm ℤ)
    (hp : p ∈ Submonoid.closure nsShiftGenerators) : ∀ q : ℤ, 0 ≤ q → 0 ≤ p q := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases Set.mem_insert_iff.mp hp with rfl | h
    · intro q hq
      change 0 ≤ q + 1
      omega
    · obtain ⟨i, hi, rfl⟩ := h
      intro q hq
      by_cases e : q = i
      · subst q
        rw [Equiv.swap_apply_left]
        omega
      · by_cases f : q = i + 1
        · subst q
          rw [Equiv.swap_apply_right]
          exact hi
        · rwa [Equiv.swap_apply_of_ne_of_ne e f]
  | one => exact fun _ h => h
  | mul p s hp hs ip is =>
    intro q hq
    exact ip (s q) (is q hq)

-- grp.cosets.false-generator-test-without-inverses, second witness with involutions.
theorem integerShiftGeneratorTestCounterexampleWithInvolutions :
    nsShiftN ≤ nsShiftG ∧
    (∀ p ∈ nsShiftTranspositions, orderOf p = 2) ∧
    (∀ t ∈ nsShiftGenerators, ∀ p ∈ nsShiftTranspositions, t * p * t⁻¹ ∈ nsShiftN) ∧
    ¬ (nsShiftN.subgroupOf nsShiftG).Normal ∧ Infinite nsShiftN ∧
    Infinite (nsShiftG ⧸ nsShiftN.subgroupOf nsShiftG) ∧
    nsShift⁻¹ ∉ Submonoid.closure nsShiftGenerators := by
  have sub : nsShiftN ≤ nsShiftG := closure_mono (Set.subset_insert _ _)
  have σ : nsShift ∈ nsShiftG := subset_closure (Set.mem_insert _ _)
  have t01 : Equiv.swap (0 : ℤ) 1 ∈ nsShiftN := subset_closure ⟨0, le_rfl, rfl⟩
  have fails : nsShift⁻¹ * Equiv.swap (0 : ℤ) 1 * nsShift ∉ nsShiftN := by
    intro hp
    have fix := nsShiftNegativesFixed hp (-1) (by omega)
    rw [nsShiftBackwardZero, Equiv.swap_apply_left] at fix
    omega
  refine ⟨sub, ?_, ?_, nsNonNormalInGeneratedAmbient σ (sub t01) t01 fails, ?_, ?_, ?_⟩
  · rintro p ⟨i, _, rfl⟩
    exact nsShiftAdjacentOrders i
  · intro t ht p hp
    rcases Set.mem_insert_iff.mp ht with rfl | h
    · obtain ⟨i, hi, rfl⟩ := hp
      rw [nsShiftForwardRelabel]
      exact subset_closure ⟨i + 1, by omega, rfl⟩
    · exact nsShiftN.mul_mem (nsShiftN.mul_mem (subset_closure h) (subset_closure hp))
        (nsShiftN.inv_mem (subset_closure h))
  · let f : ℕ → nsShiftN := fun i =>
      ⟨Equiv.swap (2 * (i : ℤ)) (2 * i + 1), subset_closure ⟨2 * i, by omega, rfl⟩⟩
    apply Infinite.of_injective f
    intro i j e
    by_contra h
    have equality := congrArg (fun p : nsShiftN => p.val (2 * (i : ℤ))) e
    change Equiv.swap (2 * (i : ℤ)) (2 * i + 1) (2 * i) =
      Equiv.swap (2 * (j : ℤ)) (2 * j + 1) (2 * i) at equality
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at equality
    omega
  · apply nsGeneratedIndexInfiniteFromPowerSeparation nsShiftN nsShiftG nsShift σ
    intro m hm
    have fixed := nsShiftNegativesFixed hm (-1) (by omega)
    rw [nsShiftPower] at fixed
    omega
  · intro h
    have e := nsShiftPositiveWordsPreserveNonnegative _ h 0 le_rfl
    change 0 ≤ (-1 : ℤ) at e
    omega

end

section

open scoped Pointwise Matrix

variable {G : Type*} [Group G]

private def exerciseNSConj (g x : G) : G := g * x * g⁻¹
private def exerciseNSImage (g : G) (s : Set G) : Set G := exerciseNSConj g '' s

private theorem exerciseNSConjComp (g k x : G) :
    exerciseNSConj (g * k) x = exerciseNSConj g (exerciseNSConj k x) := by
  simp [exerciseNSConj, mul_inv_rev, mul_assoc]

private theorem exerciseNSImageComp (g k : G) (S : Set G) :
    exerciseNSImage (g * k) S = exerciseNSImage g (exerciseNSImage k S) := by
  simp only [exerciseNSImage, Set.image_image]
  congr 1
  funext x
  exact exerciseNSConjComp g k x

private theorem exerciseNSImageOne (S : Set G) : exerciseNSImage (1 : G) S = S := by
  have eq : exerciseNSConj (1 : G) = id := funext (fun x => by simp [exerciseNSConj])
  simp [exerciseNSImage, eq]

theorem exercise04BothContainments (S : Set G) (stay : ∀ g : G, exerciseNSImage g S ⊆ S) (g : G) :
    exerciseNSImage g S = S := by
  apply (stay g).antisymm
  have inverse := Set.image_mono (f := exerciseNSConj g) (stay g⁻¹)
  change exerciseNSImage g (exerciseNSImage g⁻¹ S) ⊆ exerciseNSImage g S at inverse
  rwa [← exerciseNSImageComp, mul_inv_cancel, exerciseNSImageOne] at inverse

theorem exercise05LeftCosetsAreRight (H : Subgroup G)
    (same : ∀ g : G, ∃ k : G, g • (H : Set G) = MulOpposite.op k • (H : Set G)) (g : G) :
    exerciseNSImage g (H : Set G) = H := by
  obtain ⟨k, A⟩ := same g
  have member : g ∈ g • (H : Set G) := by
    simpa only [mul_one] using mem_leftCoset (s := (H : Set G)) g H.one_mem
  rw [A] at member
  have C : MulOpposite.op k • (H : Set G) = MulOpposite.op g • (H : Set G) :=
    (rightCoset_eq_iff H).2 ((mem_rightCoset_iff k).mp member)
  have E := A.trans C
  have B := congrArg (Set.image (fun z : G => z * g⁻¹)) E
  change (fun z : G => z * g⁻¹) '' ((fun z : G => g * z) '' (H : Set G)) =
    (fun z : G => z * g⁻¹) '' ((fun z : G => z * g) '' (H : Set G)) at B
  rw [Set.image_image, Set.image_image] at B
  have cancel : (fun z : G => z * g * g⁻¹) = id := by funext z; simp
  change (fun z : G => g * z * g⁻¹) '' (H : Set G) = _
  simpa only [Function.comp_def, cancel, Set.image_id] using B

theorem exercise03NormalOfOrderTwoIsCentral (N : Subgroup G) (normal : N.Normal) (two : Nat.card N = 2) :
    ∀ x ∈ N, ∀ g : G, g * x = x * g := by
  obtain ⟨n, nonidentity, unique⟩ := (Nat.card_eq_two_iff' (1 : N)).mp two
  intro x hx g
  let y : N := ⟨x, hx⟩
  by_cases same : y = 1
  · have eq : x = 1 := congrArg Subtype.val same
    simp [eq]
  · have eq : y = n := unique _ same
    let conjugated : N := ⟨g * x * g⁻¹, normal.conj_mem x hx g⟩
    have nontrivial : conjugated ≠ 1 := by
      intro h
      have e : g * x * g⁻¹ = 1 := congrArg Subtype.val h
      have undo := congrArg (exerciseNSConj g⁻¹) e
      change exerciseNSConj g⁻¹ (exerciseNSConj g x) = exerciseNSConj g⁻¹ 1 at undo
      rw [← exerciseNSConjComp, inv_mul_cancel] at undo
      apply same
      have raw : x = 1 := by simpa [exerciseNSConj] using undo
      exact Subtype.ext raw
    have fix : conjugated = y := (unique _ nontrivial).trans eq.symm
    have raw : g * x * g⁻¹ = x := congrArg Subtype.val fix
    have right := congrArg (· * g) raw
    rwa [inv_mul_cancel_right] at right

theorem exercise10NormalClosureOfInvariantSet (C : Set G)
    (invariant : ∀ g : G, exerciseNSImage g C ⊆ C) : (Subgroup.closure C).Normal where
  conj_mem x hx g := by
    let f := (MulAut.conj g).toMonoidHom
    have mem : f x ∈ (Subgroup.closure C).map f := ⟨x, hx, rfl⟩
    rw [MonoidHom.map_closure] at mem
    exact Subgroup.closure_mono (invariant g) mem

theorem exercise10OrderAndSquareClosures (n : ℕ) :
    (Subgroup.closure {x : G | orderOf x = n}).Normal ∧
    (Subgroup.closure (Set.range fun x : G => x ^ 2)).Normal := by
  constructor
  · apply exercise10NormalClosureOfInvariantSet
    rintro g _ ⟨x, hx, rfl⟩
    change orderOf x = n at hx
    change orderOf ((MulAut.conj g) x) = n
    exact (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x).trans hx
  · apply exercise10NormalClosureOfInvariantSet
    rintro g _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(MulAut.conj g) x, (map_pow (MulAut.conj g).toMonoidHom x 2).symm⟩

private def exerciseNSFinsetSubgroup {M : Type*} [Group M] (S : Finset M) (unit : 1 ∈ S)
    (mul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) (inv : ∀ a, a ∈ S → a⁻¹ ∈ S) : Subgroup M where
  carrier := S
  one_mem' := unit
  mul_mem' := mul _ _
  inv_mem' := inv _

private def exerciseNSClass {M : Type*} [Group M] [DecidableEq M] [Fintype M] (a : M) : Finset M :=
  Finset.univ.image (fun g => exerciseNSConj g a)

private def exerciseNSSubgroupLists (M : Type*) [Group M] [DecidableEq M] [Fintype M] :
    Finset (Finset M) :=
  Finset.univ.powerset.filter fun S => 1 ∈ S ∧ S * S ⊆ S ∧ S⁻¹ ⊆ S

private def exerciseNSNormalLists (M : Type*) [Group M] [DecidableEq M] [Fintype M] :
    Finset (Finset M) :=
  (exerciseNSSubgroupLists M).filter fun S => S.biUnion exerciseNSClass = S

private theorem exerciseNSFinsetRep {M : Type*} [Group M] [DecidableEq M] [Fintype M]
    (H : Subgroup M) :
    ∃ S : Finset M, (H : Set M) = S ∧ S ∈ exerciseNSSubgroupLists M ∧
      (H.Normal ↔ S ∈ exerciseNSNormalLists M) := by
  classical
  let S := (Set.toFinite (H : Set M)).toFinset
  have rep : (H : Set M) = S := by simp [S]
  have sub : S ∈ exerciseNSSubgroupLists M := by
    simp only [exerciseNSSubgroupLists, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.mem_coe.mp (rep ▸ H.one_mem)
    · intro a ha
      rw [← Finset.mem_coe, Finset.coe_mul, ← rep] at ha
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp ha
      exact Finset.mem_coe.mp (rep ▸ H.mul_mem hx hy)
    · intro a ha
      rw [← Finset.mem_coe, Finset.coe_inv, ← rep] at ha
      have aa : a ∈ H := by simpa only [inv_inv] using H.inv_mem (show a⁻¹ ∈ H from ha)
      exact Finset.mem_coe.mp (rep ▸ aa)
  refine ⟨S, rep, sub, ?_⟩
  simp only [exerciseNSNormalLists, Finset.mem_filter, sub, true_and]
  constructor
  · intro hn
    ext x
    constructor
    · intro h
      obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp h
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
      have ha' : a ∈ H := by change a ∈ (H : Set M); rw [rep]; exact ha
      exact Finset.mem_coe.mp (rep ▸ hn.conj_mem a ha' g)
    · intro h
      exact Finset.mem_biUnion.mpr ⟨x, h, Finset.mem_image.mpr
        ⟨1, Finset.mem_univ _, by simp [exerciseNSConj]⟩⟩
  · intro union
    refine ⟨fun a ha g => ?_⟩
    have ha' : a ∈ S := Finset.mem_coe.mp (rep ▸ ha)
    have mem : exerciseNSConj g a ∈ S.biUnion exerciseNSClass :=
      Finset.mem_biUnion.mpr ⟨a, ha', Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩⟩
    rw [union] at mem
    change exerciseNSConj g a ∈ (H : Set M)
    rw [rep]
    exact mem

private abbrev Exercise01S3 := Equiv.Perm (Fin 3)
private abbrev exercise01t12 : Exercise01S3 := Equiv.swap 0 1
private abbrev exercise01t13 : Exercise01S3 := Equiv.swap 0 2
private abbrev exercise01t23 : Exercise01S3 := Equiv.swap 1 2
private abbrev exercise01c : Exercise01S3 := exercise01t12 * exercise01t23

private def exercise01A : Finset Exercise01S3 := {1, exercise01c, exercise01c⁻¹}
private def exercise01SubgroupLists : Finset (Finset Exercise01S3) :=
  {{1}, {1, exercise01t12}, {1, exercise01t13}, {1, exercise01t23}, exercise01A, Finset.univ}
private def exercise01NormalLists : Finset (Finset Exercise01S3) := {{1}, exercise01A, Finset.univ}

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem exercise01SymmetricThreeClassesAndSubgroups :
    exerciseNSClass (1 : Exercise01S3) = {1} ∧
    exerciseNSClass exercise01t12 = {exercise01t12, exercise01t13, exercise01t23} ∧
    exerciseNSClass exercise01c = {exercise01c, exercise01c⁻¹} ∧
    exerciseNSSubgroupLists Exercise01S3 = exercise01SubgroupLists ∧
    exerciseNSNormalLists Exercise01S3 = exercise01NormalLists ∧
    exercise01SubgroupLists.card = 6 ∧ exercise01NormalLists.card = 3 ∧
    exerciseNSConj exercise01t13 exercise01t12 = exercise01t23 := by decide

theorem exercise01NormalSymmetricThree (H : Subgroup Exercise01S3) :
    ∃ S ∈ exercise01SubgroupLists, (H : Set Exercise01S3) = S ∧
      (H.Normal ↔ S ∈ exercise01NormalLists) := by
  obtain ⟨S, rep, sub, normal⟩ := exerciseNSFinsetRep H
  obtain ⟨_, _, _, subs, normals, _, _⟩ := exercise01SymmetricThreeClassesAndSubgroups
  exact ⟨S, subs ▸ sub, rep, normals ▸ normal⟩

private abbrev Exercise02D4 := DihedralGroup 4
private abbrev exercise02r : Exercise02D4 := DihedralGroup.r 1
private abbrev exercise02s : Exercise02D4 := DihedralGroup.sr 0
private abbrev exercise02r2 : Exercise02D4 := exercise02r ^ 2
private abbrev exercise02rs : Exercise02D4 := exercise02r * exercise02s
private abbrev exercise02r2s : Exercise02D4 := exercise02r ^ 2 * exercise02s
private abbrev exercise02r3s : Exercise02D4 := exercise02r ^ 3 * exercise02s

private def exercise02NormalD4 : Finset (Finset Exercise02D4) :=
  {{1}, {1, exercise02r2}, {1, exercise02r, exercise02r2, exercise02r ^ 3},
    {1, exercise02r2, exercise02s, exercise02r2s},
    {1, exercise02r2, exercise02rs, exercise02r3s}, Finset.univ}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
theorem exercise02DihedralFourNormalLists :
    exerciseNSClass (1 : Exercise02D4) = {1} ∧
    exerciseNSClass exercise02r2 = {exercise02r2} ∧
    exerciseNSClass exercise02r = {exercise02r, exercise02r ^ 3} ∧
    exerciseNSClass exercise02s = {exercise02s, exercise02r2s} ∧
    exerciseNSClass exercise02rs = {exercise02rs, exercise02r3s} ∧
    exerciseNSNormalLists Exercise02D4 = exercise02NormalD4 ∧
    exercise02NormalD4.card = 6 ∧
    exerciseNSConj exercise02r exercise02s = exercise02r2s ∧
    exerciseNSConj exercise02r exercise02rs = exercise02r3s := by decide

theorem exercise02DihedralFourNormal (H : Subgroup Exercise02D4) :
    ∃ S : Finset Exercise02D4, (H : Set Exercise02D4) = S ∧
      (H.Normal ↔ S ∈ exercise02NormalD4) := by
  obtain ⟨S, rep, _, normal⟩ := exerciseNSFinsetRep H
  obtain ⟨_, _, _, _, _, normals, _, _⟩ := exercise02DihedralFourNormalLists
  exact ⟨S, rep, normals ▸ normal⟩

private abbrev Exercise02Q8 := QuaternionGroup 2
private abbrev exercise02z : Exercise02Q8 := QuaternionGroup.a 2
private abbrev exercise02i : Exercise02Q8 := QuaternionGroup.a 1
private abbrev exercise02j : Exercise02Q8 := QuaternionGroup.xa 0
private abbrev exercise02k : Exercise02Q8 := exercise02i * exercise02j

private def exercise02QuaternionLists : Finset (Finset Exercise02Q8) :=
  {{1}, {1, exercise02z}, {1, exercise02z, exercise02i, exercise02z * exercise02i},
    {1, exercise02z, exercise02j, exercise02z * exercise02j},
    {1, exercise02z, exercise02k, exercise02z * exercise02k}, Finset.univ}

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 20000 in
theorem exercise02QuaternionNormalLists :
    exerciseNSClass (1 : Exercise02Q8) = {1} ∧
    exerciseNSClass exercise02z = {exercise02z} ∧
    exerciseNSClass exercise02i = {exercise02i, exercise02z * exercise02i} ∧
    exerciseNSClass exercise02j = {exercise02j, exercise02z * exercise02j} ∧
    exerciseNSClass exercise02k = {exercise02k, exercise02z * exercise02k} ∧
    exerciseNSSubgroupLists Exercise02Q8 = exercise02QuaternionLists ∧
    exerciseNSNormalLists Exercise02Q8 = exercise02QuaternionLists ∧
    exercise02QuaternionLists.card = 6 := by decide

theorem exercise02QuaternionAllNormal (H : Subgroup Exercise02Q8) : H.Normal := by
  obtain ⟨S, _, s, membership⟩ := exerciseNSFinsetRep H
  obtain ⟨_, _, _, _, _, subs, normals, _⟩ := exercise02QuaternionNormalLists
  exact membership.mpr (normals.symm ▸ (subs ▸ s))

theorem exercise03QuaternionNotAbelian :
    (∀ H : Subgroup Exercise02Q8, H.Normal) ∧ exercise02i * exercise02j = exercise02k ∧
    exercise02j * exercise02i = exercise02z * exercise02k ∧
    exercise02k ≠ exercise02z * exercise02k :=
  ⟨exercise02QuaternionAllNormal, rfl, by decide, by decide⟩

theorem exercise03AlternatingNormalNotCentral :
    let A := alternatingGroup (Fin 3)
    A.Normal ∧ exercise01c ∈ A ∧ (∀ x y : A, x * y = y * x) ∧
      exercise01t12 * exercise01c = exercise01t23 ∧
      exercise01c * exercise01t12 = exercise01t13 ∧ exercise01t23 ≠ exercise01t13 := by
  dsimp only
  refine ⟨inferInstance, Equiv.Perm.mem_alternatingGroup.mpr (by decide), ?_, by decide, by decide, by decide⟩
  intro x y
  have tests : ∀ a b : Exercise01S3,
      Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b = b * a := by decide
  exact Subtype.ext (tests x.val y.val (Equiv.Perm.mem_alternatingGroup.mp x.property)
    (Equiv.Perm.mem_alternatingGroup.mp y.property))

private abbrev Exercise06S4 := Equiv.Perm (Fin 4)
private abbrev exercise06a : Exercise06S4 := Equiv.swap 0 1 * Equiv.swap 2 3
private abbrev exercise06b : Exercise06S4 := Equiv.swap 0 2 * Equiv.swap 1 3
private abbrev exercise06c : Exercise06S4 := Equiv.swap 0 3 * Equiv.swap 1 2
private abbrev exercise06t : Exercise06S4 := Equiv.swap 0 1
private abbrev exercise06r : Exercise06S4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def exercise06List : Finset Exercise06S4 := {1, exercise06a, exercise06b, exercise06c}
private def exercise06Klein : Subgroup Exercise06S4 :=
  exerciseNSFinsetSubgroup exercise06List (by decide) (by decide) (by decide)

theorem exercise06KleinClass :
    exerciseNSClass exercise06a = {exercise06a, exercise06b, exercise06c} ∧ exercise06Klein.Normal := by
  have cls : exerciseNSClass exercise06a = {exercise06a, exercise06b, exercise06c} := by decide
  refine ⟨cls, ⟨fun x hx g => ?_⟩⟩
  change x ∈ exercise06List at hx
  change exerciseNSConj g x ∈ exercise06List
  simp only [exercise06List, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | eq
  · simp [exerciseNSConj, exercise06List]
  · have inClass : x ∈ exerciseNSClass exercise06a := by
      rw [cls]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using eq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp inClass
    rw [← exerciseNSConjComp]
    have mem : exerciseNSConj (g * p) exercise06a ∈ exerciseNSClass exercise06a :=
      Finset.mem_image.mpr ⟨g * p, Finset.mem_univ _, rfl⟩
    rw [cls] at mem
    exact Finset.mem_insert_of_mem mem

theorem exercise06NamedGenerators :
    Subgroup.closure ({exercise06t, exercise06r} : Set Exercise06S4) = ⊤ ∧
    Subgroup.closure ({exercise06a, exercise06b} : Set Exercise06S4) = exercise06Klein ∧
    exerciseNSConj exercise06t exercise06a = exercise06a ∧
    exerciseNSConj exercise06t exercise06b = exercise06c ∧
    exerciseNSConj exercise06r exercise06a = exercise06c ∧
    exerciseNSConj exercise06r exercise06b = exercise06b := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · let J := Subgroup.closure ({exercise06t, exercise06r} : Set Exercise06S4)
    have t : exercise06t ∈ J := Subgroup.subset_closure (by simp)
    have r : exercise06r ∈ J := Subgroup.subset_closure (by simp)
    have stable {a p : Exercise06S4} (ha : a ∈ J) (hp : p ∈ J) : exerciseNSConj a p ∈ J :=
      J.mul_mem (J.mul_mem ha hp) (J.inv_mem ha)
    have t12 : Equiv.swap (1 : Fin 4) 2 ∈ J := by
      rw [← show exerciseNSConj exercise06r exercise06t = Equiv.swap 1 2 by decide]
      exact stable r t
    have t23 : Equiv.swap (2 : Fin 4) 3 ∈ J := by
      rw [← show exerciseNSConj exercise06r (Equiv.swap 1 2) = Equiv.swap 2 3 by decide]
      exact stable r t12
    have t03 : Equiv.swap (0 : Fin 4) 3 ∈ J := by
      rw [← show exerciseNSConj exercise06r (Equiv.swap 2 3) = Equiv.swap 0 3 by decide]
      exact stable r t23
    have t02 : Equiv.swap (0 : Fin 4) 2 ∈ J := by
      rw [← show exerciseNSConj (Equiv.swap 1 2 : Exercise06S4) exercise06t = Equiv.swap 0 2 by decide]
      exact stable t12 t
    have t13 : Equiv.swap (1 : Fin 4) 3 ∈ J := by
      rw [← show exerciseNSConj (Equiv.swap 2 3 : Exercise06S4) (Equiv.swap 1 2) = Equiv.swap 1 3 by decide]
      exact stable t23 t12
    change J = ⊤
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
    apply (Subgroup.closure_le _).mpr
    rintro p ⟨i, j, _, rfl⟩
    fin_cases i <;> fin_cases j
    all_goals first
      | exact t
      | exact t12
      | exact t23
      | exact t03
      | exact t02
      | exact t13
      | rwa [Equiv.swap_comm]
      | rw [Equiv.swap_self]; change (1 : Exercise06S4) ∈ J; exact J.one_mem
  · let J := Subgroup.closure ({exercise06a, exercise06b} : Set Exercise06S4)
    have a : exercise06a ∈ J := Subgroup.subset_closure (by simp)
    have b : exercise06b ∈ J := Subgroup.subset_closure (by simp)
    have c : exercise06c ∈ J := (by decide : exercise06a * exercise06b = exercise06c) ▸ J.mul_mem a b
    apply le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
    · intro x hx
      rcases hx with rfl | (rfl : x = exercise06b) <;> change _ ∈ exercise06List <;> decide
    · intro x hx
      change x ∈ exercise06List at hx
      simp only [exercise06List, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact J.one_mem
      · exact a
      · exact b
      · exact c

private theorem exercise06NormalOfGenerators [Finite G] (S T : Set G)
    (generate : Subgroup.closure T = ⊤)
    (checks : ∀ t ∈ T, ∀ s ∈ S, exerciseNSConj t s ∈ Subgroup.closure S) :
    (Subgroup.closure S).Normal := by
  let H := Subgroup.closure S
  have stable (g) (hg : g ∈ T) : exerciseNSImage g (H : Set G) = H := by
    let f := (MulAut.conj g).toMonoidHom
    have containment : exerciseNSImage g (H : Set G) ⊆ H := by
      intro x hx
      have mapMem : x ∈ H.map f := hx
      rw [show H.map f = Subgroup.closure (exerciseNSImage g S) by exact MonoidHom.map_closure f S] at mapMem
      have incl : Subgroup.closure (exerciseNSImage g S) ≤ H := (Subgroup.closure_le _).mpr
        (by rintro _ ⟨s, hs, rfl⟩; exact checks g hg s hs)
      exact incl mapMem
    apply Set.eq_of_subset_of_ncard_le containment
    have inj : Function.Injective (exerciseNSConj g) := (MulAut.conj g).injective
    rw [exerciseNSImage, inj.injOn.ncard_image]
  have contained : T ⊆ (Subgroup.normalizer (H : Set G) : Set G) := by
    intro g hg
    apply (Subgroup.mem_normalizer_iff).mpr
    intro x
    change x ∈ (H : Set G) ↔ exerciseNSConj g x ∈ (H : Set G)
    constructor
    · intro hx
      rw [← stable g hg]
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← stable g hg] at hx
      obtain ⟨y, hy, eq⟩ := hx
      exact (MulAut.conj g).injective eq ▸ hy
  have all := (Subgroup.closure_le _).mpr contained
  rw [generate, top_le_iff] at all
  exact ⟨fun x hx g => by
    have ng : g ∈ Subgroup.normalizer (H : Set G) := all ▸ Subgroup.mem_top g
    exact ((Subgroup.mem_normalizer_iff.mp ng) x).mp hx⟩

theorem exercise06KleinNormalByNamedGenerators : exercise06Klein.Normal := by
  obtain ⟨gen, v, ta, tb, ra, rb⟩ := exercise06NamedGenerators
  rw [← v]
  apply exercise06NormalOfGenerators _ _ gen
  intro t ht a ha
  rw [v]
  rcases ht with rfl | (rfl : t = exercise06r) <;> rcases ha with rfl | (rfl : a = exercise06b)
  · rw [ta]; exact (by decide : exercise06a ∈ exercise06List)
  · rw [tb]; exact (by decide : exercise06c ∈ exercise06List)
  · rw [ra]; exact (by decide : exercise06c ∈ exercise06List)
  · rw [rb]; exact (by decide : exercise06b ∈ exercise06List)

theorem exercise10SymmetricFourSquares :
    Set.range (fun p : Exercise06S4 => p ^ 2) = (alternatingGroup (Fin 4) : Set Exercise06S4) ∧
    Subgroup.closure (Set.range fun p : Exercise06S4 => p ^ 2) = alternatingGroup (Fin 4) ∧
    (Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3 : Exercise06S4) ^ 2 = exercise06a ∧
    exercise06r ^ 2 = exercise06b ∧
    (Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2 : Exercise06S4) ^ 2 = exercise06c := by
  have same : Set.range (fun p : Exercise06S4 => p ^ 2) = (alternatingGroup (Fin 4) : Set Exercise06S4) := by
    ext x
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    exact (by decide : ∀ p : Exercise06S4, (∃ q : Exercise06S4, q ^ 2 = p) ↔ p.sign = 1) x
  exact ⟨same, by rw [same, Subgroup.closure_eq], by decide, by decide, by decide⟩

theorem exercise10DihedralFourSquaresAndInvolutions :
    Set.range (fun d : Exercise02D4 => d ^ 2) = {1, exercise02r2} ∧
    Subgroup.closure (Set.range fun d : Exercise02D4 => d ^ 2) = Subgroup.zpowers exercise02r2 ∧
    {x : Exercise02D4 | orderOf x = 2} = {exercise02r2, exercise02s, exercise02rs, exercise02r2s, exercise02r3s} ∧
    Subgroup.closure {x : Exercise02D4 | orderOf x = 2} = ⊤ := by
  have squares : Set.range (fun d : Exercise02D4 => d ^ 2) = {1, exercise02r2} := by
    ext x
    change (∃ q : Exercise02D4, q ^ 2 = x) ↔ x = 1 ∨ x = exercise02r2
    exact (by decide : ∀ p : Exercise02D4, (∃ q : Exercise02D4, q ^ 2 = p) ↔ p = 1 ∨ p = exercise02r2) x
  have orders : {x : Exercise02D4 | orderOf x = 2} =
      {exercise02r2, exercise02s, exercise02rs, exercise02r2s, exercise02r3s} := by
    ext x
    change orderOf x = 2 ↔ x = exercise02r2 ∨ x = exercise02s ∨ x = exercise02rs ∨
      x = exercise02r2s ∨ x = exercise02r3s
    rw [orderOf_eq_prime_iff]
    exact (by decide : ∀ a : Exercise02D4, (a ^ 2 = 1 ∧ a ≠ 1) ↔
      a = exercise02r2 ∨ a = exercise02s ∨ a = exercise02rs ∨ a = exercise02r2s ∨ a = exercise02r3s) x
  refine ⟨squares, ?_, orders, ?_⟩
  · rw [squares, Subgroup.zpowers_eq_closure]
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      intro x hx
      rcases hx with rfl | (rfl : x = exercise02r2)
      · exact (Subgroup.closure _).one_mem
      · exact Subgroup.subset_closure rfl
    · exact Subgroup.closure_mono (by intro x hx; exact Or.inr hx)
  · let N := Subgroup.closure {x : Exercise02D4 | orderOf x = 2}
    have s : exercise02s ∈ N := Subgroup.subset_closure (by rw [orders]; simp)
    have rs : exercise02rs ∈ N := Subgroup.subset_closure (by rw [orders]; simp)
    have r : exercise02r ∈ N := (by decide : exercise02rs * exercise02s = exercise02r) ▸ N.mul_mem rs s
    apply (Subgroup.eq_top_iff' _).mpr
    intro x
    have rotations (k : ZMod 4) : DihedralGroup.r k ∈ N := by
      rw [← ZMod.natCast_zmod_val k, ← DihedralGroup.r_one_pow]
      exact N.pow_mem r _
    cases x with
    | r k => exact rotations k
    | sr k => simpa only [DihedralGroup.sr_mul_r, zero_add] using N.mul_mem s (rotations k)


private def exerciseClassSelection {M : Type*} [Group M] [DecidableEq M] [Fintype M]
    {k : ℕ} (rep : Fin k → M) (pick : Fin k → Bool) : Finset M :=
  insert 1 (Finset.univ.biUnion (fun i => if pick i then exerciseNSClass (rep i) else ∅))

private theorem exerciseNormalCarrierByClassSelection {M : Type*} [Group M] [DecidableEq M] [Fintype M]
    {k : ℕ} (rep : Fin k → M)
    (covers : exerciseClassSelection rep (fun _ => true) = Finset.univ)
    (H : Subgroup M) (normal : H.Normal) :
    ∃ pick : Fin k → Bool, (H : Set M) = (exerciseClassSelection rep pick : Set M) := by
  classical
  let pick : Fin k → Bool := fun i => decide (rep i ∈ H)
  refine ⟨pick, ?_⟩
  have membership (i : Fin k) {p : M} (hp : p ∈ exerciseNSClass (rep i)) :
      p ∈ H ↔ rep i ∈ H := by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
    constructor
    · intro h
      simpa [exerciseNSConj, mul_assoc] using normal.conj_mem _ h g⁻¹
    · intro h
      exact normal.conj_mem _ h g
  ext p
  constructor
  · intro hp
    have hc : p ∈ exerciseClassSelection rep (fun _ => true) := by rw [covers]; exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Finset.mem_insert_self _ _
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc
      have hi' : p ∈ exerciseNSClass (rep i) := by simpa using hi
      have selected : pick i = true := decide_eq_true ((membership i hi').mp hp)
      exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [selected] using hi'⟩)
  · intro hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact H.one_mem
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      cases hm : pick i
      · simp [hm] at hi
      · have hi' : p ∈ exerciseNSClass (rep i) := by simpa [hm] using hi
        exact (membership i hi').mpr (of_decide_eq_true hm)

private theorem exerciseCardOfSelectedCarrier {M : Type*} [Group M] [DecidableEq M]
    (H : Subgroup M) (S : Finset M) (e : (H : Set M) = S) : Nat.card H = S.card := by
  change Nat.card ↥(H : Set M) = _
  rw [e]
  change Nat.card S = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private abbrev Exercise07A4 := alternatingGroup (Fin 4)

private def exercise07Rep (i : Fin 3) : Exercise07A4 :=
  let p : Exercise06S4 := ![exercise06a, exercise06t * Equiv.swap 1 2,
    Equiv.swap 1 2 * exercise06t] i
  ⟨p, Equiv.Perm.mem_alternatingGroup.mpr
    (by fin_cases i <;> decide)⟩

private def exercise07Sum (m : Fin 3 → Bool) : ℕ :=
  1 + (if m 0 then 3 else 0) + (if m 1 then 4 else 0) + (if m 2 then 4 else 0)

private def exercise07Klein : Subgroup Exercise07A4 :=
  exercise06Klein.comap (alternatingGroup (Fin 4)).subtype

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 15000 in
theorem exercise07NormalOrderCandidates :
    List.ofFn (fun i => (exerciseNSClass (exercise07Rep i)).card) = [3, 4, 4] ∧
    (∀ m : Fin 3 → Bool, (exerciseClassSelection exercise07Rep m).card = exercise07Sum m) ∧
    Finset.univ.image exercise07Sum = {1, 4, 5, 8, 9, 12} ∧
    (∀ m : Fin 3 → Bool, exercise07Sum m ∣ 12 →
      m = ![false, false, false] ∨ m = ![true, false, false] ∨ m = ![true, true, true]) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 15000 in
theorem exercise07AlternatingFourNormals (H : Subgroup Exercise07A4) :
    H.Normal ↔ H = ⊥ ∨ H = exercise07Klein ∨ H = ⊤ := by
  have all : exerciseClassSelection exercise07Rep (fun _ => true) = Finset.univ := by decide
  constructor
  · intro normal
    obtain ⟨mask, carrier⟩ := exerciseNormalCarrierByClassSelection exercise07Rep all H normal
    have dvd := H.card_subgroup_dvd_card
    have size : Nat.card Exercise07A4 = 12 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [size, exerciseCardOfSelectedCarrier H _ carrier, exercise07NormalOrderCandidates.2.1 mask] at dvd
    rcases exercise07NormalOrderCandidates.2.2.2 mask dvd with e | e | e
    · left
      apply SetLike.coe_injective
      rw [carrier, e, show exerciseClassSelection exercise07Rep ![false, false, false] = {1} by decide]
      simp
    · right; left
      apply SetLike.coe_injective
      rw [carrier, e]
      exact Set.ext (by decide : ∀ a : Exercise07A4,
        a ∈ exerciseClassSelection exercise07Rep ![true, false, false] ↔ a.val ∈ exercise06List)
    · right; right
      apply SetLike.coe_injective
      rw [carrier, e, show exerciseClassSelection exercise07Rep ![true, true, true] = Finset.univ by decide]
      simp
  · rintro (rfl | rfl | rfl)
    · infer_instance
    · exact exercise06KleinNormalByNamedGenerators.comap (alternatingGroup (Fin 4)).subtype
    · infer_instance

private abbrev Exercise08A5 := alternatingGroup (Fin 5)
private abbrev Exercise08Perm := Equiv.Perm (Fin 5)
private abbrev exercise08FiveCycle : Exercise08Perm :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
private def exercise08Rep (i : Fin 4) : Exercise08A5 :=
  let p : Exercise08Perm := ![Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 1 2, exercise08FiveCycle, exercise08FiveCycle ^ 2] i
  ⟨p, Equiv.Perm.mem_alternatingGroup.mpr (by fin_cases i <;> decide)⟩

private def exercise08Sum (m : Fin 4 → Bool) : ℕ :=
  1 + (if m 0 then 15 else 0) + (if m 1 then 20 else 0) +
    (if m 2 then 12 else 0) + (if m 3 then 12 else 0)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 20000 in
theorem exercise08NormalOrderCandidates :
    List.ofFn (fun i => (exerciseNSClass (exercise08Rep i)).card) = [15, 20, 12, 12] ∧
    (∀ m : Fin 4 → Bool, (exerciseClassSelection exercise08Rep m).card = exercise08Sum m) ∧
    Finset.univ.image exercise08Sum = {1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60} ∧
    (∀ m : Fin 4 → Bool, exercise08Sum m ∣ 60 →
      m = ![false, false, false, false] ∨ m = ![true, true, true, true]) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 20000 in
theorem exercise08AlternatingFiveNormals (H : Subgroup Exercise08A5) :
    H.Normal ↔ H = ⊥ ∨ H = ⊤ := by
  have all : exerciseClassSelection exercise08Rep (fun _ => true) = Finset.univ := by decide
  constructor
  · intro normal
    obtain ⟨mask, carrier⟩ := exerciseNormalCarrierByClassSelection exercise08Rep all H normal
    have dvd := H.card_subgroup_dvd_card
    have size : Nat.card Exercise08A5 = 60 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [size, exerciseCardOfSelectedCarrier H _ carrier, exercise08NormalOrderCandidates.2.1 mask] at dvd
    rcases exercise08NormalOrderCandidates.2.2.2 mask dvd with e | e
    · left
      apply SetLike.coe_injective
      rw [carrier, e, show exerciseClassSelection exercise08Rep ![false, false, false, false] = {1} by decide]
      simp
    · right
      apply SetLike.coe_injective
      rw [carrier, e, show exerciseClassSelection exercise08Rep ![true, true, true, true] = Finset.univ by decide]
      simp
  · rintro (rfl | rfl) <;> infer_instance


section MatrixExercise

open Matrix

private abbrev Exercise09GL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℚ

private def exercise09Diagonal {n : ℕ} (X : Exercise09GL n) : Prop :=
  ∀ i j, i ≠ j → (X : Matrix (Fin n) (Fin n) ℚ) i j = 0

private def exercise09Upper {n : ℕ} (X : Exercise09GL n) : Prop :=
  ∀ i j, j < i → (X : Matrix (Fin n) (Fin n) ℚ) i j = 0

private def exercise09Orthogonal {n : ℕ} (X : Exercise09GL n) : Prop :=
  let A : Matrix (Fin n) (Fin n) ℚ := X
  A * Aᵀ = 1

theorem exercise09ScalarsNormal (n : ℕ) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) (R := ℚ)).range.Normal := by
  constructor
  intro X hx P
  obtain ⟨a, rfl⟩ := hx
  let e := Matrix.GeneralLinearGroup.scalar (Fin n) (R := ℚ)
  refine ⟨a, ?_⟩
  change e a = P * e a * P⁻¹
  rw [← Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, mul_inv_cancel, mul_one]

theorem exercise09SpecialLinearNormal (n : ℕ) :
    (Matrix.SpecialLinearGroup.toGL :
      Matrix.SpecialLinearGroup (Fin n) ℚ →* Exercise09GL n).range.Normal := by
  rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
  constructor
  intro X hx P
  let D : Exercise09GL n →* ℚˣ := Matrix.GeneralLinearGroup.det
  change D X = 1 at hx
  change D (P * X * P⁻¹) = 1
  simp [hx]

private def exercise09Block (m : ℕ) (X : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix (Fin (2 + m)) (Fin (2 + m)) ℚ :=
  reindexAlgEquiv ℚ ℚ finSumFinEquiv
    (fromBlocks X 0 0 (1 : Matrix (Fin m) (Fin m) ℚ))

private theorem exercise09BlockMul (m : ℕ) (X Y : Matrix (Fin 2) (Fin 2) ℚ) :
    exercise09Block m (X * Y) = exercise09Block m X * exercise09Block m Y := by
  rw [exercise09Block, exercise09Block, exercise09Block, ← map_mul]
  congr 1
  rw [fromBlocks_multiply]
  simp

private theorem exercise09BlockOne (m : ℕ) :
    exercise09Block m (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  rw [exercise09Block, fromBlocks_one, map_one]

private theorem exercise09BlockTranspose (m : ℕ) (X : Matrix (Fin 2) (Fin 2) ℚ) :
    (exercise09Block m X)ᵀ = exercise09Block m Xᵀ := by
  have tr : (fromBlocks X 0 0 (1 : Matrix (Fin m) (Fin m) ℚ))ᵀ =
      fromBlocks Xᵀ 0 0 (1 : Matrix (Fin m) (Fin m) ℚ) := by
    rw [fromBlocks_transpose]
    simp
  ext i j
  exact congrArg (fun M => M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) tr

private theorem exercise09BlockEntry (m : ℕ) (X : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) :
    exercise09Block m X (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = X i j := by
  simp [exercise09Block, reindex, submatrix]

private def exercise09MatrixUnit (X Y : Matrix (Fin 2) (Fin 2) ℚ) (hXY : X * Y = 1)
    (hYX : Y * X = 1) : Exercise09GL 2 :=
  ⟨X, Y, hXY, hYX⟩

private def exercise09Embed (m : ℕ) : Exercise09GL 2 →* Exercise09GL (2 + m) :=
  Units.map {
    toFun := exercise09Block m
    map_one' := exercise09BlockOne m
    map_mul' := exercise09BlockMul m }

private theorem exercise09EmbedDiagonal (m : ℕ) (X : Exercise09GL 2)
    (diag : exercise09Diagonal X) : exercise09Diagonal (exercise09Embed m X) := by
  intro i j ne
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  change exercise09Block m X (finSumFinEquiv i) (finSumFinEquiv j) = 0
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      rw [exercise09BlockEntry]
      exact diag a b (by simpa using ne)
    | inr b => simp [exercise09Block, reindex, submatrix]
  | inr a =>
    cases j with
    | inl b => simp [exercise09Block, reindex, submatrix]
    | inr b =>
      have ab : a ≠ b := by simpa using ne
      simp [exercise09Block, reindex, submatrix, ab]

private theorem exercise09EmbedUpper (m : ℕ) (X : Exercise09GL 2)
    (upper : exercise09Upper X) : exercise09Upper (exercise09Embed m X) := by
  intro i j lt
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  change exercise09Block m X (finSumFinEquiv i) (finSumFinEquiv j) = 0
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      rw [exercise09BlockEntry]
      apply upper
      exact lt
    | inr b => simp [exercise09Block, reindex, submatrix]
  | inr a =>
    cases j with
    | inl b => simp [exercise09Block, reindex, submatrix]
    | inr b =>
      have ab : a ≠ b := fun h => by subst b; exact (lt_irrefl _) lt
      simp [exercise09Block, reindex, submatrix, ab]

private theorem exercise09EmbedOrthogonal (m : ℕ) (X : Exercise09GL 2)
    (ortho : exercise09Orthogonal X) : exercise09Orthogonal (exercise09Embed m X) := by
  change exercise09Block m X * (exercise09Block m X)ᵀ = 1
  rw [exercise09BlockTranspose, ← exercise09BlockMul, show
    (X : Matrix (Fin 2) (Fin 2) ℚ) * (X : Matrix (Fin 2) (Fin 2) ℚ)ᵀ = 1 from ortho,
    exercise09BlockOne]

private def exercise09Shear : Exercise09GL 2 :=
  exercise09MatrixUnit !![1, 1; 0, 1] !![1, -1; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
private def exercise09Stretch : Exercise09GL 2 :=
  exercise09MatrixUnit !![1, 0; 0, 2] !![1, 0; 0, 1 / 2]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
private def exercise09Swap : Exercise09GL 2 :=
  exercise09MatrixUnit !![0, 1; 1, 0] !![0, 1; 1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
private def exercise09DoubleFirst : Exercise09GL 2 :=
  exercise09MatrixUnit !![2, 0; 0, 1] !![1 / 2, 0; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
private def exercise09QuarterTurn : Exercise09GL 2 :=
  exercise09MatrixUnit !![0, -1; 1, 0] !![0, 1; -1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])

private theorem exercise09DiagonalCounterexample (m : ℕ) :
    ∃ (P X : Exercise09GL (2 + m)), exercise09Diagonal X ∧ ¬ exercise09Diagonal (P * X * P⁻¹) := by
  let e := exercise09Embed m
  refine ⟨e exercise09Shear, e exercise09Stretch, exercise09EmbedDiagonal _ _ (by
    intro i j ne
    change (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℚ) i j = 0
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl), ?_⟩
  rw [← map_inv e, ← map_mul e, ← map_mul e]
  intro post
  let i : Fin (2 + m) := finSumFinEquiv (Sum.inl (0 : Fin 2))
  let j : Fin (2 + m) := finSumFinEquiv (Sum.inl (1 : Fin 2))
  have ne : i ≠ j := by simp [i, j]
  have entry := post i j ne
  change exercise09Block m ((exercise09Shear * exercise09Stretch * exercise09Shear⁻¹ : Exercise09GL 2) :
      Matrix (Fin 2) (Fin 2) ℚ) i j = 0 at entry
  rw [exercise09BlockEntry] at entry
  let B : Matrix (Fin 2) (Fin 2) ℚ :=
    !![1, 1; 0, 1] * !![1, 0; 0, 2] * !![1, -1; 0, 1]
  change B 0 1 = 0 at entry
  norm_num [B, Matrix.mul_apply, Fin.sum_univ_two] at entry

private theorem exercise09UpperCounterexample (m : ℕ) :
    ∃ (P X : Exercise09GL (2 + m)), exercise09Upper X ∧ ¬ exercise09Upper (P * X * P⁻¹) := by
  let e := exercise09Embed m
  refine ⟨e exercise09Swap, e exercise09Shear, exercise09EmbedUpper _ _ (by
    intro i j lt
    change (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) i j = 0
    fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬ (_ : Fin 2) < _) lt) | rfl), ?_⟩
  rw [← map_inv e, ← map_mul e, ← map_mul e]
  intro post
  let i : Fin (2 + m) := finSumFinEquiv (Sum.inl (1 : Fin 2))
  let j : Fin (2 + m) := finSumFinEquiv (Sum.inl (0 : Fin 2))
  have lt : j < i := by simp [i, j, finSumFinEquiv_apply_left, Fin.lt_def]
  have entry := post i j lt
  change exercise09Block m ((exercise09Swap * exercise09Shear * exercise09Swap⁻¹ : Exercise09GL 2) :
      Matrix (Fin 2) (Fin 2) ℚ) i j = 0 at entry
  rw [exercise09BlockEntry] at entry
  let B : Matrix (Fin 2) (Fin 2) ℚ :=
    !![0, 1; 1, 0] * !![1, 1; 0, 1] * !![0, 1; 1, 0]
  change B 1 0 = 0 at entry
  norm_num [B, Matrix.mul_apply, Fin.sum_univ_two] at entry

private theorem exercise09OrthogonalCounterexample (m : ℕ) :
    ∃ (P X : Exercise09GL (2 + m)), exercise09Orthogonal X ∧ ¬ exercise09Orthogonal (P * X * P⁻¹) := by
  let e := exercise09Embed m
  refine ⟨e exercise09DoubleFirst, e exercise09QuarterTurn, exercise09EmbedOrthogonal _ _ (by
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]
    change A * Aᵀ = 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]), ?_⟩
  rw [← map_inv e, ← map_mul e, ← map_mul e]
  intro post
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    (exercise09DoubleFirst * exercise09QuarterTurn * exercise09DoubleFirst⁻¹ : Exercise09GL 2)
  change exercise09Block m A * (exercise09Block m A)ᵀ = 1 at post
  rw [exercise09BlockTranspose, ← exercise09BlockMul, ← exercise09BlockOne m] at post
  let i : Fin (2 + m) := finSumFinEquiv (Sum.inl (0 : Fin 2))
  have entry := congrArg (fun M : Matrix (Fin (2 + m)) (Fin (2 + m)) ℚ => M i i) post
  change exercise09Block m (A * Aᵀ) i i = exercise09Block m 1 i i at entry
  rw [exercise09BlockEntry, exercise09BlockEntry] at entry
  let B : Matrix (Fin 2) (Fin 2) ℚ :=
    !![2, 0; 0, 1] * !![0, -1; 1, 0] * !![1 / 2, 0; 0, 1]
  change (B * Bᵀ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 at entry
  norm_num [B, Matrix.mul_apply, Fin.sum_univ_two] at entry

theorem exercise09NonNormalWitnesses (n : ℕ) (hn : 2 ≤ n) :
    (∃ (P X : Exercise09GL n), exercise09Diagonal X ∧ ¬ exercise09Diagonal (P * X * P⁻¹)) ∧
    (∃ (P X : Exercise09GL n), exercise09Upper X ∧ ¬ exercise09Upper (P * X * P⁻¹)) ∧
    (∃ (P X : Exercise09GL n), exercise09Orthogonal X ∧ ¬ exercise09Orthogonal (P * X * P⁻¹)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨exercise09DiagonalCounterexample m, exercise09UpperCounterexample m, exercise09OrthogonalCounterexample m⟩

theorem exercise09AllNamedConjugates :
    (exercise09Shear * exercise09Stretch * exercise09Shear⁻¹).val = !![1, 1; 0, 2] ∧
    (exercise09Swap * exercise09Shear * exercise09Swap⁻¹).val = !![1, 0; 1, 1] ∧
    (exercise09DoubleFirst * exercise09QuarterTurn * exercise09DoubleFirst⁻¹).val = !![0, -2; 1 / 2, 0] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [Units.val_mul, exercise09Shear, exercise09Stretch, exercise09Swap,
      exercise09DoubleFirst, exercise09QuarterTurn, exercise09MatrixUnit]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

end MatrixExercise

end

section

open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev exerciseNormalConj (g : G) (H : Subgroup G) :=
  H.map (MulAut.conj g).toMonoidHom

-- Exercise 11(a), the two right cosets have the common element a.
theorem exerciseCoincidentCosetsThroughRepresentative (H : Subgroup G) (a b : G)
    (eq : a • (H : Set G) = MulOpposite.op b • (H : Set G)) :
    a • (H : Set G) = MulOpposite.op a • (H : Set G) := by
  have inside : a ∈ MulOpposite.op b • (H : Set G) :=
    eq ▸ (by simpa using mem_leftCoset a H.one_mem)
  exact eq.trans ((rightCoset_eq_iff H).mpr ((mem_rightCoset_iff b).mp inside))

-- Exercise 11(b), equality as families of actual coset sets, without finiteness.
theorem exerciseLeftRightPartitionsEqualIffNormal (H : Subgroup G) :
    Set.range (fun a : G => a • (H : Set G)) =
      Set.range (fun a : G => MulOpposite.op a • (H : Set G)) ↔ H.Normal := by
  constructor
  · intro eq
    apply normal_of_eq_cosets H
    intro a
    obtain ⟨b, hb⟩ := (show a • (H : Set G) ∈ Set.range (fun x : G => MulOpposite.op x • (H : Set G))
      from eq ▸ Set.mem_range_self a)
    exact exerciseCoincidentCosetsThroughRepresentative H a b hb.symm
  · intro normal
    congr 1
    funext a
    exact eq_cosets_of_normal H normal a

-- Exercise 12, two distinct p-subgroups would have a product of size p² > |G|.
theorem exerciseSmallComplementPrimeSubgroupNormal [Finite G] {p m : ℕ}
    (prime : Nat.Prime p) (small : m < p) (size : Nat.card G = p*m)
    (H : Subgroup G) (cardH : Nat.card H = p) : H.Normal := by
  have unique (K : Subgroup G) (cardK : Nat.card K = p) : K = H := by
    by_contra ne
    have meetDvd : Nat.card (H ⊓ K : Subgroup G) ∣ p :=
      cardH ▸ Subgroup.card_dvd_of_le (show H ⊓ K ≤ H from inf_le_left)
    have meetOne : Nat.card (H ⊓ K : Subgroup G) = 1 := by
      rcases (Nat.dvd_prime prime).mp meetDvd with one | full
      · exact one
      · have meetH : H ⊓ K = H :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (full.trans cardH.symm).ge
        have hK : H ≤ K := meetH ▸ (inf_le_right : H ⊓ K ≤ K)
        exact (ne (Subgroup.eq_of_le_of_card_ge hK (cardH.trans cardK.symm).ge).symm).elim
    have prod : Nat.card ((H : Set G) * (K : Set G) : Set G) *
        Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K :=
      (SubgroupProducts.productCountByMultiplicationFibres H K).1.symm
    rw [meetOne, mul_one, cardH, cardK] at prod
    have bound := Nat.card_le_card_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (fun x : ((H : Set G) * (K : Set G) : Set G) => x.val))
    rw [prod, size] at bound
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left small prime.pos)) bound
  apply Subgroup.normal_iff_map_conj_eq.mpr
  intro g
  exact unique _ ((Nat.card_congr ((MulAut.conj g).subgroupMap H).toEquiv).symm.trans cardH)

-- Exercise 17(a), the kernel subgroup test and the conjugation test.
theorem exerciseHomKernelNormalByCalculation {K : Type*} [Group K] (f : G →* K) :
    f.ker.Normal where
  conj_mem k hk g := by
    change f (g*k*g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show f k = 1 from hk, mul_one, mul_inv_cancel]

theorem exerciseHomKernelOneStep {K : Type*} [Group K] (f : G →* K) :
    f 1 = 1 ∧ ∀ g h : G, f g = 1 → f h = 1 → f (g*h⁻¹) = 1 := by
  refine ⟨f.map_one, ?_⟩
  intro g h hg hh
  rw [map_mul, map_inv, hg, hh, inv_one, mul_one]

-- Exercise 17(b,c), the element fixes the coset xH precisely when it belongs to its conjugate.
theorem exerciseCosetFixedIffConjugateMember (H : Subgroup G) (g x : G) :
    g • (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk x ↔ g ∈ exerciseNormalConj x H := by
  change (QuotientGroup.mk (g*x) : G ⧸ H) = QuotientGroup.mk x ↔ _
  rw [eq_comm, QuotientGroup.eq]
  change x⁻¹ * (g*x) ∈ H ↔ g ∈ H.map (MulAut.conj x).toMonoidHom
  constructor
  · intro mem
    refine ⟨x⁻¹*(g*x), mem, ?_⟩
    change x * (x⁻¹ * (g*x)) * x⁻¹ = g
    group
  · rintro ⟨h, hh, e⟩
    change x*h*x⁻¹ = g at e
    rw [← e, show x⁻¹ * (x*h*x⁻¹*x) = h by group]
    exact hh

theorem exerciseCosetActionKernelAsIntersection (H : Subgroup G) :
    (MulAction.toPermHom G (G ⧸ H)).ker = ⨅ x : G, exerciseNormalConj x H := by
  ext g
  rw [Subgroup.mem_iInf]
  constructor
  · intro mem x
    exact (exerciseCosetFixedIffConjugateMember H g x).mp
      (congrArg (fun p : Equiv.Perm (G ⧸ H) => p (QuotientGroup.mk x)) (show _ = 1 from mem))
  · intro mem
    change MulAction.toPermHom G (G ⧸ H) g = 1
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (exerciseCosetFixedIffConjugateMember H g x).mpr (mem x)

theorem exerciseNormalCosetActionKernel (H : Subgroup G) [normal : H.Normal] :
    (MulAction.toPermHom G (G ⧸ H)).ker = H := by
  rw [exerciseCosetActionKernelAsIntersection]
  change (⨅ x : G, H.map (↑(MulAut.conj x) : G →* G)) = H
  simp only [normal.map_conj_eq, iInf_const]

theorem exerciseNonnormalCosetActionKernelStrict (H : Subgroup G) (notNormal : ¬ H.Normal) :
    (MulAction.toPermHom G (G ⧸ H)).ker < H := by
  have contain : (MulAction.toPermHom G (G ⧸ H)).ker ≤ H := by
    rw [exerciseCosetActionKernelAsIntersection]
    exact (iInf_le (fun x : G => exerciseNormalConj x H) 1).trans (by change H.map (↑(MulAut.conj (1 : G)) : G →* G) ≤ H; simp [MulAut.one_def])
  exact lt_of_le_of_ne contain (fun eq => notNormal (eq ▸ exerciseHomKernelNormalByCalculation _))

-- Exercise 20, N K = K N by normality; the relative index divides both |N| and [G:N].
theorem exerciseNormalHallSubgroupUnique [Finite G] (N K : Subgroup G) [normal : N.Normal]
    (coprime : N.index.Coprime (Nat.card N)) (equalOrder : Nat.card K = Nat.card N) :
    K = N := by
  have Nk := Subgroup.normal_mul N K
  have Kn := Subgroup.mul_normal K N
  have commute : (N : Set G) * (K : Set G) = (K : Set G) * (N : Set G) :=
    Nk.symm.trans (by rwa [sup_comm])
  let P := N ⊔ K
  have rel : N.relIndex P = N.relIndex K := Subgroup.relIndex_sup_left K N
  have orderDvd : N.relIndex P ∣ Nat.card N := by
    rw [rel, ← equalOrder]
    exact Subgroup.relIndex_dvd_card _ _
  have indexDvd : N.relIndex P ∣ N.index :=
    Subgroup.relIndex_dvd_index_of_le (show N ≤ P from le_sup_left)
  have one : N.relIndex P = 1 := Nat.dvd_one.mp (coprime.gcd_eq_one ▸ Nat.dvd_gcd indexDvd orderDvd)
  have incl : K ≤ N := (show K ≤ P from le_sup_right).trans (Subgroup.relIndex_eq_one.mp one)
  exact Subgroup.eq_of_le_of_card_ge incl equalOrder.ge

-- Exercise 21(a,c), swap (h g⁻¹)g, and restrict the conjugation test to K.
theorem exerciseSwapProductsImpliesNormal (H : Subgroup G)
    (swap : ∀ a b : G, a*b ∈ H → b*a ∈ H) : H.Normal where
  conj_mem h hh g := by
    have inside : (h*g⁻¹)*g ∈ H := by simpa using hh
    simpa [mul_assoc] using swap _ _ inside

theorem exerciseNormalIntersectionInsideSubgroup (H K : Subgroup G) [normal : H.Normal] :
    (H.subgroupOf K).Normal where
  conj_mem h hh k := normal.conj_mem h.val hh k.val

end

section

open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev exerciseNormalMap (g : G) (H : Subgroup G) :=
  H.map (MulAut.conj g).toMonoidHom

private theorem exerciseNormalMapCompose (g h : G) (H : Subgroup G) :
    exerciseNormalMap (g*h) H = exerciseNormalMap g (exerciseNormalMap h H) := by
  unfold exerciseNormalMap
  rw [Subgroup.map_map, map_mul]
  rfl

private theorem exerciseNormalMapOne (H : Subgroup G) : exerciseNormalMap 1 H = H := by
  simp [exerciseNormalMap, MulAut.one_def]

private abbrev ExerciseIntegerPerm := Equiv.Perm ℤ

private def exerciseIntegerPermFixNegative : Subgroup ExerciseIntegerPerm where
  carrier := {e | ∀ n : ℤ, n < 0 → e n = n}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh n hn
    change g (h n) = n
    rw [hh n hn, hg n hn]
  inv_mem' := by
    intro g hg n hn
    apply g.injective
    change g (g.symm n) = g n
    rw [g.apply_symm_apply, hg n hn]

private def exerciseIntegerShift : ExerciseIntegerPerm := Equiv.addRight 1

-- Exercise 14(a), conjugating a permutation that fixes all negatives fixes zero too.
theorem exerciseIntegerShiftProperConjugate :
    exerciseNormalMap exerciseIntegerShift exerciseIntegerPermFixNegative <
      exerciseIntegerPermFixNegative := by
  have fixesZero (e : ExerciseIntegerPerm)
      (he : e ∈ exerciseNormalMap exerciseIntegerShift exerciseIntegerPermFixNegative)
      (n : ℤ) (hn : n ≤ 0) : e n = n := by
    obtain ⟨h, hh, rfl⟩ := he
    change h (n-1)+1 = n
    rw [hh (n-1) (by omega)]
    omega
  apply lt_of_le_of_ne (fun e he n hn => fixesZero e he n hn.le)
  intro eq
  have mem : Equiv.swap (0 : ℤ) 1 ∈ exerciseIntegerPermFixNegative := by
    intro n hn
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have impossible := fixesZero _ (eq.symm ▸ mem) 0 le_rfl
  exact one_ne_zero ((Equiv.swap_apply_left (0 : ℤ) 1).symm.trans impossible)

-- Exercise 14(b), the cardinality argument and the descending chain rule out finite H and g.
theorem exerciseProperConjugateNeedsInfinitude (g : G) (H : Subgroup G)
    (strict : exerciseNormalMap g H < H) : Infinite H ∧ ¬ IsOfFinOrder g := by
  constructor
  · rw [← not_finite_iff_infinite]
    intro finite
    have card : Nat.card (exerciseNormalMap g H) = Nat.card H :=
      (Nat.card_congr ((MulAut.conj g).subgroupMap H).toEquiv).symm
    exact strict.ne (Subgroup.eq_of_le_of_card_ge strict.le card.ge)
  · intro finite
    have step (j : ℕ) : exerciseNormalMap (g^(j+1)) H ≤ exerciseNormalMap (g^j) H := by
      rw [pow_succ, exerciseNormalMapCompose]
      exact Subgroup.map_mono strict.le
    have descending := antitone_nat_of_succ_le (f := fun j : ℕ => exerciseNormalMap (g^j) H) step
    have oneLe : 1 ≤ orderOf g := orderOf_pos_iff.mpr finite
    have back := descending oneLe
    change exerciseNormalMap (g^orderOf g) H ≤ exerciseNormalMap (g^1) H at back
    rw [pow_orderOf_eq_one, exerciseNormalMapOne, pow_one] at back
    exact strict.not_ge back

private def exerciseOneSidedNormalizer (N : Subgroup G) : Submonoid G where
  carrier := {g | exerciseNormalMap g N ≤ N}
  one_mem' := (exerciseNormalMapOne N).le
  mul_mem' := by
    intro g h hg hh
    change exerciseNormalMap (g*h) N ≤ N
    rw [exerciseNormalMapCompose]
    exact (Subgroup.map_mono hh).trans hg

-- Exercise 15, one-sided checks give a submonoid. The generator inverses are what restore normality.
theorem exerciseOneSidedGeneratorsWithInverseWords (N : Subgroup G) (S T : Set G)
    (generateN : Subgroup.closure S = N) (generateG : Subgroup.closure T = ⊤)
    (conjugates : ∀ t ∈ T, ∀ s ∈ S, MulAut.conj t s ∈ N)
    (inverseWords : ∀ t ∈ T, t⁻¹ ∈ Submonoid.closure T) : N.Normal := by
  let M := exerciseOneSidedNormalizer N
  have contains : T ⊆ M := by
    intro t ht
    change exerciseNormalMap t N ≤ N
    unfold exerciseNormalMap
    rw [← generateN, MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro y ⟨s, hs, rfl⟩
    rw [generateN]
    exact conjugates t ht s hs
  have wholeMonoid : Submonoid.closure T ≤ M := Submonoid.closure_le.mpr contains
  have subgroupContains : T ⊆ Subgroup.normalizer (N : Set G) := by
    intro t ht
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    have tForward : exerciseNormalMap t N ≤ N := contains ht
    have tBack : exerciseNormalMap t⁻¹ N ≤ N := wholeMonoid (inverseWords t ht)
    apply le_antisymm tForward
    have incl : exerciseNormalMap t (exerciseNormalMap t⁻¹ N) ≤ exerciseNormalMap t N :=
      Subgroup.map_mono tBack
    rwa [← exerciseNormalMapCompose, mul_inv_cancel, exerciseNormalMapOne] at incl
  have subgroupTop := (Subgroup.closure_le _).mpr subgroupContains
  rw [generateG, top_le_iff] at subgroupTop
  exact Subgroup.normalizer_eq_top_iff.mp subgroupTop

theorem exerciseOneSidedGeneratorsFiniteOrder (N : Subgroup G) (S T : Set G)
    (generateN : Subgroup.closure S = N) (generateG : Subgroup.closure T = ⊤)
    (conjugates : ∀ t ∈ T, ∀ s ∈ S, MulAut.conj t s ∈ N)
    (torsion : ∀ t ∈ T, IsOfFinOrder t) : N.Normal := by
  apply exerciseOneSidedGeneratorsWithInverseWords N S T generateN generateG conjugates
  intro t ht
  have pos := orderOf_pos_iff.mpr (torsion t ht)
  have inverse : t ^ (orderOf t-1) = t⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show orderOf t-1+1 = orderOf t by omega, pow_orderOf_eq_one]
  rw [← inverse]
  exact (Submonoid.closure T).pow_mem (Submonoid.subset_closure ht) _

end

section

variable {G : Type*} [Group G]

-- Exercise 19, a nonidentity class in N misses 1 and has size less than p.
theorem exerciseSmallestPrimeNormalSubgroupCentral [Finite G] (p : ℕ)
    (least : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (N : Subgroup G) [normal : N.Normal] (size : Nat.card N = p) :
    N ≤ Subgroup.center G := by
  intro x hx
  by_cases one : x = 1
  · rw [one]
    exact (Subgroup.center G).one_mem
  let R := Set.range (fun g : G => MulAut.conj g x)
  let f : R → N := fun ⟨y, hy⟩ =>
    ⟨y, by obtain ⟨g, rfl⟩ := hy; exact normal.conj_mem x hx g⟩
  have inj : Function.Injective f := fun a b eq => Subtype.ext (congrArg (fun z : N => (z : G)) eq)
  have misses : ¬ Function.Surjective f := by
    intro surj
    obtain ⟨⟨y, g, hg⟩, eq⟩ := surj 1
    have conjOne : MulAut.conj g x = 1 := hg.trans (congrArg (fun z : N => (z : G)) eq)
    exact one ((MulAut.conj g).injective (conjOne.trans ((MulAut.conj g).map_one).symm))
  let : Fintype R := Fintype.ofFinite _
  let : Fintype N := Fintype.ofFinite _
  have small := Fintype.card_lt_of_injective_not_surjective f inj misses
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, size] at small
  have classOne : Nat.card R = 1 := by
    by_contra ne
    have facPrime := Nat.minFac_prime ne
    have facDvd := Nat.minFac_dvd (Nat.card R)
    have nonempty : Nonempty R := ⟨⟨MulAut.conj 1 x, 1, rfl⟩⟩
    have pos : 0 < Nat.card R := Nat.card_pos
    exact (not_le_of_gt small) ((least _ facPrime (facDvd.trans (Conjugation.exerciseConjClassSizeDivides x))).trans
      (Nat.le_of_dvd pos facDvd))
  let : Subsingleton R := (Nat.card_eq_one_iff_unique.mp classOne).1
  apply Subgroup.mem_center_iff.mpr
  intro g
  have eq : MulAut.conj g x = x := congrArg Subtype.val
    (Subsingleton.elim (⟨MulAut.conj g x, g, rfl⟩ : R)
      ⟨x, 1, by simp [MulAut.one_def]⟩)
  change g*x*g⁻¹ = x at eq
  exact mul_inv_eq_iff_eq_mul.mp eq

end

section

open scoped Pointwise

variable {G : Type*} [Group G]

-- Exercise 16(b), moving b through H changes H to its conjugate by b⁻¹.
theorem exerciseCosetProductMoveRepresentative (H : Set G) (a b : G) :
    (({a} : Set G)*H) * (({b} : Set G)*H) =
      ({a*b} : Set G) * ((MulAut.conj b⁻¹ '' H) * H) := by
  ext x
  constructor
  · rintro ⟨_, ⟨aa, am, h, hh, rfl⟩, _, ⟨bb, bm, k, hk, rfl⟩, rfl⟩
    have ae : aa = a := Set.mem_singleton_iff.mp am
    have be : bb = b := Set.mem_singleton_iff.mp bm
    subst aa
    subst bb
    refine ⟨a*b, rfl, (b⁻¹*h*b)*k, ⟨b⁻¹*h*b, ⟨h,hh,?_⟩, k, hk, rfl⟩, ?_⟩
    · simp
    · group
  · rintro ⟨ab, am, _, ⟨_, ⟨h,hh,rfl⟩, k,hk,rfl⟩, rfl⟩
    have eq : ab = a*b := Set.mem_singleton_iff.mp am
    subst ab
    refine ⟨a*h, ⟨a,rfl,h,hh,rfl⟩, b*k, ⟨b,rfl,k,hk,rfl⟩, ?_⟩
    simp only [MulAut.conj_apply, inv_inv]
    group

private abbrev ExerciseNormalS3 := Equiv.Perm (Fin 3)
private def exerciseNormalS3t12 : ExerciseNormalS3 := Equiv.swap 0 1
private def exerciseNormalS3t13 : ExerciseNormalS3 := Equiv.swap 0 2
private def exerciseNormalS3t23 : ExerciseNormalS3 := Equiv.swap 1 2
private def exerciseNormalS3r : ExerciseNormalS3 := List.formPerm [0,1,2]
private def exerciseNormalS3H : Finset ExerciseNormalS3 := {1, exerciseNormalS3t12}
private def exerciseNormalS3Cosets : Finset (Finset ExerciseNormalS3) :=
  Finset.univ.image (fun a : ExerciseNormalS3 => ({a} : Finset ExerciseNormalS3)*exerciseNormalS3H)

-- Exercise 16, exact S₃ product and all nine ordered pairs.
theorem exerciseS3CosetProducts :
    exerciseNormalS3H * (({exerciseNormalS3t13} : Finset ExerciseNormalS3)*exerciseNormalS3H) =
      {exerciseNormalS3t13, exerciseNormalS3r, exerciseNormalS3r^2, exerciseNormalS3t23} ∧
    exerciseNormalS3Cosets.card = 3 ∧
    ((exerciseNormalS3Cosets ×ˢ exerciseNormalS3Cosets).filter
      (fun p => p.1*p.2 ∈ exerciseNormalS3Cosets)) =
        exerciseNormalS3Cosets ×ˢ {exerciseNormalS3H} ∧
    ((exerciseNormalS3Cosets ×ˢ exerciseNormalS3Cosets).filter
      (fun p => p.1*p.2 ∈ exerciseNormalS3Cosets)).card = 3 ∧
    (∀ b : ExerciseNormalS3, (exerciseNormalS3H.image (MulAut.conj b⁻¹) = exerciseNormalS3H) ↔
      b ∈ exerciseNormalS3H) := by
  decide +kernel

-- Exercise 19, A₃ has prime order 3 but contains the stated noncentral 3-cycle.
theorem exerciseS3PrimeOrderNotSmallestCounterexample :
    Equiv.Perm.sign exerciseNormalS3r = 1 ∧
    exerciseNormalS3r * exerciseNormalS3t12 ≠ exerciseNormalS3t12 * exerciseNormalS3r := by
  decide

private abbrev ExerciseNormalS4 := Equiv.Perm (Fin 4)
private def exerciseNormalS4d : ExerciseNormalS4 := Equiv.swap 0 1 * Equiv.swap 2 3
private def exerciseNormalS4e : ExerciseNormalS4 := Equiv.swap 0 2 * Equiv.swap 1 3
private def exerciseNormalS4f : ExerciseNormalS4 := Equiv.swap 0 3 * Equiv.swap 1 2
private def exerciseNormalS4V : Finset ExerciseNormalS4 :=
  {1, exerciseNormalS4d, exerciseNormalS4e, exerciseNormalS4f}
private def exerciseNormalS4K : Finset ExerciseNormalS4 := {1, exerciseNormalS4d}

-- Exercise 21(b), the stated order-two subgroup of V₄ is moved by the transposition (13).
theorem exerciseS4V4SubgroupNotNormal :
    exerciseNormalS4K ⊆ exerciseNormalS4V ∧ exerciseNormalS4V.card = 4 ∧
    (∀ g : ExerciseNormalS4,
      exerciseNormalS4V.image (MulAut.conj g) = exerciseNormalS4V) ∧
    MulAut.conj (Equiv.swap 0 2) exerciseNormalS4d = exerciseNormalS4f ∧
    exerciseNormalS4f ∉ exerciseNormalS4K := by
  decide +kernel

end

section

open scoped Pointwise

open DihedralGroup

private theorem exerciseDihedralRotationPowersMem {n : ℕ} [NeZero n] {H : Subgroup (DihedralGroup n)}
    (hr : r (1 : ZMod n) ∈ H) (i : ZMod n) : r i ∈ H := by
  have inside := H.pow_mem hr i.val
  rwa [r_one_pow, ZMod.natCast_zmod_val] at inside

private theorem exerciseDihedralGeneratorsExhaust {n : ℕ} [NeZero n] {H : Subgroup (DihedralGroup n)}
    (hr : r (1 : ZMod n) ∈ H) (hs : sr 0 ∈ H) : H = ⊤ := by
  apply top_le_iff.mp
  rintro (i | i) _
  · exact exerciseDihedralRotationPowersMem hr i
  · simpa using H.mul_mem hs (exerciseDihedralRotationPowersMem hr i)

-- Exercise 13(a), exhibit the generators and check conjugation of the generating power.
theorem exerciseDihedralRotationSubgroupGeneratorChecks {n : ℕ} [NeZero n]
    (H : Subgroup (DihedralGroup n)) (within : H ≤ Subgroup.zpowers (r (1 : ZMod n))) :
    ∃ i : ZMod n, H = Subgroup.zpowers (r i) ∧
      Subgroup.closure ({r (1 : ZMod n), sr 0} : Set (DihedralGroup n)) = ⊤ ∧
      MulAut.conj (r 1) (r i) = r i ∧ MulAut.conj (sr 0) (r i) = (r i)⁻¹ := by
  let : IsCyclic H := isCyclic_of_injective (Subgroup.inclusion within) (Subgroup.inclusion_injective within)
  obtain ⟨x, eq⟩ := H.isCyclic_iff_exists_zpowers_eq.mp (inferInstance : IsCyclic H)
  have xR := within (eq ▸ Subgroup.mem_zpowers x)
  obtain ⟨d, xd⟩ := Subgroup.mem_zpowers_iff.mp xR
  have h : H = Subgroup.zpowers (r (d : ZMod n)) := by
    rw [← r_one_zpow, xd]
    exact eq.symm
  refine ⟨(d : ZMod n), h, ?_, ?_, ?_⟩
  · apply exerciseDihedralGeneratorsExhaust
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  · simp [MulAut.conj_apply]
  · simp [MulAut.conj_apply]

-- Exercise 18(c), Mathlib writes sr i = s r^i, so conjugation subtracts 2j.
theorem exerciseDihedralNormalReflectionConjugates {n : ℕ} (N : Subgroup (DihedralGroup n))
    [normal : N.Normal] {i : ZMod n} (hi : sr i ∈ N) (j : ZMod n) :
    sr (i-2*j) ∈ N ∧ r (2*j) ∈ N := by
  have h := normal.conj_mem (sr i) hi (r j)
  have eq : r j * sr i * (r j)⁻¹ = sr (i-2*j) := by
    simp
    ring
  rw [eq] at h
  have product := N.mul_mem h hi
  rw [sr_mul_sr, show i - (i-2*j) = 2*j by ring] at product
  exact ⟨h, product⟩

-- Exercise 18(c), multiplication by two is surjective for odd n.
theorem exerciseDihedralOddNormalContainingReflectionTop {n : ℕ} [NeZero n]
    (odd : Odd n) (N : Subgroup (DihedralGroup n)) [N.Normal]
    {i : ZMod n} (hi : sr i ∈ N) : N = ⊤ := by
  have cop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  let u := ZMod.unitOfCoprime 2 cop
  have value : (u : ZMod n) = 2 := rfl
  have inv : (2 : ZMod n) * (↑u⁻¹ : ZMod n) = 1 := by rw [← value]; exact u.val_inv
  have covers (k : ZMod n) : sr k ∈ N := by
    let j := (i-k) * (↑u⁻¹ : ZMod n)
    have h := (exerciseDihedralNormalReflectionConjugates N hi j).1
    have eq : i-2*j = k := by
      calc
        _ = i - (i-k)*(2*(↑u⁻¹ : ZMod n)) := by dsimp [j]; ring
        _ = _ := by rw [inv, mul_one]; ring
    rwa [eq] at h
  have r1 : r (1 : ZMod n) ∈ N := by simpa using N.mul_mem (covers 0) (covers 1)
  exact exerciseDihedralGeneratorsExhaust r1 (covers 0)

-- Exercise 18(c), for even n a reflection in N forces r² into N and every reflection
-- of its own parity. There are exactly two possible parity families.
theorem exerciseDihedralEvenNormalReflectionParity {n : ℕ} (_even : 2 ∣ n)
    (N : Subgroup (DihedralGroup n)) [N.Normal] {i k : ZMod n}
    (hi : sr i ∈ N) (same : ∃ j : ZMod n, k = i-2*j) : sr k ∈ N ∧ r (2 : ZMod n) ∈ N := by
  obtain ⟨j, rfl⟩ := same
  refine ⟨(exerciseDihedralNormalReflectionConjugates N hi j).1, ?_⟩
  simpa using (exerciseDihedralNormalReflectionConjugates N hi 1).2

end

section

open DihedralGroup

private abbrev dnsParity {n : ℕ} (even : 2 ∣ n) : ZMod n →+* ZMod 2 :=
  ZMod.castHom even (ZMod 2)

private theorem dnsNegParity (x : ZMod 2) : -x = x := by decide +revert

private theorem dnsParityDouble {n : ℕ} (even : 2 ∣ n) (x : ZMod n) :
    dnsParity even (2 * x) = 0 := by
  rw [map_mul, map_ofNat]
  change ((2 : ZMod 2)) * _ = 0
  have two : (2 : ZMod 2) = 0 := by decide
  rw [two, zero_mul]

private theorem dnsEvenResidue {n : ℕ} [NeZero n] (even : 2 ∣ n) (x : ZMod n) :
    dnsParity even x = 0 ↔ ∃ j : ZMod n, x = 2 * j := by
  constructor
  · intro hx
    have e : (x.val : ZMod 2) = 0 := by
      rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at hx
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff x.val 2).mp e
    refine ⟨(j : ZMod n), ?_⟩
    rw [← ZMod.natCast_zmod_val x, hj, Nat.cast_mul, Nat.cast_ofNat]
  · rintro ⟨j, rfl⟩
    exact dnsParityDouble even j

private def dnsParityCharacter {n : ℕ} (even : 2 ∣ n) (p : ZMod 2) :
    DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (match x with
    | r i => dnsParity even i
    | sr i => dnsParity even i - p)
  map_one' := by change Multiplicative.ofAdd (dnsParity even 0) = _; simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    rcases x with (i | i) <;> rcases y with (j | j)
    · change dnsParity even (i+j) = dnsParity even i + dnsParity even j
      exact map_add _ _ _
    · change dnsParity even (j-i) - p = dnsParity even i + (dnsParity even j - p)
      rw [map_sub, sub_eq_add_neg (dnsParity even j), dnsNegParity]
      abel
    · change dnsParity even (i+j) - p = (dnsParity even i - p) + dnsParity even j
      rw [map_add]
      abel
    · change dnsParity even (j-i) = (dnsParity even i - p) + (dnsParity even j - p)
      rw [map_sub]
      have pp : p + p = 0 := ZModModule.add_self p
      simp only [sub_eq_add_neg, dnsNegParity]
      rw [show dnsParity even i + p + (dnsParity even j + p) =
          dnsParity even j + dnsParity even i + (p + p) by abel, pp, add_zero]

def dihedralParitySubgroup {n : ℕ} (even : 2 ∣ n) (p : ZMod 2) : Subgroup (DihedralGroup n) :=
  (dnsParityCharacter even p).ker

private theorem dnsRotMemParity {n : ℕ} (even : 2 ∣ n) (p : ZMod 2) (i : ZMod n) :
    r i ∈ dihedralParitySubgroup even p ↔ dnsParity even i = 0 := Iff.rfl

private theorem dnsRefMemParity {n : ℕ} (even : 2 ∣ n) (p : ZMod 2) (i : ZMod n) :
    sr i ∈ dihedralParitySubgroup even p ↔ dnsParity even i = p := by
  change dnsParity even i - p = 0 ↔ _
  exact sub_eq_zero

-- The two parity subgroups have index two: r maps to the nonzero parity.
theorem dihedralParitySubgroupIndex {n : ℕ} (even : 2 ∣ n) (p : ZMod 2) :
    (dihedralParitySubgroup even p).index = 2 := by
  have surj : Function.Surjective (dnsParityCharacter even p) := by
    intro x
    obtain ⟨i, hi⟩ := ZMod.castHom_surjective even x.toAdd
    exact ⟨r i, hi⟩
  rw [dihedralParitySubgroup, Subgroup.index_ker, MonoidHom.range_eq_top.mpr surj,
    Subgroup.card_top, Nat.card_eq_fintype_card]
  exact ZMod.card 2

-- The parity subgroups are unions of conjugacy classes, as seen by conjugating each of
-- the two dihedral normal forms by each of the two kinds of elements.
theorem dihedralParitySubgroupNormalByClasses {n : ℕ} (even : 2 ∣ n) (p : ZMod 2) :
    (dihedralParitySubgroup even p).Normal where
  conj_mem x hx g := by
    rcases x with (i | i) <;> rcases g with (j | j)
    · apply (dnsRotMemParity even p _).mpr
      rw [show j + i + -j = i by ring]
      exact (dnsRotMemParity even p i).mp hx
    · simp only [sr_mul_r, inv_sr, sr_mul_sr, show j - (j+i) = -i by ring]
      rw [dnsRotMemParity, map_neg, dnsNegParity]
      exact (dnsRotMemParity even p i).mp hx
    · simp only [r_mul_sr, inv_r, sr_mul_r, show i-j + -j = i - 2*j by ring]
      rw [dnsRefMemParity, map_sub, dnsParityDouble, sub_zero]
      exact (dnsRefMemParity even p i).mp hx
    · simp only [sr_mul_sr, inv_sr, r_mul_sr, show j - (i-j) = 2*j - i by ring]
      rw [dnsRefMemParity, map_sub, dnsParityDouble, zero_sub, dnsNegParity]
      exact (dnsRefMemParity even p i).mp hx

theorem dihedralParitySubgroupGenerated {n : ℕ} [NeZero n] (even : 2 ∣ n) (i : ZMod n) :
    Subgroup.closure ({r (2 : ZMod n), sr i} : Set (DihedralGroup n)) =
      dihedralParitySubgroup even (dnsParity even i) := by
  let P := dihedralParitySubgroup even (dnsParity even i)
  let H := Subgroup.closure ({r (2 : ZMod n), sr i} : Set (DihedralGroup n))
  have hr : r (2 : ZMod n) ∈ H := Subgroup.subset_closure (by simp)
  have hs : sr i ∈ H := Subgroup.subset_closure (by simp)
  have rmem (j : ZMod n) : r (2*j) ∈ H := by
    have p := H.pow_mem hr j.val
    rwa [r_pow, ZMod.natCast_zmod_val] at p
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · apply (dnsRotMemParity even _ _).mpr
      rw [map_ofNat]
      decide
    · rw [Set.mem_singleton_iff.mp hx]
      exact (dnsRefMemParity even _ _).mpr rfl
  · intro x hx
    rcases x with (k | k)
    · obtain ⟨j, rfl⟩ := (dnsEvenResidue even k).mp ((dnsRotMemParity even _ k).mp hx)
      exact rmem j
    · have eq := (dnsRefMemParity even _ k).mp hx
      have zero : dnsParity even (k-i) = 0 := by rw [map_sub, eq, sub_self]
      obtain ⟨j, hj⟩ := (dnsEvenResidue even _).mp zero
      have prod := H.mul_mem hs (rmem j)
      rwa [sr_mul_r, ← hj, add_sub_cancel] at prod

-- A normal subgroup with a reflection contains its whole parity subgroup, and
-- the index-two tower leaves only that subgroup and the full group.
theorem dihedralEvenNormalContainingReflection {n : ℕ} [NeZero n] (even : 2 ∣ n)
    (N : Subgroup (DihedralGroup n)) [N.Normal] {i : ZMod n} (hi : sr i ∈ N) :
    N = dihedralParitySubgroup even (dnsParity even i) ∨ N = ⊤ := by
  let P := dihedralParitySubgroup even (dnsParity even i)
  have r2 : r (2 : ZMod n) ∈ N := by
    simpa using (exerciseDihedralNormalReflectionConjugates N hi (1 : ZMod n)).2
  have le : P ≤ N := by
    change dihedralParitySubgroup even (dnsParity even i) ≤ N
    rw [← dihedralParitySubgroupGenerated even i]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact r2
    · rw [Set.mem_singleton_iff.mp h]
      exact hi
  have split := Subgroup.relIndex_mul_index le
  rw [dihedralParitySubgroupIndex] at split
  have this : N.index ∣ 2 := ⟨P.relIndex N, by simpa [mul_comm] using split.symm⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp this with one | two
  · exact Or.inr (Subgroup.index_eq_one.mp one)
  · rw [two] at split
    have one : P.relIndex N = 1 := by omega
    exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.mp one) le)

end

section

open DihedralGroup Subgroup

abbrev dihedralRotationSubgroup (n : ℕ) : Subgroup (DihedralGroup n) := zpowers (r 1)

private theorem dnsNoReflectionInRotations {n : ℕ} (i : ZMod n) :
    sr i ∉ dihedralRotationSubgroup n := by
  intro hi
  obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hi
  rw [r_one_zpow] at hj
  cases hj

-- Exercise 13(a), apply the finite-order generator test to {r,s}.
theorem dihedralRotationSubgroupsNormalByGeneratorTest {n : ℕ} [NeZero n]
    (H : Subgroup (DihedralGroup n)) (within : H ≤ dihedralRotationSubgroup n) : H.Normal := by
  obtain ⟨i, eq, generates, cr, cs⟩ := exerciseDihedralRotationSubgroupGeneratorChecks H within
  rw [eq]
  apply exerciseOneSidedGeneratorsFiniteOrder _ ({r i} : Set (DihedralGroup n))
    ({r 1, sr 0} : Set (DihedralGroup n)) (by rw [← Subgroup.zpowers_eq_closure]) generates
  · intro t ht x hx
    rw [Set.mem_singleton_iff.mp hx]
    rcases Set.mem_insert_iff.mp ht with rfl | hs
    · rw [cr]; exact mem_zpowers (r i)
    · rw [Set.mem_singleton_iff.mp hs, cs]
      exact (zpowers (r i)).inv_mem (mem_zpowers (r i))
  · intro t _
    exact isOfFinOrder_of_finite t

private theorem dnsFindReflectionOfNotWithinRotations {n : ℕ} [NeZero n]
    (N : Subgroup (DihedralGroup n)) (notWithin : ¬ N ≤ dihedralRotationSubgroup n) :
    ∃ i : ZMod n, sr i ∈ N := by
  by_contra! h
  apply notWithin
  rintro (i | i) hx
  · exact exerciseDihedralRotationPowersMem (mem_zpowers (r 1)) i
  · exact (h i hx).elim

-- Exercise 18(c), isolate the normal subgroups above the rotations.
theorem dihedralNormalSubgroupsOddCases {n : ℕ} [NeZero n] (odd : Odd n)
    (N : Subgroup (DihedralGroup n)) :
    N.Normal ↔ N ≤ dihedralRotationSubgroup n ∨ N = ⊤ := by
  constructor
  · intro hn
    by_cases h : N ≤ dihedralRotationSubgroup n
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := dnsFindReflectionOfNotWithinRotations N h
      exact Or.inr (exerciseDihedralOddNormalContainingReflectionTop odd N hi)
  · rintro (h | rfl)
    · exact dihedralRotationSubgroupsNormalByGeneratorTest N h
    · infer_instance

theorem dihedralNormalSubgroupsEvenCases {n : ℕ} [NeZero n] (even : 2 ∣ n)
    (N : Subgroup (DihedralGroup n)) :
    N.Normal ↔ N ≤ dihedralRotationSubgroup n ∨
      N = ⊤ ∨ ∃ p : ZMod 2, N = dihedralParitySubgroup even p := by
  constructor
  · intro hn
    by_cases h : N ≤ dihedralRotationSubgroup n
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := dnsFindReflectionOfNotWithinRotations N h
      rcases dihedralEvenNormalContainingReflection even N hi with same | top
      · exact Or.inr (Or.inr ⟨dnsParity even i, same⟩)
      · exact Or.inr (Or.inl top)
  · rintro (within | rfl | ⟨p, rfl⟩)
    · exact dihedralRotationSubgroupsNormalByGeneratorTest N within
    · infer_instance
    · exact dihedralParitySubgroupNormalByClasses even p

private noncomputable def dnsSubgroupsWithinRotations (n : ℕ) :
    Subgroup (dihedralRotationSubgroup n) ≃ {N : Subgroup (DihedralGroup n) // N ≤ dihedralRotationSubgroup n} :=
  Equiv.ofBijective
    (fun N => ⟨N.map (dihedralRotationSubgroup n).subtype, fun _ ⟨x, _, eq⟩ => eq ▸ x.property⟩)
    ⟨fun _ _ h => Subgroup.map_injective (dihedralRotationSubgroup n).subtype_injective
      (congrArg Subtype.val h),
     fun ⟨N, hN⟩ => ⟨N.subgroupOf (dihedralRotationSubgroup n), Subtype.ext (map_subgroupOf_eq_of_le hN)⟩⟩

private noncomputable def dnsRotationDivisors {n : ℕ} [NeZero n] :
    Subgroup (dihedralRotationSubgroup n) ≃ {i : ℕ // i ∈ n.divisors} := by
  let R := dihedralRotationSubgroup n
  let g : R := ⟨r 1, mem_zpowers (r 1)⟩
  have zg : zpowers g = ⊤ := by
    apply top_le_iff.mp
    intro x _
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp x.property
    exact mem_zpowers_iff.mpr ⟨i, Subtype.ext hi⟩
  have cardR : Nat.card R = n := by
    change Nat.card (zpowers (r 1 : DihedralGroup n)) = n
    rw [Nat.card_zpowers, orderOf_r_one]
  let : IsCyclic R := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, zg⟩
  refine Equiv.ofBijective (fun K : Subgroup R => ⟨K.index, Nat.mem_divisors.mpr
    ⟨by simpa only [cardR] using K.index_dvd_card, NeZero.ne n⟩⟩) ⟨?_, ?_⟩
  · intro H K eq
    exact IsCyclic.subgroup_eq_iff_index_eq.mpr (congrArg Subtype.val eq)
  · rintro ⟨d, hd⟩
    refine ⟨zpowers (g ^ (d : ℤ)), Subtype.ext ?_⟩
    change (zpowers (g ^ (d : ℤ))).index = d
    have ord : orderOf g = n := by
      rw [← Nat.card_zpowers, zg, card_top, cardR]
    rw [index_zpowers_zpow zg, ord, Int.gcd_natCast_natCast,
      Nat.gcd_eq_left (Nat.mem_divisors.mp hd).1]

private theorem dnsTopNotRotation {n : ℕ} :
    ¬ (⊤ : Subgroup (DihedralGroup n)) ≤ dihedralRotationSubgroup n :=
  fun h => dnsNoReflectionInRotations 0 (h (mem_top (sr 0)))

private theorem dnsParityNotRotation {n : ℕ} (even : 2 ∣ n) (p : ZMod 2) :
    ¬ dihedralParitySubgroup even p ≤ dihedralRotationSubgroup n := by
  intro h
  obtain ⟨i, hi⟩ := ZMod.castHom_surjective even p
  exact dnsNoReflectionInRotations i (h ((dnsRefMemParity even p i).mpr hi))

private theorem dnsParityNotTop {n : ℕ} (even : 2 ∣ n) (p : ZMod 2) :
    dihedralParitySubgroup even p ≠ ⊤ := by
  intro hp
  have neq : (2 : ℕ) ≠ 1 := by decide
  exact neq ((dihedralParitySubgroupIndex even p).symm.trans (index_eq_one.mpr hp))

private theorem dnsParityInjective {n : ℕ} (even : 2 ∣ n) :
    Function.Injective (dihedralParitySubgroup even) := by
  intro p q eq
  obtain ⟨i, hi⟩ := ZMod.castHom_surjective even p
  have m : sr i ∈ dihedralParitySubgroup even q := eq ▸ (dnsRefMemParity even p i).mpr hi
  exact hi.symm.trans ((dnsRefMemParity even q i).mp m)

private noncomputable def dnsNormalOddEquiv {n : ℕ} [NeZero n] (odd : Odd n) :
    {N : Subgroup (DihedralGroup n) // N ≤ dihedralRotationSubgroup n} ⊕ Unit ≃
      {N : Subgroup (DihedralGroup n) // N.Normal} := by
  let f : {N : Subgroup (DihedralGroup n) // N ≤ dihedralRotationSubgroup n} ⊕ Unit →
      {N : Subgroup (DihedralGroup n) // N.Normal} := fun
      | .inl ⟨N, hN⟩ => ⟨N, dihedralRotationSubgroupsNormalByGeneratorTest N hN⟩
      | .inr _ => ⟨⊤, inferInstance⟩
  apply Equiv.ofBijective f
  constructor
  · rintro (a | ⟨⟩) (b | ⟨⟩) eq
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : {N : Subgroup (DihedralGroup n) // N.Normal} => x.val) eq))
    · exact (dnsTopNotRotation (congrArg Subtype.val eq ▸ a.property)).elim
    · exact (dnsTopNotRotation ((congrArg Subtype.val eq).symm ▸ b.property)).elim
    · rfl
  · rintro ⟨N, hN⟩
    rcases (dihedralNormalSubgroupsOddCases odd N).mp hN with within | rfl
    · exact ⟨.inl ⟨N, within⟩, rfl⟩
    · exact ⟨.inr (), rfl⟩

private noncomputable def dnsNormalEvenEquiv {n : ℕ} [NeZero n] (even : 2 ∣ n) :
    {N : Subgroup (DihedralGroup n) // N ≤ dihedralRotationSubgroup n} ⊕ (Unit ⊕ ZMod 2) ≃
      {N : Subgroup (DihedralGroup n) // N.Normal} := by
  let f : {N : Subgroup (DihedralGroup n) // N ≤ dihedralRotationSubgroup n} ⊕ (Unit ⊕ ZMod 2) →
      {N : Subgroup (DihedralGroup n) // N.Normal} := fun
      | .inl ⟨N, hN⟩ => ⟨N, dihedralRotationSubgroupsNormalByGeneratorTest N hN⟩
      | .inr (.inl _) => ⟨⊤, inferInstance⟩
      | .inr (.inr p) => ⟨dihedralParitySubgroup even p, dihedralParitySubgroupNormalByClasses even p⟩
  apply Equiv.ofBijective f
  constructor
  · rintro (a | (⟨⟩ | a)) (b | (⟨⟩ | b)) eq
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : {N : Subgroup (DihedralGroup n) // N.Normal} => x.val) eq))
    · exact (dnsTopNotRotation (congrArg Subtype.val eq ▸ a.property)).elim
    · have val : a.val = dihedralParitySubgroup even b :=
        congrArg (fun x : {N : Subgroup (DihedralGroup n) // N.Normal} => x.val) eq
      exact (dnsParityNotRotation even b (val ▸ a.property)).elim
    · exact (dnsTopNotRotation ((congrArg Subtype.val eq).symm ▸ b.property)).elim
    · rfl
    · exact (dnsParityNotTop even b (congrArg Subtype.val eq).symm).elim
    · have val : dihedralParitySubgroup even a = b.val :=
        congrArg (fun x : {N : Subgroup (DihedralGroup n) // N.Normal} => x.val) eq
      exact (dnsParityNotRotation even a (val.symm ▸ b.property)).elim
    · exact (dnsParityNotTop even a (congrArg Subtype.val eq)).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (dnsParityInjective even (congrArg Subtype.val eq))
  · rintro ⟨N, hN⟩
    rcases (dihedralNormalSubgroupsEvenCases even N).mp hN with within | rfl | ⟨p, rfl⟩
    · exact ⟨.inl ⟨N, within⟩, rfl⟩
    · exact ⟨.inr (.inl ()), rfl⟩
    · exact ⟨.inr (.inr p), rfl⟩

theorem exerciseDihedralOddNormalSubgroupCount {n : ℕ} [NeZero n] (odd : Odd n) :
    Nat.card {N : Subgroup (DihedralGroup n) // N.Normal} = n.divisors.card + 1 := by
  rw [← Nat.card_congr (dnsNormalOddEquiv odd), Nat.card_sum,
    ← Nat.card_congr (dnsSubgroupsWithinRotations n), Nat.card_congr dnsRotationDivisors]
  rw [Nat.card_eq_finsetCard, Nat.card_eq_fintype_card, Fintype.card_unit]

theorem exerciseDihedralEvenNormalSubgroupCount {n : ℕ} [NeZero n] (even : 2 ∣ n) :
    Nat.card {N : Subgroup (DihedralGroup n) // N.Normal} = n.divisors.card + 3 := by
  rw [← Nat.card_congr (dnsNormalEvenEquiv even), Nat.card_sum, Nat.card_sum,
    ← Nat.card_congr (dnsSubgroupsWithinRotations n), Nat.card_congr dnsRotationDivisors]
  rw [Nat.card_eq_finsetCard, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit,
    Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]

end

end Arche.Lessons.Cosets.NormalSubgroups
