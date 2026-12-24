import Mathlib
import Arche.Lessons.Permutations.AutOfSn
import Arche.Lessons.Permutations.AutPreservingThreeCycles

namespace Arche.Lessons.Permutations.AutByThreeCycles

open Equiv Equiv.Perm AutOfSn AutPreservingThreeCycles

/-- grp.permutations.aut-of-sn.proof-three-cycles-by-class-size.
Quoted result: grp.homs.aut-of-s3, via the repository's action on three transpositions. -/
private theorem degreeThreeInner :
    Function.Surjective (MulAut.conj : Perm (Fin 3) →* _) := by
  intro φ
  obtain ⟨g, hg⟩ :=
    Arche.Lessons.Homomorphisms.Automorphisms.automorphismsS3CountByAction.2.2 φ
  exact ⟨g, MulEquiv.ext fun x => DFunLike.congr_fun hg x⟩

/-- grp.permutations.aut-of-sn.proof-three-cycles-by-class-size and
grp.permutations.aut-of-an.proof-three-cycles-by-class-size-in-an.
The comparison in grp.permutations.order-three-class-sizes rules out k ≥ 2. -/
private theorem onlyOne {n k : ℕ} (hn : 3 ≤ n) (six : n ≠ 6) (hk : 1 ≤ k)
    (fit : 3 * k ≤ n) (equal : classSize n 3 k = classSize n 3 1) : k = 1 := by
  by_contra h
  have cmp := (orderThreeCompareCounts n hn).2.1 k (by omega) fit
  rw [Nat.compare_eq_eq.mpr equal, ite_eq_right (by simp [six])] at cmp
  contradiction

/-- grp.permutations.aut-of-sn.proof-three-cycles-by-class-size. All three parts. -/
theorem symmetricByThreeCycles (n : ℕ) (six : n ≠ 6) :
    Function.Surjective (MulAut.conj : Perm (Fin n) →* _) ∧ conjugationConclusions n := by
  have onto : Function.Surjective (MulAut.conj : Perm (Fin n) →* _) := by
    -- small-degrees
    by_cases small : n < 3
    · exact fun φ => ⟨1, (smallDegreeIdentity small φ).symm⟩
    by_cases three : n = 3
    · subst n
      exact degreeThreeInner
    intro φ
    have counts := orderThreeCompareCounts n (by omega)
    have preserves : ∀ x, x.IsThreeCycle → (φ x).IsThreeCycle := by
      intro x hx
      -- class-goes-to-class
      have shape : x.cycleType = Multiset.replicate 1 3 := hx
      obtain ⟨image, ord, card⟩ := transportClass φ x
      have size : {y | IsConj (φ x) y}.ncard = n * (n - 1) * (n - 2) / 3 := by
        rw [card, classCardOfShape shape]
        exact counts.1.2.2.2.1
      -- only-one-class
      obtain ⟨k, hk, fit, type⟩ := (counts.1.1 (φ x)).mp (ord.trans hx.orderOf)
      have equal : classSize n 3 k = classSize n 3 1 :=
        (classCardOfShape type).symm.trans (size.trans counts.1.2.2.2.1.symm)
      have one := onlyOne (by omega) six hk fit equal
      subst k
      exact type
    -- inner
    obtain ⟨σ, hσ, _⟩ := (overlapInTwoPoints n).2 (by omega) φ preserves
    exact ⟨σ, MulEquiv.ext fun x => (hσ x).symm⟩
  -- isomorphism
  exact ⟨onto, conjugationIsomorphism n onto⟩

variable {n : ℕ}

/-- grp.permutations.aut-of-an.proof-three-cycles-by-class-size-in-an.
restriction — the homomorphism r, given by Mathlib's normal subgroup action. -/
abbrev restriction (n : ℕ) : Perm (Fin n) →* MulAut (alternatingGroup (Fin n)) :=
  MulAut.conjNormal

/-- grp.permutations.aut-of-an.proof-three-cycles-by-class-size-in-an. restriction -/
theorem restriction_apply (s : Perm (Fin n)) (x : alternatingGroup (Fin n)) :
    (restriction n s x : Perm (Fin n)) = s * (x : Perm (Fin n)) * s⁻¹ := rfl

/-- grp.permutations.aut-of-an.proof-three-cycles-by-class-size-in-an.
three-cycles-preserved. The inclusion sends the A-class onto the full D_k.
Use grp.permutations.class-splitting-in-an via centralizer_le_alternating_iff. -/
private theorem unsplit (hn : 7 ≤ n) (x : alternatingGroup (Fin n))
    {k : ℕ} (hk : 1 ≤ k) (shape : (x : Perm (Fin n)).cycleType = Multiset.replicate k 3) :
    Subtype.val '' {y | IsConj x y} = {y : Perm (Fin n) | IsConj (x : Perm (Fin n)) y} := by
  have odd : ¬ Subgroup.centralizer {(x : Perm (Fin n))} ≤ alternatingGroup (Fin n) := by
    intro h
    obtain ⟨_, fixed, distinct⟩ := centralizer_le_alternating_iff.mp h
    by_cases one : k = 1
    · simp [shape, one] at fixed
      omega
    · have bound := distinct 3
      simp [shape] at bound
      omega
  obtain ⟨z, hz, zo⟩ : ∃ z ∈ Subgroup.centralizer {(x : Perm (Fin n))},
      z ∉ alternatingGroup (Fin n) := by
    by_contra! h
    exact odd fun z hz => h z hz
  have comm := (Subgroup.mem_centralizer_singleton_iff.mp hz).eq
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (alternatingGroup (Fin n)).subtype.map_isConj hw
  · intro hy
    obtain ⟨s, rfl⟩ := isConj_iff.mp hy
    have lift (t : alternatingGroup (Fin n)) :
        (t : Perm (Fin n)) * (x : Perm (Fin n)) * (t : Perm (Fin n))⁻¹ ∈
          Subtype.val '' {w | IsConj x w} :=
      ⟨t * x * t⁻¹, isConj_iff.mpr ⟨t, rfl⟩, rfl⟩
    by_cases hs : s ∈ alternatingGroup (Fin n)
    · exact lift ⟨s, hs⟩
    have he : s * z ∈ alternatingGroup (Fin n) :=
      (Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two).mpr
        (iff_of_false hs zo)
    have eq : s * z * (x : Perm (Fin n)) * (s * z)⁻¹ = s * (x : Perm (Fin n)) * s⁻¹ := by
      rw [mul_assoc s z, comm]
      group
    rw [← eq]
    exact lift ⟨s * z, he⟩

/-- grp.permutations.aut-of-an.proof-three-cycles-by-class-size-in-an.
three-cycles-preserved, the two cases of the core step. -/
private theorem preservesThree (hn : 4 ≤ n) (six : n ≠ 6)
    (φ : MulAut (alternatingGroup (Fin n))) (x : alternatingGroup (Fin n))
    (hx : (x : Perm (Fin n)).IsThreeCycle) : (φ x : Perm (Fin n)).IsThreeCycle := by
  have counts := orderThreeCompareCounts n (by omega)
  by_cases small : n ≤ 5
  · apply counts.2.2.2 small
    rw [Subgroup.orderOf_coe, φ.orderOf_eq, ← Subgroup.orderOf_coe x, hx.orderOf]
  have large : 7 ≤ n := by omega
  have size (w : alternatingGroup (Fin n)) {k : ℕ} (hk : 1 ≤ k)
      (shape : (w : Perm (Fin n)).cycleType = Multiset.replicate k 3) :
      {y | IsConj w y}.ncard = classSize n 3 k := by
    rw [← Set.ncard_image_of_injective _ Subtype.coe_injective,
      unsplit large w hk shape, classCardOfShape shape]
  obtain ⟨image, ord, card⟩ := transportClass φ x
  have order : orderOf (φ x : Perm (Fin n)) = 3 := by
    rw [Subgroup.orderOf_coe, ord, ← Subgroup.orderOf_coe x, hx.orderOf]
  obtain ⟨k, hk, fit, shape⟩ := (counts.1.1 _).mp order
  have equal := (size (φ x) hk shape).symm.trans
    (card.trans (size x (k := 1) le_rfl hx))
  have one := onlyOne (by omega) six hk fit equal
  subst k
  exact shape

/-- grp.permutations.aut-of-an.proof-three-cycles-by-class-size-in-an.
inner-index-two — inner automorphisms are exactly the image of the even permutations. -/
private theorem innerIndex (hn : 4 ≤ n) (bij : Function.Bijective (restriction n)) :
    (MulAut.conj : alternatingGroup (Fin n) →* _).range =
      (alternatingGroup (Fin n)).map (restriction n) ∧
    (MulAut.conj : alternatingGroup (Fin n) →* _).range.index = 2 ∧
    ∀ s : Perm (Fin n), s ∉ alternatingGroup (Fin n) →
      restriction n s ∉ (MulAut.conj : alternatingGroup (Fin n) →* _).range := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have image : (MulAut.conj : alternatingGroup (Fin n) →* _).range =
      (alternatingGroup (Fin n)).map (restriction n) := by
    ext φ
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨image, ?_, ?_⟩
  · rw [image, Subgroup.index_map_of_bijective bij, alternatingGroup.index_eq_two]
  · intro s odd h
    rw [image] at h
    obtain ⟨x, hx, eq⟩ := h
    exact odd (bij.1 eq ▸ hx)

/-- grp.permutations.aut-of-an.proof-three-cycles-by-class-size-in-an.
The generator (1 2 3), with the three points numbered from zero. -/
def generator : alternatingGroup (Fin 3) :=
  ⟨swap 0 2 * swap 0 1,
    (isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)).mem_alternatingGroup⟩

/-- grp.permutations.aut-of-an.proof-three-cycles-by-class-size-in-an.
degree-three — determine an automorphism by the image of the generator. -/
private theorem degreeThree :
    Nat.card (MulAut (alternatingGroup (Fin 3))) = 2 ∧
    Function.Surjective (restriction 3) ∧ (restriction 3).ker = alternatingGroup (Fin 3) ∧
    (∀ φ : MulAut (alternatingGroup (Fin 3)), φ = 1 ∨ φ = restriction 3 (swap 0 1)) ∧
    restriction 3 (swap 0 1) generator = generator⁻¹ := by
  let a := generator
  let t : Perm (Fin 3) := swap 0 1
  have order : orderOf a = 3 := by
    rw [← Subgroup.orderOf_coe a]
    exact (isThreeCycle_swap_mul_swap_same (a := (0 : Fin 3)) (b := 2) (c := 1)
      (by decide) (by decide) (by decide)).orderOf
  have diff : a⁻¹ ≠ a := by decide
  have all : ∀ x : alternatingGroup (Fin 3), x = 1 ∨ x = a ∨ x = a⁻¹ := by
    have cover : ({1, a, a⁻¹} : Finset (alternatingGroup (Fin 3))) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, card_alternatingGroup, Fintype.card_fin]
      decide
    intro x
    have h := Finset.mem_univ x
    rw [← cover] at h
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have determined (φ ψ : MulAut (alternatingGroup (Fin 3))) (h : φ a = ψ a) : φ = ψ := by
    apply MulEquiv.ext
    intro x
    rcases all x with rfl | rfl | rfl
    · simp
    · exact h
    · rw [map_inv, map_inv, h]
  have images (φ : MulAut (alternatingGroup (Fin 3))) : φ a = a ∨ φ a = a⁻¹ :=
    (all (φ a)).resolve_left fun h => by
      have imageOrder := (φ.orderOf_eq a).trans order
      rw [h, orderOf_one] at imageOrder
      contradiction
  have flip : restriction 3 t a = a⁻¹ := by decide
  have nonid : restriction 3 t ≠ 1 := fun h =>
    diff (flip.symm.trans (DFunLike.congr_fun h a))
  have casesAut (φ : MulAut (alternatingGroup (Fin 3))) : φ = 1 ∨ φ = restriction 3 t := by
    rcases images φ with h | h
    · exact Or.inl (determined _ _ h)
    · exact Or.inr (determined _ _ (h.trans flip.symm))
  have card : Nat.card (MulAut (alternatingGroup (Fin 3))) = 2 := by
    apply (Nat.card_eq_two_iff' 1).mpr
    exact ⟨_, nonid, fun φ h => (casesAut φ).resolve_left h⟩
  have onto : Function.Surjective (restriction 3) := by
    intro φ
    rcases casesAut φ with h | h
    · exact ⟨1, (map_one _).trans h.symm⟩
    · exact ⟨t, h.symm⟩
  refine ⟨card, onto, ?_, casesAut, flip⟩
  have le : alternatingGroup (Fin 3) ≤ (restriction 3).ker := by
    have : IsMulCommutative (alternatingGroup (Fin 3)) :=
      alternatingGroup.isMulCommutative_of_card_le_three (by simp)
    intro s hs
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro x
    change (⟨s, hs⟩ : alternatingGroup (Fin 3)) * x * (⟨s, hs⟩ : alternatingGroup (Fin 3))⁻¹ = x
    rw [mul_comm' _ x, mul_inv_cancel_right]
  have maximal : IsCoatom (alternatingGroup (Fin 3)) :=
    Subgroup.isCoatom_of_index_prime (by rw [alternatingGroup.index_eq_two]; decide)
  by_contra h
  have top := maximal.2 _ (lt_of_le_of_ne le (Ne.symm h))
  exact nonid (MonoidHom.mem_ker.mp (show t ∈ (restriction 3).ker by rw [top]; trivial))

/-- grp.permutations.aut-of-an.proof-three-cycles-by-class-size-in-an.
All three parts, including injectivity in degree six. -/
theorem alternatingByThreeCycles (n : ℕ) :
    (∀ s : Perm (Fin n), ∀ x : alternatingGroup (Fin n),
      (restriction n s x : Perm (Fin n)) = s * (x : Perm (Fin n)) * s⁻¹) ∧
    (4 ≤ n → Function.Injective (restriction n)) ∧
    (4 ≤ n → n ≠ 6 →
      Function.Bijective (restriction n) ∧
      Nat.card (MulAut (alternatingGroup (Fin n))) = n.factorial ∧
      (MulAut.conj : alternatingGroup (Fin n) →* _).range =
        (alternatingGroup (Fin n)).map (restriction n) ∧
      (MulAut.conj : alternatingGroup (Fin n) →* _).range.index = 2 ∧
      ∀ s : Perm (Fin n), s ∉ alternatingGroup (Fin n) →
        restriction n s ∉ (MulAut.conj : alternatingGroup (Fin n) →* _).range) ∧
    (Nat.card (MulAut (alternatingGroup (Fin 3))) = 2 ∧
      Function.Surjective (restriction 3) ∧ (restriction 3).ker = alternatingGroup (Fin 3) ∧
      (∀ φ : MulAut (alternatingGroup (Fin 3)), φ = 1 ∨ φ = restriction 3 (swap 0 1)) ∧
      restriction 3 (swap 0 1) generator = generator⁻¹) ∧
    (n ≤ 2 → Nat.card (alternatingGroup (Fin n)) = 1) := by
  -- restriction
  refine ⟨restriction_apply, ?_⟩
  -- injective
  have inj : 4 ≤ n → Function.Injective (restriction n) := alternatingConjugationInjective n
  refine ⟨inj, ?_, ?_⟩
  · intro hn six
    -- three-cycles-preserved
    have preserves := preservesThree hn six
    -- onto
    have bij : Function.Bijective (restriction n) := by
      refine ⟨inj hn, ?_⟩
      intro φ
      obtain ⟨s, hs, _⟩ := (overlapInTwoPoints n).1 (by omega) φ (preserves φ)
      exact ⟨s, MulEquiv.ext fun x => Subtype.ext (hs x).symm⟩
    have card : Nat.card (MulAut (alternatingGroup (Fin n))) = n.factorial := by
      rw [← Nat.card_congr (Equiv.ofBijective _ bij), Nat.card_perm, Nat.card_fin]
    -- inner-index-two
    exact ⟨bij, card, innerIndex hn bij⟩
  -- degree-three
  · refine ⟨degreeThree, ?_⟩
    intro small
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    · exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    · rw [nat_card_alternatingGroup, Nat.card_fin]
      rfl

end Arche.Lessons.Permutations.AutByThreeCycles
