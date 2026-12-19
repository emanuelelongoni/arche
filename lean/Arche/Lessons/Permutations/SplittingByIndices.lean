import Arche.Lessons.Permutations.ClassSplitting
import Arche.Lessons.Cosets.IndexTwo

set_option autoImplicit false

namespace Arche.Lessons.Permutations.SplittingByIndices

open ClassSplitting Equiv Equiv.Perm
local notation "S" n:max => Perm (Fin n)
local notation "A" n:max => alternatingGroup (Fin n)
variable {n : ℕ}

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, identify the internal centraliser and its order. -/
lemma even_part (x : A n) :
    (cent x).map (A n).subtype = cent x.val ⊓ A n ∧
    Nat.card (cent x) = Nat.card (cent x.val ⊓ A n : Subgroup (S n)) := by
  refine ⟨centralIntersection x, ?_⟩
  rw [← centralIntersection, Subgroup.card_map_of_injective (A n).subtype_injective]

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, translate absence of an odd element. -/
lemma all_even (z : S n) : ¬ CommutesWithOdd z ↔ cent z ≤ A n := by
  constructor
  · intro no g hg
    exact mem_alternatingGroup.mpr ((Int.units_eq_one_or (sign g)).resolve_right
      fun h => no ⟨g, h, Subgroup.mem_centralizer_singleton_iff.mp hg⟩)
  · rintro sub ⟨g, h, c⟩
    exact signsDiffer ((mem_alternatingGroup.mp
      (sub (Subgroup.mem_centralizer_singleton_iff.mpr c))).symm.trans h)

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, restrict parity to C and compute both relative indices. -/
lemma half_even (hn : 2 ≤ n) (x : A n) :
    (¬ CommutesWithOdd x.val → cent x.val ≤ A n ∧ cent x.val ⊓ A n = cent x.val ∧
      (A n).relIndex (cent x.val) = 1) ∧
    (CommutesWithOdd x.val → (A n).relIndex (cent x.val) = 2 ∧
      2 * Nat.card (cent x.val ⊓ A n : Subgroup (S n)) = Nat.card (cent x.val)) := by
  constructor
  · intro no
    have sub := (all_even _).mp no
    exact ⟨sub, inf_eq_left.mpr sub, Subgroup.relIndex_eq_one.mpr sub⟩
  · intro yes
    let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    have idx := (Cosets.IndexTwo.indexTwoCutsSubgroupByRestrictedParity (A n) (cent x.val)
      alternatingGroup.index_eq_two (fun h => (all_even _).mpr h yes)).1
    have count := (A n).relIndex_mul_card (cent x.val)
    rw [idx, inf_comm] at count
    exact ⟨idx, count⟩

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, class indices and Lagrange in the two groups. -/
lemma class_sizes (hn : 2 ≤ n) (x : A n) :
    (snClass x.val).ncard * Nat.card (cent x.val) = n.factorial ∧
    2 * (anClass x).ncard * Nat.card (cent x.val ⊓ A n : Subgroup (S n)) = n.factorial := by
  obtain ⟨a, b⟩ := counts hn x
  rw [← (even_part x).2, mul_assoc]
  exact ⟨a, b⟩

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, odd centraliser element gives equality by inclusion and size. -/
lemma whole_class (hn : 2 ≤ n) (x : A n) (yes : CommutesWithOdd x.val) :
    snClass x.val = anClass x := by
  obtain ⟨a, b⟩ := class_sizes hn x
  rw [mul_comm 2, mul_assoc, ((half_even hn x).2 yes).2] at b
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := cent x.val)) (a.trans b.symm)
  exact (Set.eq_of_subset_of_ncard_le (fun _ h => forget h) eq.le).symm

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, cancel the unchanged centraliser. -/
lemma half_class (hn : 2 ≤ n) (x : A n) (sub : cent x.val ≤ A n) :
    2 * (anClass x).ncard = (snClass x.val).ncard := by
  obtain ⟨a, b⟩ := class_sizes hn x
  rw [inf_eq_left.mpr sub] at b
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (b.trans a.symm)

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, pull commutation back by the inverse and use normality. -/
lemma conjugate_even (z g : S n) :
    cent (g*z*g⁻¹) = (cent z).map (MulAut.conj g).toMonoidHom ∧
    (cent z ≤ A n → cent (g*z*g⁻¹) ≤ A n) := by
  have eq : cent (g*z*g⁻¹) = (cent z).map (MulAut.conj g).toMonoidHom := by
    ext y
    have test : y ∈ cent (g*z*g⁻¹) ↔ (MulAut.conj g).symm y ∈ cent z := by
      rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
      change y * _ = _ * y ↔ (MulAut.conj g).symm y * z = z * (MulAut.conj g).symm y
      conv_rhs => rw [← (MulAut.conj g).injective.eq_iff, map_mul, map_mul,
        MulEquiv.apply_symm_apply, MulAut.conj_apply]
    rw [test]
    exact ⟨fun h => ⟨_, h, (MulAut.conj g).apply_symm_apply y⟩, by
      rintro ⟨a, ha, rfl⟩
      exact ((MulAut.conj g).symm_apply_apply a).symm ▸ ha⟩
  refine ⟨eq, ?_⟩
  rw [eq]
  rintro sub _ ⟨a, ha, rfl⟩
  exact (inferInstance : (A n).Normal).conj_mem a (sub ha) g

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, repeat the count at each representative. -/
lemma every_half (hn : 2 ≤ n) (x : A n) (no : ¬ CommutesWithOdd x.val)
    (y : A n) (hy : y.val ∈ snClass x.val) :
    2 * (anClass y).ncard = (snClass x.val).ncard := by
  have same : snClass y.val = snClass x.val :=
    Set.Subset.antisymm (fun _ h => closedSn hy h) (fun _ h => ClassSplitting.join hy h)
  obtain ⟨g, e⟩ := hy
  have sub : cent y.val ≤ A n := e.symm ▸ (conjugate_even x.val g).2 ((all_even _).mp no)
  exact (half_class hn y sub).trans (congrArg Set.ncard same)

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, count the disjoint partition of the nonempty class. -/
lemma two_pieces (hn : 2 ≤ n) (x : A n) (no : ¬ CommutesWithOdd x.val) :
    let K := snClass x.val
    K = ⋃ C ∈ pieces K, C ∧ (pieces K).PairwiseDisjoint id ∧ (pieces K).ncard = 2 := by
  classical
  let K := snClass x.val
  have union : K = ⋃ C ∈ pieces K, C := by
    ext y
    rw [Set.mem_iUnion₂]
    constructor
    · intro hy
      let a : A n := ⟨y, inside x hy⟩
      exact ⟨_, ⟨a, hy, rfl⟩, inClass.mpr (evenEquiv.refl _)⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
      exact closedSn ha (forget h)
  have dis : (pieces K).PairwiseDisjoint id := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ ne
    exact Set.disjoint_left.mpr fun _ ha hb =>
      ne (sameClass (evenEquiv.trans (inClass.mp ha) (evenEquiv.symm (inClass.mp hb))))
  have fin := Set.toFinite (pieces K)
  have count : K.ncard = (pieces K).ncard * (K.ncard / 2) := by
    calc
      _ = ∑ᶠ C ∈ pieces K, C.ncard :=
        (congrArg Set.ncard union).trans (fin.ncard_biUnion (s := id) (fun _ _ => Set.toFinite _) dis)
      _ = ∑ᶠ _C ∈ pieces K, K.ncard / 2 := by
        apply finsum_mem_congr rfl
        rintro _ ⟨a, ha, rfl⟩
        have h : 2 * (anClass a).ncard = K.ncard := every_half hn x no a ha
        omega
      _ = _ := by
        rw [finsum_mem_eq_finite_toFinset_sum (fun _ => K.ncard / 2) fin, Finset.sum_const, smul_eq_mul,
          Set.ncard_eq_toFinset_card _ fin]
  have pos : 0 < K.ncard := (Set.ncard_pos).mpr ⟨_, selfSn _⟩
  have h : 2 * (anClass x).ncard = K.ncard := every_half hn x no x (selfSn _)
  exact ⟨union, dis, Nat.eq_of_mul_eq_mul_right (show 0 < K.ncard / 2 by omega)
    (count.symm.trans (by omega))⟩

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, part 3 by contraposition at an arbitrary member. -/
lemma uniform (z : S n) (h : ∃ a ∈ snClass z, CommutesWithOdd a) :
    ∀ y ∈ snClass z, CommutesWithOdd y := by
  obtain ⟨a, ha, yes⟩ := h
  intro y hy
  by_contra no
  obtain ⟨g, rfl⟩ := ClassSplitting.join hy ha
  exact (all_even _).mpr ((conjugate_even y g).2 ((all_even _).mp no)) yes

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, normality carries classes onto classes and gives a permutation of the pieces. -/
lemma permutes (z t : S n) :
    (∀ a : A n, MulAut.conj t '' anClass a = anClass (moved a t)) ∧
    Set.BijOn (Set.image (MulAut.conj t)) (pieces (snClass z)) (pieces (snClass z)) := by
  let f := MulAut.conj t
  have normal (g : S n) (hg : sign g = 1) : sign (f g) = 1 := (conjSign t g).trans hg
  have onto (a : A n) : f '' anClass a = anClass (moved a t) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨g, hg, rfl⟩ := inClass.mp hy
      exact inClass.mpr ⟨f g, normal g hg, by rw [map_mul, map_mul, map_inv]; rfl⟩
    · intro y hy
      obtain ⟨g, hg, rfl⟩ := inClass.mp hy
      obtain ⟨b, rfl⟩ := f.surjective g
      have hb := (conjSign t b).symm.trans hg
      exact ⟨_, inClass.mpr ⟨b, hb, rfl⟩, by rw [map_mul, map_mul, map_inv]; rfl⟩
  have maps : Set.MapsTo (Set.image f) (pieces (snClass z)) (pieces (snClass z)) := by
    rintro _ ⟨a, ha, rfl⟩
    have mem : f a.val ∈ f '' snClass z := Set.mem_image_of_mem f ha
    exact ⟨moved a t, (ontoSn z t).subset mem, onto a⟩
  exact ⟨onto, ((Set.toFinite _).injOn_iff_bijOn_of_mapsTo maps).mp
    f.injective.image_injective.injOn⟩

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, a fixed class would produce the odd centralising element g⁻¹t. -/
lemma moves (x : A n) (no : ¬ CommutesWithOdd x.val) (t : S n) (ht : sign t = -1) :
    anClass x ≠ anClass (moved x t) := by
  intro eq
  have mem : (moved x t).val ∈ anClass x := eq.symm ▸ inClass.mpr (evenEquiv.refl _)
  obtain ⟨g, hg, e⟩ := inClass.mp mem
  change t*x.val*t⁻¹ = g*x.val*g⁻¹ at e
  have fixes : (g⁻¹*t)*x.val*(g⁻¹*t)⁻¹ = x.val := by
    rw [mul_inv_rev, inv_inv, mul_assoc g⁻¹ t, mul_assoc g⁻¹, ← mul_assoc (t*x.val), e]
    group
  exact no ⟨g⁻¹*t, by rw [map_mul, map_inv, hg, inv_one, ht, one_mul],
    mul_inv_eq_iff_eq_mul.mp fixes⟩

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, a permutation moving one of two pieces must exchange them. -/
lemma exchange (hn : 2 ≤ n) (x : A n) (no : ¬ CommutesWithOdd x.val) :
    TwoClasses x (snClass x.val) := by
  obtain ⟨union, dis, count⟩ := two_pieces hn x no
  refine ⟨Set.toFinite _, count, ?_⟩
  intro t ht
  obtain ⟨onto, bij⟩ := permutes x.val t
  have ne := moves x no t ht
  have mem : (moved x t).val ∈ snClass x.val := ⟨t, rfl⟩
  have a : anClass x ∈ pieces (snClass x.val) := ⟨x, selfSn _, rfl⟩
  have b : anClass (moved x t) ∈ pieces (snClass x.val) := ⟨_, mem, rfl⟩
  have pair : pieces (snClass x.val) = {anClass x, anClass (moved x t)} := by
    apply Eq.symm
    apply Set.eq_of_subset_of_ncard_le (Set.insert_subset a (Set.singleton_subset_iff.mpr b))
    rw [count, Set.ncard_pair ne]
  have coverEq : snClass x.val = anClass x ∪ anClass (moved x t) := by
    rw [pair, Set.biUnion_pair] at union
    exact union
  have back := bij.mapsTo b
  rw [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at back
  have ret := back.resolve_right fun h => ne (bij.injOn a b ((onto x).trans h.symm))
  exact ⟨mem, pair, coverEq, ne, dis a b ne, onto x, every_half hn x no x (selfSn _),
    every_half hn x no _ mem, ret⟩

/-- grp.permutations.splitting-by-centraliser.proof-compare-centraliser-indices, combine the index cases, uniformity and exchange. -/
theorem splitting_by_indices (hn : 2 ≤ n) (x : A n) (K : Set (S n)) (hk : K = snClass x.val) :
    K ⊆ A n ∧
    (CommutesWithOdd x.val → K = anClass x) ∧
    (¬ CommutesWithOdd x.val → TwoClasses x K) ∧
    ((∃ y ∈ K, CommutesWithOdd y) → ∀ y ∈ K, CommutesWithOdd y) ∧
    (CommutesWithOdd x.val → 2 * Nat.card (cent x) = Nat.card (cent x.val) ∧
      (anClass x).ncard = K.ncard) ∧
    (¬ CommutesWithOdd x.val → Nat.card (cent x) = Nat.card (cent x.val) ∧
      cent x.val ⊓ A n = cent x.val ∧ (anClass x).ncard = K.ncard / 2) := by
  subst K
  refine ⟨inside x, whole_class hn x, exchange hn x, uniform _, ?_, ?_⟩
  · intro yes
    rw [(even_part x).2]
    exact ⟨((half_even hn x).2 yes).2, congrArg Set.ncard (whole_class hn x yes).symm⟩
  · intro no
    obtain ⟨sub, eq, _⟩ := (half_even hn x).1 no
    have half := half_class hn x sub
    exact ⟨by rw [(even_part x).2, eq], eq, by omega⟩

end Arche.Lessons.Permutations.SplittingByIndices
