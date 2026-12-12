import Mathlib

namespace Arche.Lessons.Cosets.Statements.TwoSubgroupsOfIndexTwo

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem chooseOutside (H : Subgroup G) (proper : H ≠ ⊤) : ∃ a : G, a ∉ H := by
  by_contra! h
  exact proper (eq_top_iff.mpr fun x _ => h x)

private theorem indexTwoProper (H : Subgroup G) (idx : H.index = 2) : H ≠ ⊤ := by
  intro eq
  rw [eq, index_top] at idx
  omega

abbrev ParitySign := Multiplicative (ZMod 2)

def signMinus : ParitySign := Multiplicative.ofAdd 1

private theorem signsExhaust : ∀ s : ParitySign, s = 1 ∨ s = signMinus := by decide

private theorem signsDistinct : signMinus ≠ (1 : ParitySign) := by decide

private theorem signMinusSquare : signMinus * signMinus = 1 := by decide

noncomputable def indexTwoParityMap (H : Subgroup G) (idx : H.index = 2) : G →* ParitySign := by
  classical
  refine { toFun := fun x => if x ∈ H then 1 else signMinus
           map_one' := by simp
           map_mul' := ?_ }
  intro a b
  have rule := mul_mem_iff_of_index_two (a := a) (b := b) idx
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
    simp_all [signMinusSquare]

@[simp] theorem indexTwoParityMapOneIff (H : Subgroup G) (idx : H.index = 2) (x : G) :
    indexTwoParityMap H idx x = 1 ↔ x ∈ H := by
  classical
  by_cases hx : x ∈ H <;> simp [indexTwoParityMap, hx, signsDistinct]

private theorem indexTwoParityMapMinusIff (H : Subgroup G) (idx : H.index = 2) (x : G) :
    indexTwoParityMap H idx x = signMinus ↔ x ∉ H := by
  classical
  by_cases hx : x ∈ H <;> simp [indexTwoParityMap, hx, signsDistinct.symm]

private theorem indexTwoParityMapKernel (H : Subgroup G) (idx : H.index = 2) :
    (indexTwoParityMap H idx).ker = H := by
  ext x
  exact indexTwoParityMapOneIff H idx x

private theorem indexTwoParityMapSurjective (H : Subgroup G) (idx : H.index = 2) :
    Function.Surjective (indexTwoParityMap H idx) := by
  obtain ⟨a, ha⟩ := chooseOutside H (indexTwoProper H idx)
  intro x
  rcases signsExhaust x with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨a, (indexTwoParityMapMinusIff H idx a).mpr ha⟩

private theorem ontoSignKernelIndexByTwoCosets (f : G →* ParitySign) (onto : Function.Surjective f) :
    f.ker.index = 2 := by
  obtain ⟨a, ha⟩ := onto signMinus
  let K := f.ker
  let label : Bool → G ⧸ K := fun b => if b then (a : G ⧸ K) else ((1 : G) : G ⧸ K)
  have different : (a : G ⧸ K) ≠ ((1 : G) : G ⧸ K) := by
    intro eq
    have mem : a ∈ K := by simpa using QuotientGroup.eq.mp eq.symm
    exact signsDistinct (ha.symm.trans (MonoidHom.mem_ker.mp mem))
  have inj : Function.Injective label := by
    intro x y eq
    cases x <;> cases y
    · rfl
    · exact (different eq.symm).elim
    · exact (different eq).elim
    · rfl
  have surj : Function.Surjective label := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rcases signsExhaust (f x) with hx | hx
    · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
      change f (1⁻¹ * x) = 1
      simpa using hx
    · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
      change f (a⁻¹ * x) = 1
      rw [map_mul, map_inv, ha, hx, inv_mul_cancel]
  exact (Nat.card_congr (Equiv.ofBijective label ⟨inj, surj⟩)).symm.trans (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

private theorem ontoSignIsKernelParity (f : G →* ParitySign) (onto : Function.Surjective f) :
    f = indexTwoParityMap f.ker (ontoSignKernelIndexByTwoCosets f onto) := by
  ext x
  rcases signsExhaust (f x) with hx | hx
  · exact hx.trans ((indexTwoParityMapOneIff f.ker (ontoSignKernelIndexByTwoCosets f onto) x).mpr hx).symm
  · refine hx.trans ((indexTwoParityMapMinusIff f.ker (ontoSignKernelIndexByTwoCosets f onto) x).mpr ?_).symm
    exact fun h => signsDistinct (hx.symm.trans (MonoidHom.mem_ker.mp h))

private theorem twoPointExhaustion {X : Type*} [Finite X] (two : Nat.card X = 2)
    {a b : X} (different : a ≠ b) (x : X) : x = a ∨ x = b := by
  classical
  let : Fintype X := Fintype.ofFinite _
  have full : ({a,b} : Finset X) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [different, ← Nat.card_eq_fintype_card, two]
  have m : x ∈ ({a,b} : Finset X) := full.symm ▸ Finset.mem_univ _
  simpa only [Finset.mem_insert, Finset.mem_singleton] using m

private theorem indexTwoLeftExhaustion (H : Subgroup G) (idx : H.index = 2) {a : G}
    (outside : a ∉ H) (x : G ⧸ H) : x = ((1 : G) : G ⧸ H) ∨ x = (a : G ⧸ H) := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp (by rw [idx]; decide)
  have ne : ((1 : G) : G ⧸ H) ≠ (a : G ⧸ H) := fun eq => outside (by simpa using QuotientGroup.eq.mp eq)
  exact twoPointExhaustion (H.index_eq_card.symm.trans idx) ne x

private theorem cutIndex (H K : Subgroup G) (idx : H.index = 2) :
    H.relIndex K = 2 ↔ ¬ K ≤ H := by
  let : H.Normal := normal_of_index_eq_two idx
  have dvd := relIndex_dvd_index_of_normal (H := H) (K := K)
  rw [idx] at dvd
  rcases (Nat.dvd_prime Nat.prime_two).mp dvd with one | two
  · simp [one, relIndex_eq_one.mp one]
  · have hn : ¬ K ≤ H := fun h => by have := relIndex_eq_one.mpr h; omega
    simp [two, hn]


private theorem distinctIndexTwoIncomparable (H K : Subgroup G) (hh : H.index = 2)
    (hk : K.index = 2) (different : H ≠ K) : ¬ H ≤ K := by
  intro sub
  have tower := relIndex_mul_index sub
  rw [hh, hk] at tower
  have one : H.relIndex K = 1 := by omega
  exact different (le_antisymm sub (relIndex_eq_one.mp one))

private noncomputable def indexTwoThirdParity (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2) :
    G →* ParitySign where
  toFun x := indexTwoParityMap H hh x * indexTwoParityMap K hk x
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    ac_rfl

private noncomputable def indexTwoThirdSubgroup (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2) :
    Subgroup G := (indexTwoThirdParity H K hh hk).ker

private theorem indexTwoThirdMembers (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2) (g : G) :
    g ∈ indexTwoThirdSubgroup H K hh hk ↔ (g ∈ H ↔ g ∈ K) := by
  change indexTwoParityMap H hh g * indexTwoParityMap K hk g = 1 ↔ _
  by_cases a : g ∈ H <;> by_cases b : g ∈ K
  · rw [(indexTwoParityMapOneIff H hh g).mpr a, (indexTwoParityMapOneIff K hk g).mpr b]
    simp [a, b]
  · rw [(indexTwoParityMapOneIff H hh g).mpr a, (indexTwoParityMapMinusIff K hk g).mpr b]
    simp [a, b, signsDistinct]
  · rw [(indexTwoParityMapMinusIff H hh g).mpr a, (indexTwoParityMapOneIff K hk g).mpr b]
    simp [a, b, signsDistinct]
  · rw [(indexTwoParityMapMinusIff H hh g).mpr a, (indexTwoParityMapMinusIff K hk g).mpr b]
    simp [a, b, signMinusSquare]

private theorem parityPairSameCoset (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (x y : G) :
    y ∈ x • (↑(H ⊓ K) : Set G) ↔
      indexTwoParityMap H hh x = indexTwoParityMap H hh y ∧
        indexTwoParityMap K hk x = indexTwoParityMap K hk y := by
  have forOne (L : Subgroup G) (hl : L.index = 2) :
      x⁻¹ * y ∈ L ↔ indexTwoParityMap L hl x = indexTwoParityMap L hl y := by
    rw [← indexTwoParityMapOneIff L hl (x⁻¹ * y), map_mul, map_inv]
    constructor
    · intro h
      have e := congrArg (fun z => indexTwoParityMap L hl x * z) h
      simpa only [mul_inv_cancel_left, mul_one] using e.symm
    · intro h
      rw [h, inv_mul_cancel]
  rw [mem_leftCoset_iff]
  change x⁻¹ * y ∈ H ∧ x⁻¹ * y ∈ K ↔ _
  rw [forOne H hh, forOne K hk]

private theorem parityPairSameMembership (H : Subgroup G) (hh : H.index = 2) (x y : G) :
    indexTwoParityMap H hh x = indexTwoParityMap H hh y ↔ (x ∈ H ↔ y ∈ H) := by
  classical
  by_cases a : x ∈ H <;> by_cases b : y ∈ H <;>
    simp [indexTwoParityMap, a, b, signsDistinct, signsDistinct.symm]

private theorem indexTwoFourCosetsByParity (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (different : H ≠ K) :
    H.relIndex K = 2 ∧ K.relIndex H = 2 ∧ (H ⊓ K).index = 4 ∧
      ∃ x ∈ K, ∃ y ∈ H, x ∉ H ∧ y ∉ K ∧
        x • (↑(H ⊓ K) : Set G) = (K : Set G) \ H ∧
        y • (↑(H ⊓ K) : Set G) = (H : Set G) \ K ∧
        (x*y) • (↑(H ⊓ K) : Set G) = ((H : Set G) ∪ K)ᶜ := by
  have hn := distinctIndexTwoIncomparable H K hh hk different
  have kn := distinctIndexTwoIncomparable K H hk hh different.symm
  have krel := (cutIndex H K hh).mpr kn
  have hrel := (cutIndex K H hk).mpr hn
  have tower := relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  rw [inf_relIndex_left, hrel, hh] at tower
  obtain ⟨x, xK, xH⟩ := (not_le_iff_exists_mem_notMem).mp kn
  obtain ⟨y, yH, yK⟩ := (not_le_iff_exists_mem_notMem).mp hn
  have xyH : x*y ∉ H := fun m => xH ((mul_mem_iff_of_index_two hh).mp m |>.mpr yH)
  have xyK : x*y ∉ K := fun m => yK ((mul_mem_iff_of_index_two hk).mp m |>.mp xK)
  refine ⟨krel, hrel, tower.symm, x, xK, y, yH, xH, yK, ?_, ?_, ?_⟩
  · ext z
    rw [parityPairSameCoset H K hh hk, parityPairSameMembership H hh, parityPairSameMembership K hk]
    simp [xK, xH, and_comm]
  · ext z
    rw [parityPairSameCoset H K hh hk, parityPairSameMembership H hh, parityPairSameMembership K hk]
    simp [yH, yK]
  · ext z
    rw [parityPairSameCoset H K hh hk, parityPairSameMembership H hh, parityPairSameMembership K hk]
    simp [xyH, xyK]

private theorem indexTwoThirdHasIndexAndIsDifferent (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (different : H ≠ K) :
    let L := indexTwoThirdSubgroup H K hh hk
    L.index = 2 ∧ L ≠ H ∧ L ≠ K ∧
      ∃ hl : L.index = 2, indexTwoParityMap L hl = indexTwoThirdParity H K hh hk := by
  let L := indexTwoThirdSubgroup H K hh hk
  let f := indexTwoThirdParity H K hh hk
  obtain ⟨_, _, _, x, xK, y, yH, xH, yK, _⟩ := indexTwoFourCosetsByParity H K hh hk different
  have xL : x ∉ L := fun e => xH ((indexTwoThirdMembers H K hh hk x).mp e |>.mpr xK)
  have yL : y ∉ L := fun e => yK ((indexTwoThirdMembers H K hh hk y).mp e |>.mp yH)
  have onto : Function.Surjective f := by
    intro z
    rcases signsExhaust z with rfl | rfl
    · exact ⟨1, f.map_one⟩
    · refine ⟨y, ?_⟩
      change indexTwoParityMap H hh y * indexTwoParityMap K hk y = signMinus
      rw [(indexTwoParityMapOneIff H hh y).mpr yH, (indexTwoParityMapMinusIff K hk y).mpr yK, one_mul]
  have idx : L.index = 2 := ontoSignKernelIndexByTwoCosets f onto
  change L.index = 2 ∧ L ≠ H ∧ L ≠ K ∧ ∃ hl, indexTwoParityMap L hl = f
  refine ⟨idx, ?_, ?_, idx, (ontoSignIsKernelParity f onto).symm⟩
  · intro eq
    exact yL (eq.symm ▸ yH)
  · intro eq
    exact xL (eq.symm ▸ xK)

private theorem indexTwoContainingSubgroupAsTwoCosets (D M : Subgroup G)
    (inc : D ≤ M) (rel : D.relIndex M = 2) {m : G} (mM : m ∈ M) (mD : m ∉ D) :
    (M : Set G) = (D : Set G) ∪ (m • (D : Set G)) := by
  ext x
  constructor
  · intro hx
    let xM : M := ⟨x, hx⟩
    let rep : M := ⟨m, mM⟩
    rcases indexTwoLeftExhaustion (D.subgroupOf M) rel (a := rep) mD
        (xM : M ⧸ D.subgroupOf M) with equal | equal
    · have h := QuotientGroup.eq.mp equal.symm
      change 1⁻¹ * x ∈ D at h
      exact Or.inl (by simpa using h)
    · have h := QuotientGroup.eq.mp equal.symm
      change m⁻¹ * x ∈ D at h
      exact Or.inr ((mem_leftCoset_iff m).mpr h)
  · rintro (h | h)
    · exact inc h
    · obtain ⟨d, hd, rfl⟩ := Set.mem_smul_set.mp h
      exact M.mul_mem mM (inc hd)

private theorem indexTwoThirdOnlyOtherOverIntersection (H K M : Subgroup G)
    (hh : H.index = 2) (hk : K.index = 2) (hm : M.index = 2) (different : H ≠ K)
    (inc : H ⊓ K ≤ M) :
    M = H ∨ M = K ∨ M = indexTwoThirdSubgroup H K hh hk := by
  let D := H ⊓ K
  let L := indexTwoThirdSubgroup H K hh hk
  have data := indexTwoFourCosetsByParity H K hh hk different
  obtain ⟨_, _, dSize, x, xK, y, yH, xH, yK, xSet, ySet, xySet⟩ := data
  have incD : D ≤ M := inc
  have eqSize : D.index = 4 := dSize
  have rel : D.relIndex M = 2 := by
    have e := relIndex_mul_index incD
    rw [hm, eqSize] at e
    omega
  have proper : ¬ M ≤ D := by
    intro back
    have same : D = M := le_antisymm incD back
    have contradicts := dSize
    change D.index = 4 at contradicts
    rw [same, hm] at contradicts
    omega
  obtain ⟨m, mM, mD⟩ := (not_le_iff_exists_mem_notMem).mp proper
  have decomposition := indexTwoContainingSubgroupAsTwoCosets D M inc rel mM mD
  have equalCosets (p : G) (hp : m ∈ p • (D : Set G)) :
      m • (D : Set G) = p • (D : Set G) :=
    ((leftCoset_eq_iff D).mpr ((mem_leftCoset_iff p).mp hp)).symm
  by_cases inH : m ∈ H <;> by_cases inK : m ∈ K
  · exact (mD ⟨inH, inK⟩).elim
  · left
    apply SetLike.coe_injective
    have lies : m ∈ y • (D : Set G) := ySet.symm ▸ (show m ∈ (H : Set G) \ K from ⟨inH,inK⟩)
    rw [decomposition, equalCosets y lies, ySet]
    ext g
    change ((g ∈ H ∧ g ∈ K) ∨ (g ∈ H ∧ g ∉ K)) ↔ g ∈ H
    tauto
  · right
    left
    apply SetLike.coe_injective
    have lies : m ∈ x • (D : Set G) := xSet.symm ▸ (show m ∈ (K : Set G) \ H from ⟨inK,inH⟩)
    rw [decomposition, equalCosets x lies, xSet]
    ext g
    change ((g ∈ H ∧ g ∈ K) ∨ (g ∈ K ∧ g ∉ H)) ↔ g ∈ K
    tauto
  · right
    right
    apply SetLike.coe_injective
    have lies : m ∈ (x*y) • (D : Set G) :=
      xySet.symm ▸ (show m ∈ ((H : Set G) ∪ K)ᶜ from fun h => h.elim inH inK)
    rw [decomposition, equalCosets (x*y) lies, xySet]
    ext g
    change ((g ∈ H ∧ g ∈ K) ∨ ¬ (g ∈ H ∨ g ∈ K)) ↔ g ∈ L
    rw [indexTwoThirdMembers]
    tauto

private theorem indexTwoOutsideIntersectionInExactlyOne (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (g : G) (outside : g ∉ H ⊓ K) :
    (g ∈ H ∧ g ∉ K ∧ g ∉ indexTwoThirdSubgroup H K hh hk) ∨
    (g ∉ H ∧ g ∈ K ∧ g ∉ indexTwoThirdSubgroup H K hh hk) ∨
    (g ∉ H ∧ g ∉ K ∧ g ∈ indexTwoThirdSubgroup H K hh hk) := by
  rw [Subgroup.mem_inf] at outside
  simp only [indexTwoThirdMembers]
  tauto

/-- Source: grp.cosets.two-subgroups-of-index-two. -/
theorem twoSubgroupsOfIndexTwo (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 2)
    (different : H ≠ K) :
    let D := H ⊓ K
    (¬ H ≤ K) ∧ (¬ K ≤ H) ∧ K.relIndex H = 2 ∧ H.relIndex K = 2 ∧ D.index = 4 ∧
    (Set.range (fun g : G => g • (D : Set G)) =
      {(D : Set G), (H : Set G) \ K, (K : Set G) \ H, ((H : Set G) ∪ K)ᶜ}) ∧
    ∃ (L : Subgroup G) (hl : L.index = 2),
      (L : Set G) = (D : Set G) ∪ ((H : Set G) ∪ K)ᶜ ∧ L ≠ H ∧ L ≠ K ∧
      (∀ g, indexTwoParityMap L hl g = indexTwoParityMap H hh g * indexTwoParityMap K hk g) ∧
      (∀ M : Subgroup G, M.index = 2 ∧ D ≤ M ↔ M = H ∨ M = K ∨ M = L) ∧
      (∀ g : G, g ∉ D →
        (g ∈ H ∧ g ∉ K ∧ g ∉ L) ∨ (g ∉ H ∧ g ∈ K ∧ g ∉ L) ∨
          (g ∉ H ∧ g ∉ K ∧ g ∈ L)) := by
  obtain ⟨kr, hr, di, x, xK, y, yH, xH, yK, xSet, ySet, xySet⟩ :=
    indexTwoFourCosetsByParity H K hh hk different
  obtain ⟨li, lh, lk, hl, parity⟩ := indexTwoThirdHasIndexAndIsDifferent H K hh hk different
  refine ⟨distinctIndexTwoIncomparable H K hh hk different,
    distinctIndexTwoIncomparable K H hk hh different.symm, hr, kr, di, ?_,
    indexTwoThirdSubgroup H K hh hk, hl, ?_, lh, lk, ?_, ?_, ?_⟩
  · ext s
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      have same (a : G) (hH : (g ∈ H ↔ a ∈ H)) (hK : (g ∈ K ↔ a ∈ K)) :
          g • (↑(H ⊓ K) : Set G) = a • (↑(H ⊓ K) : Set G) := by
        ext t
        simp only [parityPairSameCoset H K hh hk, parityPairSameMembership]
        tauto
      by_cases gH : g ∈ H <;> by_cases gK : g ∈ K
      · left
        exact leftCoset_mem_leftCoset _ ⟨gH, gK⟩
      · exact Or.inr (Or.inl ((same y (by simp [gH, yH]) (by simp [gK, yK])).trans ySet))
      · exact Or.inr (Or.inr (Or.inl ((same x (by simp [gH, xH]) (by simp [gK, xK])).trans xSet)))
      · have xyH : x*y ∉ H := fun m => xH ((mul_mem_iff_of_index_two hh).mp m |>.mpr yH)
        have xyK : x*y ∉ K := fun m => yK ((mul_mem_iff_of_index_two hk).mp m |>.mp xK)
        exact Or.inr (Or.inr (Or.inr ((same (x*y) (by simp [gH, xyH]) (by simp [gK, xyK])).trans xySet)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, leftCoset_mem_leftCoset _ (one_mem _)⟩
      · exact ⟨y, ySet⟩
      · exact ⟨x, xSet⟩
      · exact ⟨x*y, xySet⟩
  · ext g
    change g ∈ indexTwoThirdSubgroup H K hh hk ↔ (g ∈ H ∧ g ∈ K) ∨ ¬ (g ∈ H ∨ g ∈ K)
    rw [indexTwoThirdMembers]
    tauto
  · intro g
    rw [parity]
    rfl
  · intro M
    constructor
    · rintro ⟨hm, inc⟩
      exact indexTwoThirdOnlyOtherOverIntersection H K M hh hk hm different inc
    · rintro (rfl | rfl | rfl)
      · exact ⟨hh, inf_le_left⟩
      · exact ⟨hk, inf_le_right⟩
      · exact ⟨li, fun _ h => (indexTwoThirdMembers H K hh hk _).mpr ⟨fun _ => h.2, fun _ => h.1⟩⟩
  · exact indexTwoOutsideIntersectionInExactlyOne H K hh hk

end Arche.Lessons.Cosets.Statements.TwoSubgroupsOfIndexTwo
