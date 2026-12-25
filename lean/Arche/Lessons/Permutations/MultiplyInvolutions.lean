import Arche.Lessons.Permutations.AutOfS6
import Arche.Lessons.Permutations.AutByOrdersOfProducts
import Arche.Lessons.SmallSimple.Synthemes

/-!
`grp.permutations.outer-automorphism-of-s6.proof-multiply-two-involutions`: what an automorphism of
the symmetric group of degree 6 that is not inner does to the classes, read from the products of
two transpositions. The images of the classes are found without the sizes of the classes.
-/

namespace Arche.Lessons.Permutations.MultiplyInvolutions

open Equiv Equiv.Perm AutOfS6 AutByOrdersOfProducts ProductsOfInvolutions
open SmallSimple.Synthemes (sixAut Pentads act swap_fixes_none card_pentads IsSyntheme hexagon s₀ t₀
  syntheme_R T₀_pentad E R mem_congr congr_pair)

local notation "S₆" => Perm (Fin 6)

/-- The subgroup of the inner automorphisms. -/
abbrev Inn : Subgroup (MulAut S₆) := MonoidHom.range MulAut.conj

/-! ### Classes and cycle types -/

/-- An automorphism carries classes to classes, and the classes are the cycle types. -/
lemma sameType (φ : MulAut S₆) {x y : S₆} (h : x.cycleType = y.cycleType) :
    (φ x).cycleType = (φ y).cycleType :=
  isConj_iff_cycleType_eq.mp (φ.toMonoidHom.map_isConj (isConj_iff_cycleType_eq.mpr h))

/-- If one element of the type `m` goes to the type `m'`, then the inverse carries every element of
the type `m'` to the type `m`. -/
lemma backType (φ : MulAut S₆) {x g : S₆} (h : g.cycleType = (φ x).cycleType) :
    (φ⁻¹ g).cycleType = x.cycleType := by
  simpa using sameType φ⁻¹ h

lemma inv_not_inner {φ : MulAut S₆} (h : φ ∉ Inn) : φ⁻¹ ∉ Inn := fun k => h (Inn.inv_mem_iff.mp k)

lemma inner_of_kept {φ : MulAut S₆} (h : ∀ t : S₆, t.IsSwap → (φ t).IsSwap) : φ ∈ Inn := by
  obtain ⟨σ, hσ⟩ := AutOfSn.preservingTranspositionsIsInner 6 φ h
  exact ⟨σ, MulEquiv.ext fun x => (hσ x).symm⟩

/-! ### Step 1: an automorphism that is not inner -/

/-- The action on the six pentads carries transpositions to products of three disjoint
transpositions, and an inner automorphism carries transpositions to transpositions. -/
theorem exists_not_inner : ∃ φ : MulAut S₆, φ ∉ Inn ∧ (φ (swap 0 1)).cycleType = {2, 2, 2} := by
  classical
  let _ : Fintype (Pentads (Fin 6)) := Fintype.ofFinite _
  let e : Pentads (Fin 6) ≃ Fin 6 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, card_pentads (by simp)])
  have h : (sixAut e (swap 0 1)).cycleType = {2, 2, 2} := by
    -- the image has order 2 and no fixed points
    obtain ⟨k, -, -, hk⟩ := (AutOfSn.primeOrderCycleType 6 2 Nat.prime_two (sixAut e (swap 0 1))).mp
      (by rw [MulEquiv.orderOf_eq, ← lcm_cycleType]; decide)
    have full : (sixAut e (swap 0 1)).supportFinset = Finset.univ := by
      ext i
      simp only [mem_supportFinset_iff, Finset.mem_univ, iff_true]
      intro fix
      refine swap_fixes_none (α := Fin 6) (by simp) (show (0 : Fin 6) ≠ 1 by decide) (e.symm i) ?_
      exact e.injective (Eq.trans fix (e.apply_symm_apply i).symm)
    have sum := sum_cycleType (sixAut e (swap 0 1))
    rw [full, hk] at sum
    simp at sum
    rw [hk, show k = 3 by omega]
    decide
  refine ⟨sixAut e, ?_, h⟩
  rintro ⟨σ, hσ⟩
  rw [← hσ, MulAut.conj_apply, cycleType_conj] at h
  revert h
  decide

/-! ### Step 2: the involutions -/

/-- The two elements of `T₂` in the prose, whose product has order 4. -/
lemma four_occurs : 4 ∈ orders 6 2 := by
  refine ⟨swap 0 1 * swap 2 3, ?_, swap 1 2 * swap 4 5, ?_, ?_⟩
  · change _ = _; decide
  · change _ = _; decide
  · rw [← lcm_cycleType]; decide

theorem swaps_to_triples {φ : MulAut S₆} (h : φ ∉ Inn) : φ '' T 6 1 = T 6 3 := by
  obtain ⟨k, hk, fit, image⟩ := imageIsSomeClass (by decide) φ
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact absurd (inner_of_kept fun t ht => mem_T_one.mp (image ▸ ⟨t, mem_T_one.mpr ht, rfl⟩)) h
  · obtain ⟨x, hx, y, hy, hq⟩ := ordersOfImage φ image ▸ four_occurs
    have := (productsOfTwoConjugateInvolutions 6 (by decide)).1.1 x hx y hy
    omega
  · exact image

theorem triples_to_swaps {φ : MulAut S₆} (h : φ ∉ Inn) : φ '' T 6 3 = T 6 1 := by
  rw [← swaps_to_triples (inv_not_inner h), ← Set.image_comp]
  convert Set.image_id _
  ext x : 1
  exact φ.apply_symm_apply x

/-! ### Step 4: hexagons -/

/-- A fixed element of `T₃`; its pairs are the three alternate sides `s₀` of the hexagon. -/
def x₀ : S₆ := swap 0 1 * swap 2 3 * swap 4 5
/-- Its pairs are the other three sides `t₀`. -/
def y₀ : S₆ := swap 1 2 * swap 3 4 * swap 5 0

/-- The pairs of a permutation, drawn as edges. -/
def pairs (x : S₆) : Finset (Finset (Fin 6)) := Finset.univ.image fun i => {i, x i}

lemma pairs_conj (σ x : S₆) : pairs (σ * x * σ⁻¹) = R σ (pairs x) := by
  ext p
  obtain ⟨p, rfl⟩ := (E σ).surjective p
  rw [mem_congr]
  simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨σ⁻¹ i, (E σ).injective ?_⟩
    rw [← hi, congr_pair]
    simp
  · rintro ⟨i, rfl⟩
    refine ⟨σ i, ?_⟩
    rw [congr_pair]
    simp

/-- An element of `T₃` is read from its pairs. -/
lemma of_pairs {x : S₆} (hx : ∀ i, x (x i) = i) {a b : Fin 6} (hab : a ≠ b)
    (h : {a, b} ∈ pairs x) : x a = b := by
  simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at h
  obtain ⟨i, hi⟩ := h
  have ha : a ∈ ({i, x i} : Finset (Fin 6)) := hi ▸ by simp
  have hb : b ∈ ({i, x i} : Finset (Fin 6)) := hi ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · rfl
  · exact hx _
  · exact absurd rfl hab

lemma mem_T_three {x : S₆} : x ∈ T 6 3 ↔ x.cycleType = {2, 2, 2} := Iff.rfl

lemma conj_x₀ {x : S₆} (hx : x ∈ T 6 3) : ∃ σ : S₆, σ * x₀ * σ⁻¹ = x :=
  isConj_iff.mp (isConj_iff_cycleType_eq.mpr
    ((by decide : x₀.cycleType = {2, 2, 2}).trans (mem_T_three.mp hx).symm))

lemma triple_facts {x : S₆} (hx : x ∈ T 6 3) :
    (∀ i, x (x i) = i) ∧ (∀ i, x i ≠ i) ∧ IsSyntheme (pairs x) := by
  obtain ⟨σ, rfl⟩ := conj_x₀ hx
  have a : ∀ i, x₀ (x₀ i) = i := by decide
  have b : ∀ i, x₀ i ≠ i := by decide
  refine ⟨fun i => by simp [a], fun i h => b (σ⁻¹ i) ?_, ?_⟩
  · apply σ.injective
    simpa using h
  · rw [pairs_conj, show pairs x₀ = s₀ by decide]
    exact syntheme_R σ (T₀_pentad.2.1 _ (by decide))

/-- If the pairs of `x` are those of `y`, then `x = y`. -/
lemma pairs_inj {x y : S₆} (hx : x ∈ T 6 3) (hy : y ∈ T 6 3) (h : pairs x = pairs y) : x = y := by
  ext i : 1
  refine (of_pairs (triple_facts hy).1 ((triple_facts hx).2.1 i).symm ?_).symm
  rw [← h]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- A common pair: the product fixes its two points, and it is the identity or lies in `T₂`. The
finite check runs over the permutations `y`, after the points are renamed so that `x = x₀`. -/
lemma common_pair : ∀ y : S₆, (∀ i, y (y i) = i) → (∀ i, y i ≠ i) → (∃ i, x₀ i = y i) →
    x₀ * y = 1 ∨ (x₀ * y).cycleType = {2, 2} := by decide +kernel

/-- The products of two elements of `T₃`. -/
theorem product_of_triples {x y : S₆} (hx : x ∈ T 6 3) (hy : y ∈ T 6 3) :
    ((∃ i, x i = y i) → (∀ i, x i = y i → (x * y) i = i ∧ (x * y) (x i) = x i) ∧
      (x * y = 1 ∨ (x * y).cycleType = {2, 2})) ∧
    ((∀ i, x i ≠ y i) → (x * y).cycleType = {3, 3}) := by
  obtain ⟨xx, xn, xs⟩ := triple_facts hx
  obtain ⟨yy, yn, ys⟩ := triple_facts hy
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨fun j hj => ⟨by rw [mul_apply, ← hj, xx], by rw [mul_apply, hj, yy, ← hj]⟩, ?_⟩
    obtain ⟨σ, rfl⟩ := conj_x₀ hx
    have e : σ * x₀ * σ⁻¹ * y = σ * (x₀ * (σ⁻¹ * y * σ)) * σ⁻¹ := by group
    have := common_pair (σ⁻¹ * y * σ) (fun i => by simp [yy])
      (fun i h => yn (σ i) (by simpa using congrArg σ h))
      ⟨σ⁻¹ i, σ.injective (by simpa using hi)⟩
    rw [e, cycleType_conj]
    exact this.imp (fun h => by rw [h]; group) id
  · intro ne
    have disj : Disjoint (pairs x) (pairs y) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      simp only [pairs, Finset.mem_image, Finset.mem_univ, true_and] at hp
      obtain ⟨i, rfl⟩ := hp
      exact ne i (of_pairs yy (xn i).symm hq).symm
    -- the hexagon
    obtain ⟨e, hs, ht⟩ := hexagon (by simp) xs ys disj
    have ex : e * x₀ * e⁻¹ = x := by
      refine pairs_inj ?_ hx ?_
      · rw [mem_T_three, cycleType_conj]; decide
      · rw [pairs_conj, ← hs, show pairs x₀ = s₀ by decide]
    have ey : e * y₀ * e⁻¹ = y := by
      refine pairs_inj ?_ hy ?_
      · rw [mem_T_three, cycleType_conj]; decide
      · rw [pairs_conj, ← ht, show pairs y₀ = t₀ by decide]
    rw [← ex, ← ey, show e * x₀ * e⁻¹ * (e * y₀ * e⁻¹) = e * (x₀ * y₀) * e⁻¹ by group,
      cycleType_conj]
    decide

/-- Step 4: a 3-cycle is a product of two transpositions, so its image is a product of two elements
of `T₃` of order 3. -/
theorem three_to_double {φ : MulAut S₆} (h : φ ∉ Inn) {x : S₆} (hx : x.cycleType = {3}) :
    (φ x).cycleType = {3, 3} := by
  have im : ∀ a b : Fin 6, a ≠ b → φ (swap a b) ∈ T 6 3 := fun a b hab =>
    swaps_to_triples h ▸ ⟨_, mem_T_one.mpr ⟨a, b, hab, rfl⟩, rfl⟩
  rw [sameType φ (hx.trans (by decide : ({3} : Multiset ℕ) = (swap 0 1 * swap 1 2 : S₆).cycleType))]
  have ord : orderOf (φ (swap 0 1) * φ (swap 1 2)) = 3 := by
    rw [← map_mul, φ.orderOf_eq, ← lcm_cycleType]
    decide
  obtain ⟨a, b⟩ := product_of_triples (im 0 1 (by decide)) (im 1 2 (by decide))
  rw [map_mul]
  by_cases c : ∃ i, φ (swap 0 1) i = φ (swap 1 2) i
  · rcases (a c).2 with g | g
    · rw [g, orderOf_one] at ord; omega
    · rw [← lcm_cycleType, g] at ord; exact absurd ord (by decide)
  · exact b (by simpa using c)

/-! ### Step 5: the table -/

/-- The sign of every permutation is preserved, because transpositions go to odd permutations. -/
theorem sign_kept {φ : MulAut S₆} (h : φ ∉ Inn) (g : S₆) : sign (φ g) = sign g := by
  have key : (sign : S₆ →* ℤˣ).comp φ.toMonoidHom = sign := by
    refine MonoidHom.eq_of_eqOn_dense closure_isSwap ?_
    intro t ht
    have : φ t ∈ T 6 3 := swaps_to_triples h ▸ ⟨t, mem_T_one.mpr ht, rfl⟩
    change sign (φ t) = sign t
    rw [IsSwap.sign_eq ht, sign_of_cycleType, mem_T_three.mp this]
    decide
  exact DFunLike.congr_fun key g

/-- The type of an element of `S₆` is one of the eleven, and the image has the same order. -/
lemma image_row (φ : MulAut S₆) (g : S₆) :
    (φ g).cycleType ∈ outerCycleTable.map Prod.fst ∧ (φ g).cycleType.lcm = g.cycleType.lcm :=
  ⟨outerCycleClasses.1 _, by simpa only [lcm_cycleType] using φ.orderOf_eq g⟩

lemma cube_of_six {g : S₆} (h : g.cycleType = {6}) : g ^ 3 ∈ T 6 3 := by
  have k : IsConj (List.formPerm [0, 1, 2, 3, 4, 5]) g :=
    isConj_iff_cycleType_eq.mpr (Eq.trans (by decide) h.symm)
  exact (isConj_iff_cycleType_eq.mp (k.pow 3)).symm.trans (by decide)

/-- The image of a 6-cycle has its cube in `T₁`, so it is not a 6-cycle. -/
theorem six_to_mixed {φ : MulAut S₆} (h : φ ∉ Inn) {x : S₆} (hx : x.cycleType = {6}) :
    (φ x).cycleType = {3, 2} := by
  have row : ∀ m ∈ outerCycleTable.map Prod.fst, m.lcm = 6 → m = {6} ∨ m = {3, 2} := by decide
  obtain ⟨hm, he⟩ := image_row φ x
  refine (row _ hm (he.trans (by rw [hx]; decide))).resolve_left fun k => ?_
  have a : φ x ^ 3 ∈ T 6 1 := by
    rw [← map_pow, ← triples_to_swaps h]
    exact ⟨_, cube_of_six hx, rfl⟩
  have b := cube_of_six k
  exact absurd (Eq.trans (Eq.symm a) b) (by decide)

/-- Orders 1, 4 and 5. -/
theorem kept_types {φ : MulAut S₆} (h : φ ∉ Inn) (g : S₆)
    (hg : g.cycleType ∈ ([0, {4}, {4, 2}, {5}] : List (Multiset ℕ))) :
    (φ g).cycleType = g.cycleType := by
  have unique : ∀ a ∈ ([0, {4}, {4, 2}, {5}] : List (Multiset ℕ)),
      ∀ b ∈ outerCycleTable.map Prod.fst, b.lcm = a.lcm →
        (-1 : ℤˣ) ^ (b.sum + b.card) = (-1) ^ (a.sum + a.card) → b = a := by decide
  obtain ⟨hm, he⟩ := image_row φ g
  exact unique _ hg _ hm he (by rw [← sign_of_cycleType, ← sign_of_cycleType, sign_kept h])

/-- One direction of the table, for every automorphism that is not inner. -/
theorem table_forward {φ : MulAut S₆} (h : φ ∉ Inn) (g : S₆) (row)
    (hr : row ∈ outerCycleTable) (hg : g.cycleType = row.1) : (φ g).cycleType = row.2.1 := by
  have h' := inv_not_inner h
  -- the inverse carries one class onto the other
  have back : ∀ {m m' : Multiset ℕ}, (∃ x : S₆, x.cycleType = m) →
      (∀ x : S₆, x.cycleType = m → (φ⁻¹ x).cycleType = m') → g.cycleType = m' →
        (φ g).cycleType = m := by
    rintro m m' ⟨x, hx⟩ hm hg
    have := backType φ⁻¹ (hg.trans (hm x hx).symm)
    rwa [inv_inv, hx] at this
  have two : g.cycleType = {2, 2} → (φ g).cycleType = {2, 2} := by
    intro hg
    have row : ∀ m ∈ outerCycleTable.map Prod.fst, m.lcm = 2 →
        m = {2} ∨ m = {2, 2} ∨ m = {2, 2, 2} := by decide
    obtain ⟨hm, he⟩ := image_row φ g
    rcases row _ hm (he.trans (by rw [hg]; decide)) with k | k | k
    · have : φ g ∈ T 6 1 := k
      rw [← triples_to_swaps h] at this
      obtain ⟨x, hx, e⟩ := this
      rw [φ.injective e, mem_T_three, hg] at hx
      exact absurd hx (by decide)
    · exact k
    · have : φ g ∈ T 6 3 := k
      rw [← swaps_to_triples h] at this
      obtain ⟨x, hx, e⟩ := this
      rw [φ.injective e] at hx
      exact absurd (hg.symm.trans hx) (by decide)
  simp only [outerCycleTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (kept_types h g (by rw [hg]; decide)).trans hg
  · exact (swaps_to_triples h ▸ ⟨g, hg, rfl⟩ : φ g ∈ T 6 3)
  · exact two hg
  · exact (triples_to_swaps h ▸ ⟨g, hg, rfl⟩ : φ g ∈ T 6 1)
  · exact three_to_double h hg
  · exact back ⟨swap 0 1 * swap 1 2, by decide⟩ (fun _ => three_to_double h') hg
  · exact (kept_types h g (by rw [hg]; decide)).trans hg
  · exact (kept_types h g (by rw [hg]; decide)).trans hg
  · exact (kept_types h g (by rw [hg]; decide)).trans hg
  · exact six_to_mixed h hg
  · exact back ⟨List.formPerm [0, 1, 2, 3, 4, 5], by decide⟩ (fun _ => six_to_mixed h') hg

/-! ### Step 3: two that are not inner -/

theorem product_inner {ψ φ : MulAut S₆} (hψ : ψ ∉ Inn) (hφ : φ ∉ Inn) : ψ * φ ∈ Inn := by
  refine inner_of_kept fun t ht => mem_T_one.mp ?_
  rw [← triples_to_swaps hψ, ← swaps_to_triples hφ]
  exact ⟨φ t, ⟨t, mem_T_one.mpr ht, rfl⟩, rfl⟩

theorem inner_index : Inn.index = 2 := by
  obtain ⟨φ₀, h₀, -⟩ := exists_not_inner
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr
    ⟨φ₀⁻¹, inv_not_inner h₀, fun ψ => ?_⟩
  by_cases hψ : ψ ∈ Inn
  · exact Or.inr hψ
  · exact Or.inl (product_inner hψ (inv_not_inner h₀))

/-- The centre is trivial, so the inner automorphisms form a copy of the group. -/
theorem inner_copy : Nonempty (S₆ ≃* Inn) := by
  have inj : Function.Injective (MulAut.conj : S₆ →* MulAut S₆) := by
    refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
    have : g ∈ Subgroup.center S₆ := Subgroup.mem_center_iff.mpr fun x => by
      have := DFunLike.congr_fun hg x
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
      exact this.symm
    rwa [Conjugacy.conjCentreFinByRedirecting 6 (by decide), Subgroup.mem_bot] at this
  exact ⟨MonoidHom.ofInjective inj⟩

/-- `grp.permutations.outer-automorphism-of-s6`, parts 1 to 3, by
`grp.permutations.outer-automorphism-of-s6.proof-multiply-two-involutions`. The rows of
`outerCycleTable` are the type of a class, the type of its image and the number of its elements;
Mathlib leaves the fixed points out of the cycle type. -/
theorem multiplyInvolutions :
    -- 1
    (∃ φ : MulAut S₆, φ ∉ Inn) ∧
    -- 2
    ((∀ g : S₆, g.cycleType ∈ outerCycleTable.map Prod.fst) ∧
      ∀ row ∈ outerCycleTable,
        (Finset.univ.filter fun g : S₆ => g.cycleType = row.1).card = row.2.2 ∧
        ∀ φ : MulAut S₆, φ ∉ Inn →
          φ '' {g | g.cycleType = row.1} = {g | g.cycleType = row.2.1}) ∧
    -- 3
    (∀ ψ φ : MulAut S₆, ψ ∉ Inn → φ ∉ Inn → ψ * φ ∈ Inn) ∧
    Inn.index = 2 ∧ Nonempty (S₆ ≃* Inn) ∧ Nat.card (MulAut S₆) = 1440 ∧
    ∃ _ : Inn.Normal, Nat.card (MulAut S₆ ⧸ Inn) = 2 := by
  refine ⟨exists_not_inner.imp fun _ h => h.1, ⟨outerCycleClasses.1, fun row hr =>
    ⟨(outerCycleClasses.2 row hr).1, fun φ h => ?_⟩⟩, fun _ _ => product_inner, inner_index,
    inner_copy, ?_, Subgroup.normal_of_index_eq_two inner_index, inner_index⟩
  · have rev : ∀ r ∈ outerCycleTable, (r.2.1, r.1, r.2.2) ∈ outerCycleTable := by decide
    refine Set.Subset.antisymm ?_ fun g hg => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact table_forward h g row hr hg
    · exact ⟨φ⁻¹ g, table_forward (inv_not_inner h) g _ (rev row hr) hg, φ.apply_symm_apply g⟩
  · obtain ⟨e⟩ := inner_copy
    rw [← Inn.index_mul_card, inner_index, ← Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
    decide

end Arche.Lessons.Permutations.MultiplyInvolutions
