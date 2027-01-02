import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Order.CompleteSublattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Complete sublattices of invariant subgroups

For a set `E` of endomorphisms of `G`, the subgroups `H` with `α(H) ⊆ H` for all `α ∈ E` form a
complete sublattice of the lattice of subgroups. Two proofs: elementwise for every set of
endomorphisms, and by lattice automorphisms for the subgroups fixed by a set of automorphisms.
The product of subgroups is the product of sets, written `(M : Set G) * N`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.Order.NormalSubgroupLattice

open scoped Pointwise

variable {G : Type*} [Group G]

/-- A set of subgroups is a complete sublattice if it contains the infimum and the supremum, taken
among all subgroups, of each of its subsets, the empty one included. -/
def IsCompleteSublattice (S : Set (Subgroup G)) : Prop :=
  ∀ T ⊆ S, sInf T ∈ S ∧ sSup T ∈ S

/-- The subgroups `H` with `α(H) ⊆ H` for every `α ∈ E`. -/
def invariant (E : Set (G →* G)) : Set (Subgroup G) := {H | ∀ α ∈ E, H.map α ≤ H}

/-- The set of inner automorphisms `x ↦ g x g⁻¹`, as endomorphisms. -/
def innerMaps (G : Type*) [Group G] : Set (G →* G) := {α | ∃ g : G, ∀ x, α x = g * x * g⁻¹}

/-- The set of automorphisms, as endomorphisms. -/
def automorphisms (G : Type*) [Group G] : Set (G →* G) := {α | Function.Bijective α}

/-- A complete sublattice is a complete lattice with the order, the infima and the suprema of the
lattice of all subgroups. -/
theorem IsCompleteSublattice.completeLattice {S : Set (Subgroup G)} (hS : IsCompleteSublattice S) :
    ∃ _ : CompleteLattice S, (∀ a b : S, a ≤ b ↔ (a : Subgroup G) ≤ b) ∧
      ∀ T : Set S, ((sSup T : S) : Subgroup G) = sSup (Subtype.val '' T) ∧
        ((sInf T : S) : Subgroup G) = sInf (Subtype.val '' T) := by
  let C : CompleteSublattice (Subgroup G) :=
    { carrier := S
      supClosed' := fun a ha b hb => sSup_pair (a := a) (b := b) ▸
        (hS {a, b} (Set.insert_subset ha (Set.singleton_subset_iff.2 hb))).2
      infClosed' := fun a ha b hb => sInf_pair (a := a) (b := b) ▸
        (hS {a, b} (Set.insert_subset ha (Set.singleton_subset_iff.2 hb))).1
      sSupClosed' := fun T hT => (hS T hT).2
      sInfClosed' := fun T hT => (hS T hT).1 }
  exact ⟨inferInstanceAs (CompleteLattice C), fun _ _ => Iff.rfl, fun T =>
    ⟨CompleteSublattice.coe_sSup (L := C) T, CompleteSublattice.coe_sInf (L := C) T⟩⟩

/-! ## Proof A: element by element -/

/-- Statement 1. An endomorphism maps an intersection into the intersection of the images; the
preimage of the join is a subgroup that contains every member, hence contains the join. -/
theorem invariant_complete (E : Set (G →* G)) : IsCompleteSublattice (invariant E) := by
  intro T hT
  refine ⟨fun α hα => ?_, fun α hα => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine Subgroup.mem_sInf.2 fun H hH => ?_
    exact hT hH α hα ⟨x, Subgroup.mem_sInf.1 hx H hH, rfl⟩
  · have hpre : sSup T ≤ (sSup T).comap α := by
      refine sSup_le fun H hH x hx => ?_
      exact (le_sSup hH : H ≤ sSup T) (hT hH α hα ⟨x, hx, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact hpre hx

/-- The subgroups invariant under the inner automorphisms are the normal subgroups. -/
theorem invariant_inner : invariant (innerMaps G) = {H : Subgroup G | H.Normal} := by
  ext H
  constructor
  · intro h
    exact ⟨fun x hx g => h (MulAut.conj g).toMonoidHom ⟨g, fun _ => rfl⟩ ⟨x, hx, rfl⟩⟩
  · rintro h α ⟨g, hg⟩ _ ⟨x, hx, rfl⟩
    rw [hg]
    exact (show H.Normal from h).conj_mem x hx g

/-- For permuting subgroups the join is the product set. -/
theorem join_eq_product (H K : Subgroup G) (h : (H : Set G) * K = (K : Set G) * H) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * K := by
  let P : Subgroup G :=
    { carrier := (H : Set G) * K
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        obtain ⟨c', hc', b', hb', e⟩ : b * c ∈ (H : Set G) * K := h ▸ ⟨b, hb, c, hc, rfl⟩
        refine ⟨a * c', H.mul_mem ha hc', b' * d, K.mul_mem hb' hd, ?_⟩
        change a * c' * (b' * d) = a * b * (c * d)
        change c' * b' = b * c at e
        rw [mul_assoc, ← mul_assoc c', e]
        group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change (a * b)⁻¹ ∈ (H : Set G) * K
        rw [h, mul_inv_rev]
        exact ⟨b⁻¹, K.inv_mem hb, a⁻¹, H.inv_mem ha, rfl⟩ }
  refine Set.Subset.antisymm ?_ ?_
  · have : H ⊔ K ≤ P := sup_le (fun a ha => ⟨a, ha, 1, K.one_mem, mul_one a⟩)
      fun b hb => ⟨1, H.one_mem, b, hb, one_mul b⟩
    exact this
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (H ⊔ K).mul_mem ((le_sup_left : H ≤ H ⊔ K) ha) ((le_sup_right : K ≤ H ⊔ K) hb)

/-- A normal subgroup permutes with every subgroup. -/
theorem normal_permutes (M N : Subgroup G) (hN : N.Normal) :
    (M : Set G) * N = (N : Set G) * M := by
  ext x
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩
    exact ⟨m * n * m⁻¹, hN.conj_mem n hn m, m, hm, by group⟩
  · rintro ⟨n, hn, m, hm, rfl⟩
    exact ⟨m, hm, m⁻¹ * n * m⁻¹⁻¹, hN.conj_mem n hn m⁻¹, by group⟩

/-- The product of two normal subgroups is normal, by conjugating each factor. -/
theorem join_normal {M N : Subgroup G} (hM : M.Normal) (hN : N.Normal) : (M ⊔ N).Normal := by
  have hjoin := join_eq_product M N (normal_permutes M N hN)
  refine ⟨fun x hx g => ?_⟩
  have hx' : x ∈ (M : Set G) * N := hjoin ▸ hx
  obtain ⟨m, hm, n, hn, rfl⟩ := hx'
  have : g * (m * n) * g⁻¹ ∈ (M : Set G) * N :=
    ⟨g * m * g⁻¹, hM.conj_mem m hm g, g * n * g⁻¹, hN.conj_mem n hn g, by group⟩
  rw [← hjoin] at this
  exact this

/-- The cited description of a join: the finite products of elements of the members. -/
theorem mem_join_iff (T : Set (Subgroup G)) (x : G) :
    x ∈ sSup T ↔ ∃ l : List G, (∀ y ∈ l, ∃ H ∈ T, y ∈ H) ∧ l.prod = x := by
  constructor
  · intro hx
    let W : Subgroup G :=
      { carrier := {x | ∃ l : List G, (∀ y ∈ l, ∃ H ∈ T, y ∈ H) ∧ l.prod = x}
        one_mem' := ⟨[], by simp⟩
        mul_mem' := by
          rintro _ _ ⟨l, hl, rfl⟩ ⟨k, hk, rfl⟩
          exact ⟨l ++ k, fun y hy => (List.mem_append.1 hy).elim (hl y) (hk y), List.prod_append⟩
        inv_mem' := by
          rintro _ ⟨l, hl, rfl⟩
          refine ⟨(l.map fun y => y⁻¹).reverse, fun y hy => ?_, (List.prod_inv_reverse l).symm⟩
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
          obtain ⟨H, hH, hzH⟩ := hl z hz
          exact ⟨H, hH, H.inv_mem hzH⟩ }
    have hle : sSup T ≤ W := sSup_le fun H hH y hy =>
      ⟨[y], fun z hz => ⟨H, hH, List.mem_singleton.1 hz ▸ hy⟩, List.prod_singleton⟩
    exact hle hx
  · rintro ⟨l, hl, rfl⟩
    refine Subgroup.list_prod_mem _ fun y hy => ?_
    obtain ⟨H, hH, hyH⟩ := hl y hy
    exact (le_sSup hH : H ≤ sSup T) hyH

/-- For finitely many normal subgroups the join is the product, by induction on their number. -/
theorem join_list (l : List (Subgroup G)) : (∀ N ∈ l, N.Normal) →
    (sSup {N | N ∈ l}).Normal ∧
      ((sSup {N | N ∈ l} : Subgroup G) : Set G) = (l.map fun N : Subgroup G => (N : Set G)).prod := by
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    have : {N : Subgroup G | N ∈ ([] : List (Subgroup G))} = ∅ := by
      ext
      simp
    rw [this, sSup_empty]
    exact ⟨inferInstance, Subgroup.coe_bot⟩
  | append_singleton l N ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun M hM => h M (List.mem_append.2 (Or.inl hM))
    have hN : N.Normal := h N (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
    have : sSup {M | M ∈ l ++ [N]} = sSup {M | M ∈ l} ⊔ N := by
      have : {M | M ∈ l ++ [N]} = {M | M ∈ l} ∪ {N} := by
        ext M
        exact List.mem_append.trans (or_congr_right List.mem_singleton)
      rw [this, sSup_union, sSup_singleton]
    rw [this]
    refine ⟨join_normal h1 hN, ?_⟩
    rw [join_eq_product _ _ (normal_permutes _ N hN), h2, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]

/-- The remark after the theorem: `α(H) ⊆ H` for all automorphisms, `α(H) = H` for all
automorphisms, and Mathlib's definition of a characteristic subgroup say the same. -/
theorem invariant_automorphisms :
    invariant (automorphisms G) = {H : Subgroup G | H.Characteristic} ∧
    invariant (automorphisms G) = {H : Subgroup G | ∀ α : G ≃* G, H.map α.toMonoidHom = H} := by
  have key : invariant (automorphisms G) =
      {H : Subgroup G | ∀ α : G ≃* G, H.map α.toMonoidHom = H} := by
    ext H
    constructor
    · intro h α
      refine le_antisymm (h α.toMonoidHom α.bijective) fun x hx => ?_
      exact ⟨α.symm x, h α.symm.toMonoidHom α.symm.bijective ⟨x, hx, rfl⟩, α.apply_symm_apply x⟩
    · intro h α hα
      exact (h (MulEquiv.ofBijective α hα)).le
  refine ⟨?_, key⟩
  rw [key]
  ext H
  exact Subgroup.characteristic_iff_map_eq.symm

/-- `grp.order.normal-subgroup-lattice.proof-conjugate-each-factor`. The invariant subgroups for any
set of endomorphisms form a complete sublattice; the normal subgroups are the case of the inner
automorphisms; joins of normal subgroups are products; the characteristic and the fully invariant
subgroups are the cases of all automorphisms and of all endomorphisms. -/
theorem invariant_subgroups (G : Type*) [Group G] :
    -- a complete sublattice is a complete lattice with the same meets and joins
    (∀ S : Set (Subgroup G), IsCompleteSublattice S →
      ∃ _ : CompleteLattice S, (∀ a b : S, a ≤ b ↔ (a : Subgroup G) ≤ b) ∧
        ∀ T : Set S, ((sSup T : S) : Subgroup G) = sSup (Subtype.val '' T) ∧
          ((sInf T : S) : Subgroup G) = sInf (Subtype.val '' T)) ∧
    -- 1
    (∀ E : Set (G →* G), IsCompleteSublattice (invariant E)) ∧
    -- 2
    (invariant (innerMaps G) = {H : Subgroup G | H.Normal} ∧
      IsCompleteSublattice {H : Subgroup G | H.Normal} ∧
      (⊥ : Subgroup G).Normal ∧ (⊤ : Subgroup G).Normal) ∧
    -- 3
    ((∀ M N : Subgroup G, M.Normal → N.Normal →
        ((M ⊔ N : Subgroup G) : Set G) = (M : Set G) * N ∧ (M : Set G) * N = (N : Set G) * M ∧
          (M ⊔ N).Normal) ∧
      (∀ T : Set (Subgroup G), (∀ N ∈ T, N.Normal) → ∀ x : G,
        x ∈ sSup T ↔ ∃ l : List G, (∀ y ∈ l, ∃ N ∈ T, y ∈ N) ∧ l.prod = x) ∧
      (∀ l : List (Subgroup G), (∀ N ∈ l, N.Normal) →
        ((sSup {N | N ∈ l} : Subgroup G) : Set G) = (l.map fun N : Subgroup G => (N : Set G)).prod)) ∧
    -- 4
    (invariant (automorphisms G) = {H : Subgroup G | H.Characteristic} ∧
      invariant (automorphisms G) = {H : Subgroup G | ∀ α : G ≃* G, H.map α.toMonoidHom = H} ∧
      IsCompleteSublattice {H : Subgroup G | H.Characteristic} ∧
      IsCompleteSublattice {H : Subgroup G | ∀ α : G →* G, H.map α ≤ H}) := by
  refine ⟨fun S hS => hS.completeLattice, invariant_complete,
    ⟨invariant_inner, invariant_inner (G := G) ▸ invariant_complete _, inferInstance, inferInstance⟩,
    ⟨fun M N hM hN => ⟨join_eq_product M N (normal_permutes M N hN), normal_permutes M N hN,
      join_normal hM hN⟩, fun T _ x => mem_join_iff T x, fun l hl => (join_list l hl).2⟩,
    invariant_automorphisms.1, invariant_automorphisms.2,
    (invariant_automorphisms (G := G)).1 ▸ invariant_complete _, ?_⟩
  have : {H : Subgroup G | ∀ α : G →* G, H.map α ≤ H} = invariant Set.univ := by
    ext H
    exact ⟨fun h α _ => h α, fun h α => h α (Set.mem_univ α)⟩
  exact this ▸ invariant_complete _

/-! ## Proof B: fixed points of lattice automorphisms -/

/-- The subgroups `H` with `α(H) = H` for every `α ∈ A`. -/
def fixed (A : Set (G ≃* G)) : Set (Subgroup G) := {H | ∀ α ∈ A, H.map α.toMonoidHom = H}

/-- The automorphism `H ↦ α(H)` of the lattice of subgroups. -/
def onSubgroups (α : G ≃* G) : Subgroup G ≃o Subgroup G where
  toFun H := H.map α.toMonoidHom
  invFun H := H.map α.symm.toMonoidHom
  left_inv H := by
    ext x
    simp [Subgroup.mem_map]
  right_inv H := by
    ext x
    simp [Subgroup.mem_map]
  map_rel_iff' {H K} := by
    refine ⟨fun h x hx => ?_, fun h => Subgroup.map_mono h⟩
    obtain ⟨y, hy, hxy⟩ := h ⟨x, hx, rfl⟩
    exact α.injective hxy ▸ hy

/-- A lattice automorphism carries the supremum and the infimum of a set of subgroups to those of the
image. If it fixes each member, the image is the same set. -/
theorem fixed_complete (A : Set (G ≃* G)) : IsCompleteSublattice (fixed A) := by
  intro T hT
  have himage : ∀ α ∈ A, onSubgroups α '' T = T := by
    intro α hα
    ext H
    constructor
    · rintro ⟨K, hK, rfl⟩
      rw [show onSubgroups α K = K from hT hK α hα]
      exact hK
    · exact fun hH => ⟨H, hH, hT hH α hα⟩
  refine ⟨fun α hα => ?_, fun α hα => ?_⟩
  · change onSubgroups α (sInf T) = sInf T
    rw [OrderIso.map_sInf, ← sInf_image, himage α hα]
  · change onSubgroups α (sSup T) = sSup T
    rw [OrderIso.map_sSup, ← sSup_image, himage α hα]

/-- If `A` is closed under inverses, `α(H) ⊆ H` for all `α ∈ A` already gives `α(H) = H`. -/
theorem fixed_eq_invariant (A : Set (G ≃* G)) (hA : ∀ α ∈ A, α.symm ∈ A) :
    fixed A = {H : Subgroup G | ∀ α ∈ A, H.map α.toMonoidHom ≤ H} := by
  ext H
  refine ⟨fun h α hα => (h α hα).le, fun h α hα => le_antisymm (h α hα) fun x hx => ?_⟩
  exact ⟨α.symm x, h α.symm (hA α hα) ⟨x, hx, rfl⟩, α.apply_symm_apply x⟩

/-- The inner automorphisms are closed under inverses, and the subgroups they fix are the normal
ones. -/
theorem fixed_inner :
    (∀ α ∈ Set.range (MulAut.conj : G → MulAut G), α.symm ∈ Set.range (MulAut.conj : G → MulAut G)) ∧
    fixed (Set.range (MulAut.conj : G → MulAut G)) = {H : Subgroup G | H.Normal} := by
  have hclosed : ∀ α ∈ Set.range (MulAut.conj : G → MulAut G),
      α.symm ∈ Set.range (MulAut.conj : G → MulAut G) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, map_inv MulAut.conj g⟩
  refine ⟨hclosed, ?_⟩
  rw [fixed_eq_invariant _ hclosed]
  ext H
  constructor
  · exact fun h => ⟨fun x hx g => h _ ⟨g, rfl⟩ ⟨x, hx, rfl⟩⟩
  · rintro h _ ⟨g, rfl⟩ _ ⟨x, hx, rfl⟩
    exact (show H.Normal from h).conj_mem x hx g

/-- Doubling, as an automorphism of the additive group of the rational numbers. -/
def doubling : ℚ ≃+ ℚ where
  toFun x := 2 * x
  invFun x := x / 2
  left_inv x := by ring
  right_inv x := by ring
  map_add' x y := by ring

/-- The integers are carried into themselves by doubling, and are not fixed by it. -/
theorem integers_invariant_not_fixed :
    (Int.castAddHom ℚ).range.map doubling.toAddMonoidHom ≤ (Int.castAddHom ℚ).range ∧
    (Int.castAddHom ℚ).range.map doubling.toAddMonoidHom ≠ (Int.castAddHom ℚ).range := by
  constructor
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨2 * n, ?_⟩
    change ((2 * n : ℤ) : ℚ) = 2 * (n : ℚ)
    push_cast
    ring
  · intro h
    have h1 : (1 : ℚ) ∈ (Int.castAddHom ℚ).range := ⟨1, Int.cast_one⟩
    rw [← h] at h1
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := h1
    have h2 : 2 * (n : ℚ) = 1 := hn
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega

/-- `grp.order.normal-subgroup-lattice.proof-fixed-points-of-lattice-automorphisms`. The subgroups
fixed by a set of automorphisms form a complete sublattice; if the set is closed under inverses they
are the subgroups carried into themselves; the normal and the characteristic subgroups are the cases
of the inner automorphisms and of all automorphisms. The last clause is the example of the integers
in the rational numbers, for which closure under inverses is needed. -/
theorem fixed_subgroups (G : Type*) [Group G] :
    (∀ A : Set (G ≃* G), IsCompleteSublattice (fixed A)) ∧
    (∀ A : Set (G ≃* G), (∀ α ∈ A, α.symm ∈ A) →
      fixed A = {H : Subgroup G | ∀ α ∈ A, H.map α.toMonoidHom ≤ H} ∧
      IsCompleteSublattice {H : Subgroup G | ∀ α ∈ A, H.map α.toMonoidHom ≤ H}) ∧
    (fixed (Set.range (MulAut.conj : G → MulAut G)) = {H : Subgroup G | H.Normal} ∧
      IsCompleteSublattice {H : Subgroup G | H.Normal}) ∧
    (fixed (Set.univ : Set (G ≃* G)) = {H : Subgroup G | H.Characteristic} ∧
      IsCompleteSublattice {H : Subgroup G | H.Characteristic}) ∧
    ((Int.castAddHom ℚ).range.map doubling.toAddMonoidHom ≤ (Int.castAddHom ℚ).range ∧
      (Int.castAddHom ℚ).range.map doubling.toAddMonoidHom ≠ (Int.castAddHom ℚ).range) := by
  have hchar : fixed (Set.univ : Set (G ≃* G)) = {H : Subgroup G | H.Characteristic} := by
    ext H
    exact ⟨fun h => Subgroup.characteristic_iff_map_eq.2 fun α => h α (Set.mem_univ α),
      fun h α _ => Subgroup.characteristic_iff_map_eq.1 h α⟩
  exact ⟨fixed_complete, fun A hA => ⟨fixed_eq_invariant A hA,
      fixed_eq_invariant A hA ▸ fixed_complete A⟩,
    ⟨fixed_inner.2, (fixed_inner (G := G)).2 ▸ fixed_complete _⟩, ⟨hchar, hchar ▸ fixed_complete _⟩,
    integers_invariant_not_fixed⟩

end Arche.Lessons.GroupProofs.Order.NormalSubgroupLattice
