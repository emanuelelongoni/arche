import Arche.Lessons.GroupProofs.Cosets.ConjugationOfElements
import Arche.Lessons.GroupProofs.Foundations.WordsAndGenerators
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

/-!
# Conjugate subgroups

A conjugate of a subgroup is a subgroup of the same order and index; the conjugates are counted by
the index of the normaliser; conjugation respects intersections and joins.

`conj g x` is `g * x * g⁻¹` and `conjSet g S` is the set `g S g⁻¹`; both come from
`ConjugationOfElements`. A left coset is written `a • (H : Set G)`.
-/

namespace Arche.Lessons.GroupProofs.Cosets.ConjugateSubgroups

open ConjugationOfElements
open Foundations.WordsAndGenerators (W value letter generated_subgroup)
open scoped Cardinal Pointwise

variable {G : Type*} [Group G]

/-! ## The conjugate as an image under `c_g` -/

/-- `g H g⁻¹` as a subgroup: the image of `H` under `c_g`, which preserves products and inverses. -/
def conjSubgroup (g : G) (H : Subgroup G) : Subgroup G where
  carrier := conjSet g H
  one_mem' := ⟨1, H.one_mem, conj_one g⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, H.mul_mem hx hy, conj_mul g x y⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, H.inv_mem hx, conj_inv g x⟩

theorem coe_conjSubgroup (g : G) (H : Subgroup G) :
    (conjSubgroup g H : Set G) = conjSet g H := rfl

/-- The conjugate of a coset is a coset of the conjugate: `g (a H) g⁻¹ = (g a g⁻¹) (g H g⁻¹)`. -/
theorem conjSet_coset (g a : G) (S : Set G) :
    conjSet g (a • S) = conj g a • conjSet g S := by
  ext z
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨conj g h, ⟨h, hh, rfl⟩, (conj_mul g a h).symm⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨a * h, ⟨h, hh, rfl⟩, conj_mul g a h⟩

/-- The set of left cosets of `H`, as subsets of `G`. -/
def leftCosets (H : Subgroup G) : Set (Set G) := Set.range fun a : G => a • (H : Set G)

/-- `Φ(X) = g X g⁻¹`, from the left cosets of `H` to those of `g H g⁻¹`. -/
def cosetMap (g : G) (H : Subgroup G) (X : leftCosets H) : leftCosets (conjSubgroup g H) :=
  ⟨conjSet g X, by
    obtain ⟨_, a, rfl⟩ := X
    exact ⟨conj g a, (conjSet_coset g a H).symm⟩⟩

theorem cosetMap_bijective (g : G) (H : Subgroup G) : Function.Bijective (cosetMap g H) := by
  constructor
  · intro X Y e
    exact Subtype.ext (conjSet_injective g (congrArg Subtype.val e))
  · rintro ⟨_, b, rfl⟩
    refine ⟨⟨conj g⁻¹ b • (H : Set G), conj g⁻¹ b, rfl⟩, Subtype.ext ?_⟩
    change conjSet g (conj g⁻¹ b • (H : Set G)) = b • conjSet g H
    rw [conjSet_coset, conj_conj_inv]

/-- `grp.cosets.conjugate-subgroup.proof-image-under-conjugation`. The group `K` is the image of `H`
under `c_g`; the restriction of `c_g` is an isomorphism; `X ↦ g X g⁻¹` is a bijection of the sets of
left cosets; the equivalence relation comes from the composition rule for conjugations. -/
theorem conjugate_subgroup (g : G) (H : Subgroup G) :
    -- 1
    (∃ K : Subgroup G, (K : Set G) = {y | ∃ h ∈ H, g * h * g⁻¹ = y} ∧
      -- 2
      ((∃ e : H ≃* K, ∀ h : H, (e h : G) = g * h * g⁻¹) ∧ #K = #H) ∧
      -- 3
      (∃ e : leftCosets H ≃ leftCosets K,
        (∀ X, (e X : Set G) = {y | ∃ x ∈ (X : Set G), g * x * g⁻¹ = y}) ∧
        ∀ a : G, (e ⟨a • (H : Set G), a, rfl⟩ : Set G) = (g * a * g⁻¹) • (K : Set G)) ∧
      #(leftCosets K) = #(leftCosets H) ∧
      ∀ (n : ℕ) (a : Fin n → G),
        (Function.Injective (fun i => a i • (H : Set G)) ∧
          Set.range (fun i => a i • (H : Set G)) = leftCosets H) →
        Function.Injective (fun i => (g * a i * g⁻¹) • (K : Set G)) ∧
          Set.range (fun i => (g * a i * g⁻¹) • (K : Set G)) = leftCosets K) ∧
    -- 4
    Equivalence (fun H K : Subgroup G =>
      ∃ a : G, (K : Set G) = {y | ∃ h ∈ H, a * h * a⁻¹ = y}) := by
  constructor
  · let f : H → conjSubgroup g H := fun h => ⟨conj g h, h, h.2, rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y e
        exact Subtype.ext ((conj_bijective g).injective (congrArg Subtype.val e))
      · rintro ⟨_, h, hh, rfl⟩
        exact ⟨⟨h, hh⟩, rfl⟩
    let e : H ≃* conjSubgroup g H :=
      MulEquiv.ofBijective (MulHom.mk f fun x y => Subtype.ext (conj_mul g x y)) hf
    let E := Equiv.ofBijective (cosetMap g H) (cosetMap_bijective g H)
    refine ⟨conjSubgroup g H, rfl, ⟨⟨e, fun _ => rfl⟩, Cardinal.mk_congr e.symm.toEquiv⟩,
      ⟨E, fun _ => rfl, fun a => conjSet_coset g a H⟩, Cardinal.mk_congr E.symm, ?_⟩
    rintro n a ⟨distinct, all⟩
    have image : (fun i => (g * a i * g⁻¹) • (conjSubgroup g H : Set G)) =
        fun i => conjSet g (a i • (H : Set G)) := funext fun i => (conjSet_coset g (a i) H).symm
    rw [image]
    refine ⟨(conjSet_injective g).comp distinct, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨conj g (a i), (conjSet_coset g (a i) H).symm⟩
    · intro Y hY
      obtain ⟨⟨X, hX⟩, e'⟩ := (cosetMap_bijective g H).surjective ⟨Y, hY⟩
      rw [← all] at hX
      obtain ⟨i, rfl⟩ := hX
      exact ⟨i, congrArg Subtype.val e'⟩
  · change Equivalence (fun H K : Subgroup G => ∃ a : G, (K : Set G) = conjSet a H)
    refine ⟨fun H => ⟨1, (one_conjSet _).symm⟩, ?_, ?_⟩
    · rintro H K ⟨a, e⟩
      exact ⟨a⁻¹, by rw [e, conjSet_conjSet, inv_mul_cancel, one_conjSet]⟩
    · rintro H K L ⟨a, e⟩ ⟨b, e'⟩
      exact ⟨b * a, by rw [e', e, conjSet_conjSet]⟩

/-- `grp.cosets.conjugate-subgroup.proof-subgroup-test-directly`. The set `g H g⁻¹` contains `e`, and
`(g h g⁻¹) (g k g⁻¹)⁻¹ = g (h k⁻¹) g⁻¹`; the one-step subgroup test applies. -/
theorem conjugate_subgroup_closure (g : G) (H : Subgroup G) :
    ∃ K : Subgroup G, (K : Set G) = {y | ∃ h ∈ H, g * h * g⁻¹ = y} := by
  refine ⟨Subgroup.ofDiv {y | ∃ h ∈ H, g * h * g⁻¹ = y} ?_ ?_, rfl⟩
  · exact ⟨1, 1, H.one_mem, by rw [mul_one, mul_inv_cancel]⟩
  · rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
    refine ⟨h * k⁻¹, H.mul_mem hh (H.inv_mem hk), ?_⟩
    have inverse : (g * k * g⁻¹)⁻¹ = g * k⁻¹ * g⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      calc g * k * g⁻¹ * (g * k⁻¹ * g⁻¹) = g * (k * (g⁻¹ * g) * k⁻¹) * g⁻¹ := by
            simp only [mul_assoc]
        _ = 1 := by rw [inv_mul_cancel, mul_one, mul_inv_cancel, mul_one, mul_inv_cancel]
    rw [inverse]
    calc g * (h * k⁻¹) * g⁻¹ = g * h * (g⁻¹ * g) * k⁻¹ * g⁻¹ := by
          rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
      _ = g * h * g⁻¹ * (g * k⁻¹ * g⁻¹) := by simp only [mul_assoc]

/-! ## The number of conjugates -/

/-- `g` lies in the normaliser of `H` exactly when `g H g⁻¹ = H`. -/
theorem mem_normaliser (H : Subgroup G) (g : G) :
    g ∈ Subgroup.normalizer (H : Set G) ↔ conjSet g H = H := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x).mp hx
    · intro hy
      refine ⟨conj g⁻¹ y, (h _).mpr ?_, conj_conj_inv g y⟩
      change conj g (conj g⁻¹ y) ∈ H
      rwa [conj_conj_inv]
  · intro h x
    change x ∈ (H : Set G) ↔ conj g x ∈ (H : Set G)
    constructor
    · intro hx
      rw [← h]
      exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← h] at hx
      obtain ⟨y, hy, e⟩ := hx
      rwa [← (conj_bijective g).injective e]

/-- `a H a⁻¹ = b H b⁻¹` exactly when `b⁻¹ a` normalises `H`: conjugate both sides by `b⁻¹`. -/
theorem same_conjugate (H : Subgroup G) (a b : G) :
    conjSet a (H : Set G) = conjSet b H ↔ b⁻¹ * a ∈ Subgroup.normalizer (H : Set G) := by
  rw [mem_normaliser, ← (conjSet_injective b⁻¹).eq_iff, conjSet_conjSet, conjSet_conjSet,
    inv_mul_cancel, one_conjSet]

/-- `grp.cosets.conjugates-of-subgroup-count.proof-coset-bijection`. The two directions of
`same_conjugate` make the map well defined and injective; the tower `H ≤ N_G(H) ≤ G` gives the
divisibility. -/
theorem conjugates_of_subgroup_count (H : Subgroup G) :
    ∃ N : Subgroup G, (N : Set G) = {g | {y | ∃ h ∈ H, g * h * g⁻¹ = y} = (H : Set G)} ∧
      (∃ e : (G ⧸ N) ≃ {X : Set G | ∃ g : G, X = {y | ∃ h ∈ H, g * h * g⁻¹ = y}},
        ∀ g : G, (e (g : G ⧸ N) : Set G) = {y | ∃ h ∈ H, g * h * g⁻¹ = y}) ∧
      #{X : Set G | ∃ g : G, X = {y | ∃ h ∈ H, g * h * g⁻¹ = y}} = #(G ⧸ N) ∧
      (H.FiniteIndex → N.FiniteIndex ∧
        Nat.card {X : Set G | ∃ g : G, X = {y | ∃ h ∈ H, g * h * g⁻¹ = y}} = N.index ∧
        N.index ∣ H.index) := by
  let N := Subgroup.normalizer (H : Set G)
  let C : Set (Set G) := {X | ∃ g : G, X = conjSet g H}
  let f : G ⧸ N → C := Quotient.lift (fun g => (⟨conjSet g H, g, rfl⟩ : C)) (by
    intro a b h
    have h : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp h
    exact Subtype.ext ((same_conjugate H b a).mpr h).symm)
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      intro e
      exact QuotientGroup.eq.mpr ((same_conjugate H b a).mp (congrArg Subtype.val e).symm)
    · rintro ⟨_, g, rfl⟩
      exact ⟨(g : G ⧸ N), rfl⟩
  let e := Equiv.ofBijective f hf
  refine ⟨N, Set.ext (mem_normaliser H), ⟨e, fun _ => rfl⟩, Cardinal.mk_congr e.symm, fun finite => ?_⟩
  have tower : H.relIndex N * N.index = H.index := Subgroup.relIndex_mul_index H.le_normalizer
  refine ⟨⟨fun zero => finite.index_ne_zero ?_⟩, Nat.card_congr e.symm, Dvd.intro_left _ tower⟩
  rw [← tower, zero, mul_zero]

/-! ## Intersections and joins -/

/-- Conjugation by `g` respects generation, the intersection and the join of a family, and the
intersection and the join of two subgroups. -/
def RespectsMeetsAndJoins {ι : Type*} (g : G) (S : Set G) (H : ι → Subgroup G)
    (K L : Subgroup G) : Prop :=
  conjSet g (Subgroup.closure S : Set G) = Subgroup.closure (conjSet g S) ∧
  conjSet g (⋂ i, (H i : Set G)) = ⋂ i, conjSet g (H i) ∧
  conjSet g (Subgroup.closure (⋃ i, (H i : Set G)) : Set G) =
    Subgroup.closure (⋃ i, conjSet g (H i)) ∧
  conjSet g ((K : Set G) ∩ L) = conjSet g K ∩ conjSet g L ∧
  conjSet g ((K ⊔ L : Subgroup G) : Set G) = (conjSubgroup g K ⊔ conjSubgroup g L : Subgroup G)

/-- The case `S = ⋃ H_i` of the formula for generated subgroups gives the formula for joins. -/
theorem join_of_generated {ι : Type*} (g : G)
    (gen : ∀ S : Set G, conjSet g (Subgroup.closure S : Set G) = Subgroup.closure (conjSet g S))
    (H : ι → Subgroup G) :
    conjSet g (Subgroup.closure (⋃ i, (H i : Set G)) : Set G) =
      Subgroup.closure (⋃ i, conjSet g (H i)) := by
  have union : conjSet g (⋃ i, (H i : Set G)) = ⋃ i, conjSet g (H i) := Set.image_iUnion
  rw [gen, union]

/-- The same for two subgroups, with `S = K ∪ L`. -/
theorem binary_join_of_generated (g : G)
    (gen : ∀ S : Set G, conjSet g (Subgroup.closure S : Set G) = Subgroup.closure (conjSet g S))
    (K L : Subgroup G) :
    conjSet g ((K ⊔ L : Subgroup G) : Set G) =
      (conjSubgroup g K ⊔ conjSubgroup g L : Subgroup G) := by
  have union : conjSet g ((K : Set G) ∪ L) = conjSet g K ∪ conjSet g L := Set.image_union _ _ _
  rw [Subgroup.sup_eq_closure, gen, union, Subgroup.sup_eq_closure]
  rfl

/-- A bijection carries the intersection of a family of sets to the intersection of the images. -/
theorem image_inter {X ι : Type*} (f : X → X) (hf : Function.Bijective f) (A : ι → Set X) :
    f '' (⋂ i, A i) = ⋂ i, f '' A i := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact Set.mem_iInter.mpr fun i => ⟨z, Set.mem_iInter.mp hz i, rfl⟩
  · intro hy
    obtain ⟨z, rfl⟩ := hf.surjective y
    refine ⟨z, Set.mem_iInter.mpr fun i => ?_, rfl⟩
    obtain ⟨w, hw, e⟩ := Set.mem_iInter.mp hy i
    rwa [← hf.injective e]

/-- One inclusion, from minimality: `g ⟨S⟩ g⁻¹` is a subgroup that contains `g S g⁻¹`. -/
theorem generated_le (g : G) (S : Set G) :
    (Subgroup.closure (conjSet g S) : Set G) ⊆ conjSet g (Subgroup.closure S : Set G) := by
  have h : Subgroup.closure (conjSet g S) ≤ conjSubgroup g (Subgroup.closure S) :=
    (Subgroup.closure_le _).mpr (Set.image_mono Subgroup.subset_closure)
  exact h

/-- `grp.cosets.conjugation-respects-meets-and-joins.proof-order-preserving-bijection`. Bijections
preserve intersections; the generated subgroup is the smallest one containing the set, used for `g`
and for `g⁻¹`; joins are the case of a union. -/
theorem meets_and_joins_by_order {ι : Type*} (g : G) (S : Set G) (H : ι → Subgroup G)
    (K L : Subgroup G) : RespectsMeetsAndJoins g S H K L := by
  have gen : ∀ S : Set G,
      conjSet g (Subgroup.closure S : Set G) = Subgroup.closure (conjSet g S) := by
    intro S
    refine Set.Subset.antisymm ?_ (generated_le g S)
    have back := generated_le g⁻¹ (conjSet g S)
    rw [conjSet_conjSet, inv_mul_cancel, one_conjSet] at back
    have h : conjSet g (Subgroup.closure S : Set G) ⊆
        conjSet g (conjSet g⁻¹ (Subgroup.closure (conjSet g S) : Set G)) := Set.image_mono back
    rwa [conjSet_conjSet, mul_inv_cancel, one_conjSet] at h
  have inter := fun {κ : Type} (A : κ → Set G) => image_inter (conj g) (conj_bijective g) A
  refine ⟨gen S, image_inter (conj g) (conj_bijective g) _, join_of_generated g gen H, ?_,
    binary_join_of_generated g gen K L⟩
  have two := inter fun b : Bool => cond b (K : Set G) L
  rw [← Set.inter_eq_iInter] at two
  refine two.trans ?_
  rw [Set.inter_eq_iInter]
  exact Set.iInter_congr fun b => by cases b <;> rfl

/-- Conjugate a letter of a word in `S`: a letter of a word in `g S g⁻¹` with the same sign. -/
def conjLetter (g : G) {S : Set G} (p : S × Bool) : conjSet g S × Bool :=
  (⟨conj g p.1, p.1, p.1.2, rfl⟩, p.2)

/-- Conjugating a word conjugates each letter. -/
theorem conj_value (g : G) {S : Set G} (l : List (S × Bool)) :
    conj g (value l) = value (l.map (conjLetter g)) := by
  induction l with
  | nil => exact conj_one g
  | cons p l ih =>
    have one_letter : conj g (letter p) = letter (conjLetter g p) := by
      obtain ⟨x, ε⟩ := p
      cases ε
      · exact conj_inv g x
      · rfl
    change conj g (letter p * value l) = letter (conjLetter g p) * value (l.map (conjLetter g))
    rw [ConjugationOfElements.conj_mul, one_letter, ih]

/-- `y ∈ g A g⁻¹` if and only if `g⁻¹ y g ∈ A`. -/
theorem mem_conjSet (g y : G) (A : Set G) : y ∈ conjSet g A ↔ g⁻¹ * y * g ∈ A := by
  have e : g⁻¹ * y * g = conj g⁻¹ y := by rw [conj, inv_inv]
  rw [e]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rwa [conj_inv_conj]
  · intro h
    exact ⟨_, h, conj_conj_inv g y⟩

/-- `grp.cosets.conjugation-respects-meets-and-joins.proof-conjugate-the-words`. The generated
subgroup is the set of values of words, and conjugation turns words in `S` into words in `g S g⁻¹`,
all of them; intersections are compared element by element. -/
theorem meets_and_joins_by_words {ι : Type*} (g : G) (S : Set G) (H : ι → Subgroup G)
    (K L : Subgroup G) : RespectsMeetsAndJoins g S H K L := by
  have words : ∀ S : Set G, (Subgroup.closure S : Set G) = W S := fun S =>
    (generated_subgroup S).2.2.2.2.symm.trans (generated_subgroup S).2.1
  have gen : ∀ S : Set G,
      conjSet g (Subgroup.closure S : Set G) = Subgroup.closure (conjSet g S) := by
    intro S
    rw [words, words]
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact ⟨l.map (conjLetter g), conj_value g l⟩
    · rintro _ ⟨l', rfl⟩
      have onto : Function.Surjective (conjLetter g (S := S)) := by
        rintro ⟨⟨_, s, hs, rfl⟩, ε⟩
        exact ⟨(⟨s, hs⟩, ε), rfl⟩
      obtain ⟨l, rfl⟩ := List.map_surjective_iff.mpr onto l'
      exact ⟨value l, ⟨l, rfl⟩, conj_value g l⟩
  refine ⟨gen S, ?_, join_of_generated g gen H, ?_, binary_join_of_generated g gen K L⟩
  · ext y
    simp only [Set.mem_iInter, mem_conjSet]
  · ext y
    simp only [Set.mem_inter_iff, mem_conjSet]

end Arche.Lessons.GroupProofs.Cosets.ConjugateSubgroups
