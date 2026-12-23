import Arche.Lessons.SmallSimple.Mathieu
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Six points out of twelve

The images of `B = {0, 1, -1, ∞, ω, ω'}` under `M₁₂`: any five of the twelve points lie in
exactly one of them, and there are `132`.
-/

namespace Arche.Lessons.SmallSimple.Blocks

open Mathieu Extension MulAction Pt
open scoped Pointwise

/-- The set `B` of six points. -/
def B : Finset Pt := {fin 0, fin 1, fin (-1), inf, om, om'}

/-- The set `𝓑` of all images `gB` with `g ∈ M₁₂`. -/
def Images : Set (Finset Pt) := {S | ∃ g ∈ M12, S = B.image g}

theorem card_B : B.card = 6 := by decide

/-- `M₁₂` is sharply transitive on lists of five points. -/
theorem sharp : SharplyTransitive M12 5 Set.univ := mathieu.1.2.2.2

theorem sharp_eq {g h : M12} (a : Fin 5 → Pt) (ha : Function.Injective a)
    (e : ∀ i, g • a i = h • a i) : g = h := by
  obtain ⟨k, -, hk⟩ := sharp.2 a (fun i => h • a i) ha
    (fun _ _ he => ha (h.1.injective he)) (fun _ => trivial) (fun _ => trivial)
  exact Subtype.ext ((hk g ⟨g.2, e⟩).trans (hk h ⟨h.2, fun _ => rfl⟩).symm)

/-- Five of the six points of `B`. -/
def five : Fin 5 → Pt := ![fin 0, fin 1, inf, om, om']
theorem five_inj : Function.Injective five := by decide
theorem five_mem : ∀ i, five i ∈ B := by decide

/-- A set of five points as a list. -/
theorem list_of_card {s : Finset Pt} (hs : s.card = 5) :
    ∃ a : Fin 5 → Pt, Function.Injective a ∧ (∀ i, a i ∈ s) ∧ ∀ p ∈ s, ∃ i, a i = p :=
  let e := s.equivFinOfCardEq hs
  ⟨fun i => e.symm i, fun _ _ h => e.symm.injective (Subtype.ext h), fun i => (e.symm i).2,
    fun p hp => ⟨e ⟨p, hp⟩, by simp⟩⟩

/-- Step 1: every five points lie in at least one set of `𝓑`. -/
theorem existence {s : Finset Pt} (hs : s.card = 5) : ∃ g : M12, s ⊆ g • B := by
  obtain ⟨a, ha, -, h⟩ := list_of_card hs
  obtain ⟨g, ⟨hg, hga⟩, -⟩ := sharp.2 five a five_inj ha (fun _ => trivial) (fun _ => trivial)
  refine ⟨⟨g, hg⟩, fun p hp => ?_⟩
  obtain ⟨i, rfl⟩ := h p hp
  rw [← hga i]
  exact Finset.smul_mem_smul_finset (a := (⟨g, hg⟩ : M12)) (five_mem i)

/-! ### Step 2: the group of the set -/

/-- The group `U` of all `g ∈ M₁₂` with `gB = B`. -/
abbrev U : Subgroup M12 := stabilizer M12 B

theorem U_mem (g : U) (p : Pt) : (g : M12) • p ∈ B ↔ p ∈ B := by
  conv_lhs => rw [← mem_stabilizer_iff.1 g.2]
  exact Finset.smul_mem_smul_finset_iff _

/-- The action of `U` on `B`. -/
def φ : U →* Equiv.Perm B where
  toFun g := (g : M12).1.subtypePerm (U_mem g)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem mem_U {g : M12} (h : ∀ p ∈ B, g • p ∈ B) : g ∈ U := by
  refine mem_stabilizer_iff.2 (Finset.eq_of_subset_of_card_le (fun q hq => ?_)
    (Finset.card_smul_finset g B).ge)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_smul_finset.1 hq
  exact h p hp

/-- An element of `M₁₂` that exchanges two points of `B` and fixes the other four. -/
theorem swap_mem {g : Equiv.Perm Pt} (hg : g ∈ M12) (a b : B)
    (h : ∀ p : B, g p = Equiv.swap a b p) : Equiv.swap a b ∈ φ.range := by
  have hU : (⟨g, hg⟩ : M12) ∈ U := mem_U fun p hp => by
    change g p ∈ B
    rw [h ⟨p, hp⟩]
    exact Subtype.prop _
  exact ⟨⟨⟨g, hg⟩, hU⟩, Equiv.ext fun p => Subtype.ext (h p)⟩

def b0 : B := ⟨fin 0, by decide⟩
def b1 : B := ⟨fin 1, by decide⟩
def bm : B := ⟨fin (-1), by decide⟩
def bi : B := ⟨inf, by decide⟩
def bo : B := ⟨om, by decide⟩
def bo' : B := ⟨om', by decide⟩

theorem M9_le12 : M9 ≤ M12 := M9_le.trans (M10_le.trans M11_le)

/-- `z ↦ -z`. -/
def neg : Equiv.Perm Pt := lift (- ·) (- ·) (by simp) (by simp)
theorem neg_mem : neg ∈ M12 :=
  M9_le12 (mem_M9_of_form (a := -1) (b := 0) (by decide) ⟨rfl, rfl, rfl, by decide⟩)

theorem swap_1m : Equiv.swap b1 bm ∈ φ.range := swap_mem neg_mem _ _ (by decide)
theorem swap_01 : Equiv.swap b0 b1 ∈ φ.range :=
  swap_mem (mul_mem (M9_le12 (T_mem 1)) neg_mem) _ _ (by decide)
theorem swap_0i : Equiv.swap b0 bi ∈ φ.range :=
  swap_mem (M11_le (M10_le u_mem)) _ _ (by decide)
theorem swap_oo' : Equiv.swap bo bo' ∈ φ.range := swap_mem y_mem _ _ (by decide)

/-- With `e ∈ Q` and `e(1 - i) = 1` the element `ex` exchanges only `∞` and `ω` in `B`. -/
theorem swap_io : Equiv.swap bi bo ∈ φ.range := by
  obtain ⟨a, ha, h1, h2⟩ : ∃ a : F9, a ≠ 0 ∧ qf a (1 - I) = 1 ∧ qf a (-(1 - I)) = -1 := by decide
  obtain ⟨e, he, e1, e2, e3, e4⟩ := exists_Q a ha
  refine swap_mem (mul_mem (M9_le12 (Q_le he)) (M11_le x_mem)) _ _ ?_
  have x0 : x (fin 0) = fin 0 := by decide
  have x1 : x (fin 1) = fin (1 - I) := by decide
  have xm : x (fin (-1)) = fin (-(1 - I)) := by decide
  have v0 : e (x (fin 0)) = fin 0 := by rw [x0, e4, qf_zero, add_zero]
  have v1 : e (x (fin 1)) = fin 1 := by rw [x1, e4, h1, add_zero]
  have vm : e (x (fin (-1))) = fin (-1) := by rw [xm, e4, h2, add_zero]
  rintro ⟨p, hp⟩
  have hp' := hp
  simp only [B, Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact v0.trans (by revert hp; decide)
  · exact v1.trans (by revert hp; decide)
  · exact vm.trans (by revert hp; decide)
  · exact e2.trans (by revert hp; decide)
  · exact e1.trans (by revert hp; decide)
  · exact e3.trans (by revert hp; decide)

/-- Step 2: these exchanges connect all points of `B`, so `U` acts on `B` as the group of all
permutations. -/
theorem φ_surjective : Function.Surjective φ := by
  have h0 : ∀ p : B, Equiv.swap b0 p ∈ φ.range := by
    have hi := swap_0i
    have ho := SubmonoidClass.swap_mem_trans _ hi swap_io
    rintro ⟨p, hp⟩
    have hp' := hp
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Equiv.swap_self b0).symm ▸ one_mem φ.range
    · exact swap_01
    · exact SubmonoidClass.swap_mem_trans _ swap_01 swap_1m
    · exact hi
    · exact ho
    · exact SubmonoidClass.swap_mem_trans _ ho swap_oo'
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨p, q, -, rfl⟩
  exact SubmonoidClass.swap_mem_trans _ (Equiv.swap_comm b0 p ▸ h0 p) (h0 q)

/-- Step 2: only `1` fixes all points of `B`. -/
theorem φ_injective : Function.Injective φ := fun g h e =>
  Subtype.ext (sharp_eq five five_inj fun i => by
    have := DFunLike.congr_fun e (⟨five i, five_mem i⟩ : B)
    exact congrArg Subtype.val this)

theorem card_U : Nat.card U = 720 := by
  rw [Nat.card_congr (Equiv.ofBijective φ ⟨φ_injective, φ_surjective⟩), Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_coe, card_B]
  rfl

/-- Step 3: if `gB ∩ B` contains five points, then `gB = B`. -/
theorem eq_of_five {g : M12} (p : Fin 5 → Pt) (hp : Function.Injective p) (h : ∀ i, p i ∈ B)
    (h' : ∀ i, g⁻¹ • p i ∈ B) : g • B = B := by
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.isMultiplyPretransitive B 5).exists_smul_eq
    ⟨fun i => ⟨p i, h i⟩, fun _ _ e => hp (congrArg Subtype.val e)⟩
    ⟨fun i => ⟨g⁻¹ • p i, h' i⟩, fun _ _ e =>
      hp ((g⁻¹).1.injective (congrArg Subtype.val e))⟩
  obtain ⟨k, rfl⟩ := φ_surjective σ
  have e : (k : M12) = g⁻¹ := sharp_eq p hp fun i =>
    congrArg Subtype.val (DFunLike.congr_fun hσ i)
  have hg : g⁻¹ ∈ U := e ▸ k.2
  exact mem_stabilizer_iff.1 (inv_mem_iff.1 hg)

/-- Step 3: five points lie in at most one set of `𝓑`. -/
theorem uniqueness {s : Finset Pt} (hs : s.card = 5) {g h : M12} (hg : s ⊆ g • B)
    (hh : s ⊆ h • B) : g • B = h • B := by
  obtain ⟨a, ha, has, -⟩ := list_of_card hs
  have := eq_of_five (g := h⁻¹ * g) (fun i => h⁻¹ • a i)
    (fun _ _ e => ha ((h⁻¹).1.injective e))
    (fun i => Finset.inv_smul_mem_iff.2 (hh (has i)))
    (fun i => by
      rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
      exact Finset.inv_smul_mem_iff.2 (hg (has i)))
  rwa [mul_smul, inv_smul_eq_iff] at this

theorem images_eq : Images = orbit M12 B := by
  ext S
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, g.2, rfl⟩

/-- Step 4: there are `95040 / 720 = 132` sets. -/
theorem card_images : Images.ncard = 132 := by
  have h := U.card_mul_index
  rw [index_stabilizer, ← images_eq, card_U, card_M12] at h
  omega

/-- `x.grp.small-simple.blocks.solution`: any five of the twelve points lie in exactly one set of
`𝓑`, and `𝓑` has `132` elements, each with six points. -/
theorem blocks :
    (∀ s : Finset Pt, s.card = 5 → ∃! S, S ∈ Images ∧ s ⊆ S) ∧ Images.ncard = 132 ∧
      ∀ S ∈ Images, S.card = 6 := by
  refine ⟨fun s hs => ?_, card_images, ?_⟩
  · rw [images_eq]
    obtain ⟨g, hg⟩ := existence hs
    refine ⟨g • B, ⟨⟨g, rfl⟩, hg⟩, ?_⟩
    rintro _ ⟨⟨h, rfl⟩, hh⟩
    exact uniqueness hs hh hg
  · rintro _ ⟨g, -, rfl⟩
    rw [Finset.card_image_of_injective _ g.injective, card_B]

end Arche.Lessons.SmallSimple.Blocks
