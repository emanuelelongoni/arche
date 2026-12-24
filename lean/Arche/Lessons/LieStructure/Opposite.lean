import Arche.Lessons.LieStructure.Ladders
import Arche.Lessons.LieStructure.Shared

/-! Representations of `sl₂` of finite dimension: the operator `h` is diagonalisable, and opposite
weights occur equally often (`ring.lie.sl2-reducible`), here in the form that `f ^ n` is injective on
the vectors of the weight `n`. -/
namespace Arche.Lessons.LieStructure.Opposite
open Module LieAlgebras.Sl2 LieRepresentations LieRepresentations.Sl2Model LieModule Shared
open scoped DirectSum
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H E F : End ℂ V}
  (rhe : ∀ x, H (E x) = E (H x) + (2 : ℂ) • E x)
  (rhf : ∀ x, H (F x) = F (H x) + (-2 : ℂ) • F x)
  (ref : ∀ x, E (F x) = F (E x) + H x)

include rhe rhf ref in
/-- `h` is diagonalisable: a complement of the sum of its eigenspaces has no eigenvector. -/
theorem diagonalisable : Diag H := by
  let S : Submodule ℂ V := ⨆ a : ℂ, H.eigenspace a
  have st (T : End ℂ V) (c : ℂ) (hT : ∀ x, H (T x) = T (H x) + c • T x) : stable T S := by
    refine iSup_le fun a x hx => ?_
    refine Submodule.mem_iSup_of_mem (a + c) (End.mem_eigenspace_iff.mpr ?_)
    rw [hT, End.mem_eigenspace_iff.mp hx, map_smul, add_smul]
  obtain ⟨S', com, sH, -, -⟩ := Ladders.complement rhe rhf ref S
    (st H 0 fun x => by rw [zero_smul, add_zero]) (st E 2 rhe) (st F (-2) rhf)
  suffices S' = ⊥ by
    have t := com.sup_eq_top
    rwa [this, sup_bot_eq] at t
  by_contra ne
  have : Nontrivial S' := Submodule.nontrivial_iff_ne_bot.mpr ne
  obtain ⟨a, ha⟩ := End.exists_eigenvalue (H.restrict sH)
  obtain ⟨x, hx, nx⟩ := ha.exists_hasEigenvector
  have e : H x = a • (x : V) := congrArg Subtype.val (End.mem_eigenspace_iff.mp hx)
  have m : (x : V) ∈ S := Submodule.mem_iSup_of_mem a (End.mem_eigenspace_iff.mpr e)
  exact nx (Subtype.ext ((Submodule.disjoint_def.mp com.disjoint) x m x.2))

omit [FiniteDimensional ℂ V] in
lemma chain_pow (A : End ℂ V) (x : V) (n : ℕ) : chain A x n = (A ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, ih, pow_succ', mul_apply_eq_comp]

/-- In a ladder. -/
lemma ladder_pow (m n : ℕ) (x : Lad m) (hx : wt m x = (n : ℂ) • x) (z : (down m ^ n) x = 0) :
    x = 0 := by
  have co (k : ℕ) (y : Lad m) (j : Fin (m + 1)) (h : j.val + k < m + 1) :
      (down m ^ k) y ⟨j.val + k, h⟩ = y j := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (if h : 0 < j.val + (k + 1) then (down m ^ k) y ⟨j.val + (k + 1) - 1, _⟩ else 0) = _
      rw [dite_eq_left (by omega)]
      exact ih (by omega)
  funext j
  by_contra nj
  have := congrFun hx j
  change ((m : ℂ) - 2 * j.val) * x j = n * x j at this
  have e := mul_right_cancel₀ nj this
  have e' : m = n + 2 * j.val := by
    have : (m : ℂ) = n + 2 * j.val := by linear_combination e
    exact_mod_cast this
  have := co n x j (by omega)
  rw [z] at this
  exact nj this.symm

include rhe rhf ref in
/-- `f ^ n` is injective on the vectors of the weight `n`. -/
theorem pow_ne (n : ℕ) {x : V} (hx : H x = (n : ℂ) • x) (z : (F ^ n) x = 0) : x = 0 := by
  let φ := Sl2Model.act H E F rhe rhf ref
  let _ : LieRingModule Sl2Model.L V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ Sl2Model.L V := LieModule.compLieHom V φ
  have ah (x : V) : ⁅Sl2Model.h, x⁆ = H x :=
    LinearMap.congr_fun (Sl2Model.act_h H E F rhe rhf ref) x
  have af (x : V) : ⁅Sl2Model.f, x⁆ = F x :=
    LinearMap.congr_fun (Sl2Model.act_f H E F rhe rhf ref) x
  obtain ⟨ι, _, _, m, ⟨T⟩⟩ := Reducible.ladder_sum (V := V)
  have ml (a : Sl2Model.L) (v) : T ⁅a, v⁆ = ⁅a, T v⁆ := T.toLieModuleHom.map_lie a v
  obtain ⟨y, rfl⟩ := T.surjective x
  have pw (k : ℕ) (y : ⨁ i, Lad (m i)) : ∃ u, T u = (F ^ k) (T y) ∧ ∀ i, u i = (down (m i) ^ k) (y i) := by
    induction k with
    | zero => exact ⟨y, rfl, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨u, hu, hi⟩ := ih
      refine ⟨⁅Sl2Model.f, u⁆, ?_, fun i => ?_⟩
      · rw [ml, af, hu, pow_succ', mul_apply_eq_comp]
      · rw [pow_succ', mul_apply_eq_comp, ← hi, ← lad_f]; rfl
  obtain ⟨u, hu, hi⟩ := pw n y
  have u0 : u = 0 := T.injective (by rw [hu, z, map_zero])
  have hy : ⁅Sl2Model.h, y⁆ = (n : ℂ) • y := T.injective (by
    rw [ml, ah, hx, map_smul])
  have : y = 0 := by
    refine DFinsupp.ext fun i => ladder_pow (m i) n (y i) ?_ ?_
    · rw [← lad_h]
      exact congrArg (fun w : ⨁ i, Lad (m i) => w i) hy
    · rw [← hi, u0]; rfl
  rw [this, map_zero]

include rhe rhf ref in
/-- `e ^ n` is injective on the vectors of the weight `-n`. -/
theorem pow_ne' (n : ℕ) {x : V} (hx : H x = (-(n : ℂ)) • x) (z : (E ^ n) x = 0) : x = 0 :=
  pow_ne (H := -H) (E := F) (F := E)
    (fun x => by simp only [LinearMap.neg_apply, map_neg, rhf]; module)
    (fun x => by simp only [LinearMap.neg_apply, map_neg, rhe]; module)
    (fun x => by simp only [LinearMap.neg_apply, ref]; module) n
    (by rw [LinearMap.neg_apply, hx, neg_smul, neg_neg]) z

omit [FiniteDimensional ℂ V] in
include rhe rhf ref in
/-- The same for a space of any dimension, if the vector lies in an invariant subspace of finite
dimension. -/
theorem pow_ne_local {W : Submodule ℂ V} (fg : W.FG) (sE : ∀ z ∈ W, E z ∈ W) (sF : ∀ z ∈ W, F z ∈ W)
    (n : ℕ) {x : V} (m : x ∈ W) : (H x = (n : ℂ) • x → (F ^ n) x = 0 → x = 0) ∧
      (H x = (-(n : ℂ)) • x → (E ^ n) x = 0 → x = 0) := by
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.mpr fg
  have sH : ∀ z ∈ W, H z ∈ W := fun z hz => by
    rw [← sub_eq_iff_eq_add'.mpr (ref z)]
    exact W.sub_mem (sE _ (sF z hz)) (sF _ (sE z hz))
  have he (x : W) : H.restrict sH (E.restrict sE x) =
      E.restrict sE (H.restrict sH x) + (2 : ℂ) • E.restrict sE x := Subtype.ext (rhe x)
  have hf (x : W) : H.restrict sH (F.restrict sF x) =
      F.restrict sF (H.restrict sH x) + (-2 : ℂ) • F.restrict sF x := Subtype.ext (rhf x)
  have ef (x : W) : E.restrict sE (F.restrict sF x) =
      F.restrict sF (E.restrict sE x) + H.restrict sH x := Subtype.ext (ref x)
  have pw (T : End ℂ V) (hT : ∀ z ∈ W, T z ∈ W) (n : ℕ) (x : W) :
      (((T.restrict hT) ^ n) x : V) = (T ^ n) x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl
  exact ⟨fun h z => congrArg Subtype.val (pow_ne he hf ef n (x := ⟨x, m⟩) (Subtype.ext h)
      (Subtype.ext ((pw _ _ n ⟨x, m⟩).trans z))),
    fun h z => congrArg Subtype.val (pow_ne' he hf ef n (x := ⟨x, m⟩) (Subtype.ext h)
      (Subtype.ext ((pw _ _ n ⟨x, m⟩).trans z)))⟩

end Arche.Lessons.LieStructure.Opposite
