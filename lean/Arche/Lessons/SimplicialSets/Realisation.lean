import Arche.Lessons.SimplicialSets.Simplices
import Arche.Lessons.SimplicialSets.Horns
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Lattice

/-!
The realisation of a simplicial set, as the quotient of the disjoint union that the atom describes,
and the simplicial set `Sing(T)` of a space. Mathlib's realisation functor and its adjunction with
singular sets are not used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.Realisation

open Simplices Horns

section Simplex

variable {l m n : ℕ}

/-- `|Δ^n| = {t ∈ ℝ^{n+1} : t_i ≥ 0, ∑ t_i = 1}`. -/
abbrev Simplex (n : ℕ) : Type := {t : Fin (n + 1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

/-- The affine map `α_*`: the coordinate `j` of the image is the sum of the `t_i` with `α i = j`. -/
def push (α : ⦋m⦌ ⟶ ⦋n⦌) : C(Simplex m, Simplex n) where
  toFun t := ⟨fun j => ∑ i, if α.toOrderHom i = j then t.1 i else 0,
    fun j => Finset.sum_nonneg fun i _ => by split_ifs; exacts [t.2.1 i, le_rfl],
    by rw [Finset.sum_comm]; simpa using t.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => continuous_finsetSum _ fun i _ => ?_) _
    split_ifs
    · exact (continuous_apply i).comp continuous_subtypeVal
    · exact continuous_const

theorem push_apply (α : ⦋m⦌ ⟶ ⦋n⦌) (t : Simplex m) (j : Fin (n + 1)) :
    (push α t).1 j = ∑ i, if α.toOrderHom i = j then t.1 i else 0 := rfl

/-- Weighted sums over the image. -/
theorem sum_push (α : ⦋m⦌ ⟶ ⦋n⦌) (t : Simplex m) (f : Fin (n + 1) → ℝ) :
    ∑ j, f j * (push α t).1 j = ∑ i, f (α.toOrderHom i) * t.1 i := by
  simp only [push_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

/-- `α_*` sends the `i`-th corner to the `α(i)`-th. -/
theorem push_corner (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) (t : Simplex m)
    (h : t.1 = Pi.single i 1) : (push α t).1 = Pi.single (α.toOrderHom i) 1 := by
  funext j
  rw [push_apply, h, Finset.sum_eq_single i]
  · simp [Pi.single_apply, eq_comm]
  · intro b _ hb
    simp [hb]
  · simp

theorem push_push (α : ⦋l⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) (t : Simplex l) :
    push β (push α t) = push (α ≫ β) t := by
  apply Subtype.ext
  funext j
  have := sum_push α t (fun a => if β.toOrderHom a = j then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at this
  exact this

theorem push_id (t : Simplex n) : push (𝟙 _) t = t := by
  apply Subtype.ext
  funext j
  simp [push_apply]

end Simplex

section Spaces

/-- `Sing(T)`: the continuous maps `|Δ^n| → T` with `α^* x = x ∘ α_*`. -/
def Sing (T : Type u) [TopologicalSpace T] : SSet.{u} where
  obj n := C(Simplex n.unop.len, T)
  map α := ↾fun x => x.comp (push α.unop)
  map_id n := by
    ext x t
    exact congrArg x (push_id t)
  map_comp α β := by
    ext x t
    exact (congrArg x (push_push β.unop α.unop t)).symm

/-- A simplex of `Sing(T)` as a continuous map. -/
def val {T : Type u} [TopologicalSpace T] {n : ℕ} (x : (Sing T) _⦋n⦌) : C(Simplex n, T) := x

theorem sing_pull {T : Type u} [TopologicalSpace T] {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (x : C(Simplex n, T)) : pull (X := Sing T) α x = x.comp (push α) := rfl

/-- The map `Sing(T) → Sing(T')` of a continuous map. -/
def singMap {T T' : Type u} [TopologicalSpace T] [TopologicalSpace T'] (g : C(T, T')) :
    Sing T ⟶ Sing T' where
  app n := ↾fun x => g.comp x

/-- The disjoint union of the spaces `{x} × |Δ^n|` for all `n` and `x ∈ X_n`. -/
abbrev Pieces (X : SSet.{u}) : Type u := Σ p : (Σ n : ℕ, X _⦋n⦌), Simplex p.1

/-- The relations `(α^* x, t) ∼ (x, α_* t)`. -/
inductive Glue (X : SSet.{u}) : Pieces X → Pieces X → Prop
  | mk {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : Simplex m) :
      Glue X ⟨⟨m, pull α x⟩, t⟩ ⟨⟨n, x⟩, push α t⟩

/-- The realisation `|X|`: the quotient by these relations, with the quotient topology. -/
abbrev Space (X : SSet.{u}) : Type u := Quot (Glue X)

variable {X Y : SSet.{u}} {T T' : Type u} [TopologicalSpace T] [TopologicalSpace T']

/-- The point of `|X|` given by `(x, t)`. -/
def pt {n : ℕ} (x : X _⦋n⦌) (t : Simplex n) : Space X := Quot.mk _ ⟨⟨n, x⟩, t⟩

theorem pt_pull {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : Simplex m) :
    pt (pull α x) t = pt x (push α t) := Quot.sound (Glue.mk α x t)

theorem continuous_pt {n : ℕ} (x : X _⦋n⦌) : Continuous (pt x) :=
  continuous_quot_mk.comp (continuous_sigmaMk (σ := fun p : (Σ n : ℕ, X _⦋n⦌) => Simplex p.1))

/-- A compatible family of continuous maps gives a continuous map on `|X|`. -/
def glue (f : ∀ n : ℕ, X _⦋n⦌ → C(Simplex n, T))
    (h : ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : Simplex m),
      f m (pull α x) t = f n x (push α t)) : C(Space X, T) where
  toFun := Quot.lift (fun p => f p.1.1 p.1.2 p.2) (by rintro _ _ ⟨α, x, t⟩; exact h _ _ α x t)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun p => (f p.1 p.2).continuous)

/-- The map `|X| → |Y|` of a map of simplicial sets. -/
def realMap (h : X ⟶ Y) : C(Space X, Space Y) :=
  glue (fun n x => ⟨pt (h.app (op ⦋n⦌) x), continuous_pt _⟩) fun m n α x t => by
    change pt (h.app (op ⦋m⦌) (pull α x)) t = _
    rw [map_pull, pt_pull]
    rfl

/-- `cat.simplicial.realisation.proof`, step 1. A continuous map on `|X|` is a family of continuous
maps `f_x` with `f_{α^*x}(t) = f_x(α_* t)`, and this is a map `X → Sing(T)` of simplicial sets. -/
def homEquiv (X : SSet.{u}) (T : Type u) [TopologicalSpace T] : C(Space X, T) ≃ (X ⟶ Sing T) where
  toFun f :=
    { app := fun n => ↾fun x => (f.comp ⟨pt (n := n.unop.len) x, continuous_pt _⟩ :
        C(Simplex n.unop.len, T))
      naturality := fun n m α => by
        ext x
        exact ContinuousMap.ext fun t =>
          congrArg f (pt_pull (m := m.unop.len) (n := n.unop.len) α.unop x t) }
  invFun φ := glue (fun n x => φ.app (op ⦋n⦌) x) fun m n α x t =>
    congrArg (fun z : C(Simplex m, T) => z t) (map_pull φ α x)
  left_inv f := by
    ext p
    obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep p
    rfl
  right_inv φ := by
    ext n x
    rfl

theorem homEquiv_apply (f : C(Space X, T)) {n : ℕ} (x : X _⦋n⦌) (t : Simplex n) :
    val ((homEquiv X T f).app (op ⦋n⦌) x) t = f (pt x t) := rfl

/-- The bijection is natural in `X` and in `T`. -/
theorem homEquiv_natural (h : Y ⟶ X) (f : C(Space X, T)) (g : C(T, T')) :
    homEquiv Y T' ((g.comp f).comp (realMap h)) = h ≫ homEquiv X T f ≫ singMap g := by
  ext n x
  rfl

end Spaces

section Fillers

variable {n : ℕ}

/-- A point of the side `t_i = 0`, seen in the simplex of one dimension less. -/
def drop (i : Fin (n + 2)) (t : Simplex (n + 1)) (h : t.1 i = 0) : Simplex n :=
  ⟨fun a => t.1 (i.succAbove a), fun a => t.2.1 _, by
    have := t.2.2
    rwa [Fin.sum_univ_succAbove _ i, h, zero_add] at this⟩

theorem push_δ_self (i : Fin (n + 2)) (u : Simplex n) : (push (SimplexCategory.δ i) u).1 i = 0 := by
  rw [push_apply]
  exact Finset.sum_eq_zero fun a _ => ite_eq_right (Fin.succAbove_ne i a)

theorem push_δ_succAbove (i : Fin (n + 2)) (u : Simplex n) (a : Fin (n + 1)) :
    (push (SimplexCategory.δ i) u).1 (i.succAbove a) = u.1 a := by
  rw [push_apply, Finset.sum_eq_single a]
  · exact ite_eq_left rfl
  · intro b _ hb
    exact ite_eq_right fun h => hb (Fin.succAbove_right_injective h)
  · simp

theorem push_drop (i : Fin (n + 2)) (t : Simplex (n + 1)) (h : t.1 i = 0) :
    push (SimplexCategory.δ i) (drop i t h) = t := by
  apply Subtype.ext
  funext j
  induction j using Fin.succAboveCases i with
  | x => rw [push_δ_self, h]
  | p a => rw [push_δ_succAbove]; rfl

theorem drop_push (i : Fin (n + 2)) (u : Simplex n) :
    drop i (push (SimplexCategory.δ i) u) (push_δ_self i u) = u := by
  apply Subtype.ext
  funext a
  exact push_δ_succAbove i u a

variable {T : Type u} [TopologicalSpace T]

/-- The faces of a horn in `Sing(T)`, as continuous maps on the sides, agree where two sides meet. -/
theorem agree_lt {k : Fin (n + 2)} (y : Faces (Sing T) n k) (hy : IsHorn y) (t : Simplex (n + 1))
    (i j : Fin (n + 2)) (hij : i < j) (hi : i ≠ k) (hj : j ≠ k) (ti : t.1 i = 0) (tj : t.1 j = 0) :
    val (y i hi) (drop i t ti) = val (y j hj) (drop j t tj) := by
  cases n with
  | zero => exact absurd (show i = j by omega) hij.ne
  | succ n =>
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 2), i = i'.castSucc :=
      ⟨i.castPred (Fin.ne_last_of_lt hij), (Fin.castSucc_castPred _ _).symm⟩
    obtain ⟨j, rfl⟩ : ∃ j' : Fin (n + 2), j = j'.succ :=
      ⟨j.pred (Fin.ne_zero_of_lt hij), (Fin.succ_pred _ _).symm⟩
    have hle : i ≤ j := Fin.castSucc_lt_succ_iff.1 hij
    have e1 : (drop j.succ t tj).1 i = 0 := by
      change t.1 (j.succ.succAbove i) = 0
      rw [Fin.succAbove_of_castSucc_lt _ _ hij, ti]
    have e2 : (drop i.castSucc t ti).1 j = 0 := by
      change t.1 (i.castSucc.succAbove j) = 0
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hle), tj]
    have same : drop i _ e1 = drop j _ e2 := by
      apply Subtype.ext
      funext a
      change t.1 (j.succ.succAbove (i.succAbove a)) = t.1 (i.castSucc.succAbove (j.succAbove a))
      exact congrArg t.1 (SimplexCategory.congr_toOrderHom_apply (SimplexCategory.δ_comp_δ hle) a)
    have := congrArg (fun z : (Sing T) _⦋n⦌ => val z (drop i _ e1)) (hy i j hi hj hle)
    change val (y j.succ hj) (push (SimplexCategory.δ i) _) =
      val (y i.castSucc hi) (push (SimplexCategory.δ j) _) at this
    rw [push_drop, same, push_drop] at this
    exact this.symm

theorem agree {k : Fin (n + 2)} (y : Faces (Sing T) n k) (hy : IsHorn y) (t : Simplex (n + 1))
    (i j : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k) (ti : t.1 i = 0) (tj : t.1 j = 0) :
    val (y i hi) (drop i t ti) = val (y j hj) (drop j t tj) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact agree_lt y hy t i j h hi hj ti tj
  · rfl
  · exact (agree_lt y hy t j i h hj hi tj ti).symm

/-- The union `H` of the sides `t_i = 0` for `i ≠ k`. -/
def Sides (k : Fin (n + 2)) : Set (Simplex (n + 1)) := {t | ∃ i, i ≠ k ∧ t.1 i = 0}

/-- A horn in `Sing(T)` is a continuous map on `H`. -/
theorem exists_on_sides {k : Fin (n + 2)} (y : Faces (Sing T) n k) (hy : IsHorn y) :
    ∃ z : C(Sides k, T), ∀ (t : Sides k) (i : Fin (n + 2)) (hi : i ≠ k) (ti : t.1.1 i = 0),
      z t = val (y i hi) (drop i t.1 ti) := by
  let z : Sides k → T := fun t =>
    val (y t.2.choose t.2.choose_spec.1) (drop _ t.1 t.2.choose_spec.2)
  have hz : ∀ (t : Sides k) (i : Fin (n + 2)) (hi : i ≠ k) (ti : t.1.1 i = 0),
      z t = val (y i hi) (drop i t.1 ti) :=
    fun t i hi ti => agree y hy t.1 _ i _ hi _ ti
  refine ⟨⟨z, ?_⟩, hz⟩
  let A : {i : Fin (n + 2) // i ≠ k} → Set (Sides k) := fun i => {t | t.1.1 i.1 = 0}
  refine (locallyFinite_of_finite A).continuous ?_ (fun i => ?_) fun i => ?_
  · exact Set.eq_univ_of_forall fun t => Set.mem_iUnion.2
      ⟨⟨_, t.2.choose_spec.1⟩, t.2.choose_spec.2⟩
  · exact isClosed_eq ((continuous_apply i.1).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)) continuous_const
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (A i).domRestrict z = fun t => val (y i.1 i.2) (drop i.1 t.1.1 t.2) :=
      funext fun t => hz t.1 i.1 i.2 t.2
    rw [e]
    refine (val (y i.1 i.2)).continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun a => (continuous_apply _).comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))

/-- The smallest of the coordinates `t_i`, `i ≠ k`. -/
noncomputable def low (k : Fin (n + 2)) (t : Simplex (n + 1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun a : Fin (n + 1) => t.1 (k.succAbove a)

theorem continuous_low (k : Fin (n + 2)) : Continuous (low k) :=
  Continuous.finset_inf'_apply _ fun _ _ => (continuous_apply _).comp continuous_subtypeVal

theorem low_le (k : Fin (n + 2)) (t : Simplex (n + 1)) {i : Fin (n + 2)} (hi : i ≠ k) :
    low k t ≤ t.1 i := by
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
  exact Finset.inf'_le _ (Finset.mem_univ a)

theorem exists_low (k : Fin (n + 2)) (t : Simplex (n + 1)) : ∃ i, i ≠ k ∧ t.1 i = low k t := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a : Fin (n + 1) => t.1 (k.succAbove a))
  exact ⟨_, Fin.succAbove_ne k a, ha.symm⟩

theorem low_nonneg (k : Fin (n + 2)) (t : Simplex (n + 1)) : 0 ≤ low k t := by
  obtain ⟨i, _, h⟩ := exists_low k t
  exact h ▸ t.2.1 i

theorem low_lt (k : Fin (n + 2)) (t : Simplex (n + 1)) : low k t < 2 / (n + 1) := by
  have h : ∑ _a : Fin (n + 1), low k t ≤ ∑ a : Fin (n + 1), t.1 (k.succAbove a) :=
    Finset.sum_le_sum fun a _ => low_le k t (Fin.succAbove_ne k a)
  have s := t.2.2
  rw [Fin.sum_univ_succAbove _ k] at s
  have := t.2.1 k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- The point outside the simplex from which we project. The centre of the `k`-th side has the
coordinates `1/(n+1)` and, at `k`, `0`; the point lies beyond it, seen from the `k`-th corner. -/
noncomputable def eye (k i : Fin (n + 2)) : ℝ := if i = k then -1 else 2 / (n + 1)

theorem sum_eye (k : Fin (n + 2)) : ∑ i, eye k i = 1 := by
  rw [Fin.sum_univ_succAbove _ k]
  simp only [eye, ite_true, Fin.succAbove_ne, ite_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  norm_num

/-- The factor at which the ray from the point outside through `t` meets a side `t_i = 0`, `i ≠ k`,
for the last time inside the simplex. -/
noncomputable def factor (k : Fin (n + 2)) (t : Simplex (n + 1)) : ℝ :=
  2 / (n + 1) / (2 / (n + 1) - low k t)

theorem continuous_factor (k : Fin (n + 2)) : Continuous (factor k) :=
  continuous_const.div (continuous_const.sub (continuous_low k))
    fun t => (sub_pos.2 (low_lt k t)).ne'

theorem one_le_factor (k : Fin (n + 2)) (t : Simplex (n + 1)) : 1 ≤ factor k t := by
  rw [factor, one_le_div (sub_pos.2 (low_lt k t))]
  linarith [low_nonneg k t]

theorem factor_mul (k : Fin (n + 2)) (t : Simplex (n + 1)) :
    factor k t * (2 / (n + 1) - low k t) = 2 / (n + 1) :=
  div_mul_cancel₀ _ (sub_pos.2 (low_lt k t)).ne'

/-- `cat.simplicial.realisation.proof`, step 2: a continuous `r : |Δ| → H` with `r(t) = t` on `H`,
the projection from a point outside the simplex beyond the centre of the `k`-th side. -/
theorem exists_retraction (k : Fin (n + 2)) :
    ∃ r : C(Simplex (n + 1), Sides k), ∀ t : Sides k, r t.1 = t := by
  let c : Simplex (n + 1) → Fin (n + 2) → ℝ := fun t i => eye k i + factor k t * (t.1 i - eye k i)
  have off (t : Simplex (n + 1)) {i : Fin (n + 2)} (hi : i ≠ k) :
      c t i = factor k t * (t.1 i - low k t) := by
    have := factor_mul k t
    simp only [c, eye, ite_eq_right hi]
    linear_combination -this
  have hc (t : Simplex (n + 1)) : (∀ i, 0 ≤ c t i) ∧ ∑ i, c t i = 1 := by
    have h1 := one_le_factor k t
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = k
      · subst hi
        simp only [c, eye, ite_true]
        nlinarith [t.2.1 i]
      · rw [off t hi]
        exact mul_nonneg (by linarith) (sub_nonneg.2 (low_le k t hi))
    · simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_eye,
        t.2.2]
      ring
  have hs (t : Simplex (n + 1)) : (⟨c t, hc t⟩ : Simplex (n + 1)) ∈ Sides k := by
    obtain ⟨i, hi, e⟩ := exists_low k t
    exact ⟨i, hi, by change c t i = 0; rw [off t hi, e, sub_self, mul_zero]⟩
  refine ⟨⟨fun t => ⟨⟨c t, hc t⟩, hs t⟩, ?_⟩, fun t => ?_⟩
  · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
    exact continuous_const.add ((continuous_factor k).mul
      (((continuous_apply i).comp continuous_subtypeVal).sub continuous_const))
  · obtain ⟨i, hi, ti⟩ := t.2
    have hl : low k t.1 = 0 := le_antisymm (ti ▸ low_le k t.1 hi) (low_nonneg k t.1)
    have hf : factor k t.1 = 1 := by
      rw [factor, hl, sub_zero, div_self (by positivity)]
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change eye k j + factor k t.1 * (t.1.1 j - eye k j) = t.1.1 j
    rw [hf]
    ring

/-- `y ∘ r` is a filler. -/
theorem sing_isKan (T : Type u) [TopologicalSpace T] : IsKan (Sing T) := by
  intro n k y hy
  obtain ⟨z, hz⟩ := exists_on_sides y hy
  obtain ⟨r, hr⟩ := exists_retraction k
  refine ⟨(z.comp r : C(Simplex (n + 1), T)), fun i hi => ?_⟩
  refine ContinuousMap.ext fun u => ?_
  change z (r (push (SimplexCategory.δ i) u)) = val (y i hi) u
  have h0 := push_δ_self i u
  rw [hr ⟨_, i, hi, h0⟩, hz _ i hi h0]
  exact congrArg _ (drop_push i u)

end Fillers

/-- `cat.simplicial.realisation.proof`.
(a) There is a bijection between the continuous maps `|X| → T` and the maps `X → Sing(T)` of
simplicial sets. It sends `f` to the family of the maps `t ↦ f[x, t]`, and it is natural in `X` and
in `T`.
(b) `Sing(T)` is a Kan complex for every space `T`. -/
theorem realisation :
    (∃ e : ∀ (X : SSet.{u}) (T : Type u) [TopologicalSpace T], C(Space X, T) ≃ (X ⟶ Sing T),
      (∀ (X : SSet.{u}) (T : Type u) [TopologicalSpace T] (f : C(Space X, T)) (n : ℕ) (x : X _⦋n⦌)
        (t : Simplex n), val ((e X T f).app (op ⦋n⦌) x) t = f (pt x t)) ∧
      ∀ (X Y : SSet.{u}) (T T' : Type u) [TopologicalSpace T] [TopologicalSpace T'] (h : Y ⟶ X)
        (f : C(Space X, T)) (g : C(T, T')),
        e Y T' ((g.comp f).comp (realMap h)) = h ≫ e X T f ≫ singMap g) ∧
    ∀ (T : Type u) [TopologicalSpace T], IsKan (Sing T) :=
  ⟨⟨fun X T _ => homEquiv X T, fun _ _ _ f _ x t => homEquiv_apply f x t,
    fun _ _ _ _ _ _ h f g => homEquiv_natural h f g⟩, fun T _ => sing_isKan T⟩

end Arche.Lessons.SimplicialSets.Realisation
