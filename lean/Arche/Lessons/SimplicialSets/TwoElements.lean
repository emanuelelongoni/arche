import Arche.Lessons.SimplicialSets.Realisation
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Basic

/-!
The nerve of a group with two elements: the numbers of its simplices, and the part of its
realisation that comes from dimension at most `2`, which is the projective plane.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite Topology
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.TwoElements

open Simplices Realisation ComposableArrows

section Strings

variable {G : Type} [Group G] {m n : ℕ}

/-- The nerve of a group, as a category with one object. -/
abbrev N (G : Type) [Group G] : SSet.{0} := nerve (SingleObj G)

/-- The element of the group on the edge `a ≤ b`. -/
def val (x : (N G) _⦋n⦌) (a b : Fin (n + 1)) (h : a ≤ b) : G :=
  CategoryTheory.Functor.map (C := Fin (n + 1)) (D := SingleObj G) x (homOfLE h)

theorem val_self (x : (N G) _⦋n⦌) (a : Fin (n + 1)) : val x a a le_rfl = 1 :=
  CategoryTheory.Functor.map_id (C := Fin (n + 1)) (D := SingleObj G) x a

theorem val_comp (x : (N G) _⦋n⦌) (a b c : Fin (n + 1)) (h : a ≤ b) (k : b ≤ c) :
    val x a c (h.trans k) = val x b c k * val x a b h :=
  CategoryTheory.Functor.map_comp (C := Fin (n + 1)) (D := SingleObj G) x (homOfLE h) (homOfLE k)

theorem val_pull (α : ⦋m⦌ ⟶ ⦋n⦌) (x : (N G) _⦋n⦌) (a b : Fin (m + 1)) (h : a ≤ b) :
    val (pull α x) a b h = val x (α.toOrderHom a) (α.toOrderHom b) (α.toOrderHom.monotone h) := rfl

/-- The string of the `n` group elements of an `n`-simplex. -/
def string (x : (N G) _⦋n⦌) (i : Fin n) : G := val x i.castSucc i.succ i.castSucc_lt_succ.le

theorem mk₁_single {a b c d : SingleObj G} (f : a ⟶ b) (g : c ⟶ d) (h : (f : G) = (g : G)) :
    mk₁ f = mk₁ g := by
  obtain rfl : a = c := Subsingleton.elim (α := Unit) _ _
  obtain rfl : b = d := Subsingleton.elim (α := Unit) _ _
  exact congrArg mk₁ h

theorem string_injective : Function.Injective (string : (N G) _⦋n⦌ → Fin n → G) := by
  intro x y h
  cases n with
  | zero => exact ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _)
  | succ n =>
    refine nerve_ext_chain fun i => ?_
    rw [edge_nerve, edge_nerve]
    exact mk₁_single _ _ (congrFun h i)

/-- The simplex of a string. The arrow `a → b` is the product of the elements between. -/
def ofString (_comm : ∀ a b : G, a * b = b * a) (s : Fin n → G) : (N G) _⦋n⦌ :=
  show ComposableArrows (SingleObj G) n from
  { obj := fun _ => SingleObj.star G
    map := fun {a b} _ => (Fin.partialProd s b * (Fin.partialProd s a)⁻¹ : G)
    map_id := fun a => mul_inv_cancel _
    map_comp := fun {a b c} _ _ => by
      change _ = (Fin.partialProd s c * (Fin.partialProd s b)⁻¹ : G) *
        (Fin.partialProd s b * (Fin.partialProd s a)⁻¹ : G)
      group }

theorem string_ofString (comm : ∀ a b : G, a * b = b * a) (s : Fin n → G) : string (ofString comm s) = s := by
  funext i
  change (Fin.partialProd s i.succ * (Fin.partialProd s i.castSucc)⁻¹ : G) = s i
  rw [Fin.partialProd_succ, comm (Fin.partialProd s i.castSucc), mul_assoc, mul_inv_cancel, mul_one]

/-- An `n`-simplex is a string of `n` elements of the group. -/
theorem string_bijective (comm : ∀ a b : G, a * b = b * a) :
    Function.Bijective (string : (N G) _⦋n⦌ → Fin n → G) :=
  ⟨string_injective, fun s => ⟨_, string_ofString comm s⟩⟩

/-- A simplex is of the form `s_i y` exactly if its string contains `1` at the place `i`. -/
theorem degenerate_iff (x : (N G) _⦋n + 1⦌) (i : Fin (n + 1)) :
    (∃ y, x = (N G).σ i y) ↔ string x i = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    have e : (SimplexCategory.σ i).toOrderHom i.castSucc = (SimplexCategory.σ i).toOrderHom i.succ :=
      (Fin.predAbove_castSucc_self i).trans (Fin.predAbove_succ_self i).symm
    have : ∀ (a b : Fin (n + 1)) (h : a ≤ b), a = b → val y a b h = 1 := by
      rintro a _ _ rfl
      exact val_self y a
    exact this _ _ _ e
  · intro h
    refine ⟨(N G).δ i.castSucc x, ?_⟩
    rw [σ_eq, δ_eq, pull_pull]
    let θ := SimplexCategory.σ i ≫ SimplexCategory.δ i.castSucc
    have hθ (c : Fin (n + 2)) : ∃ hc : c ≤ θ.toOrderHom c, val x c _ hc = 1 := by
      change ∃ hc : c ≤ i.castSucc.succAbove (i.predAbove c), val x c _ hc = 1
      by_cases hc : c = i.castSucc
      · subst hc
        rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]
        exact ⟨i.castSucc_lt_succ.le, h⟩
      · rw [Fin.succAbove_predAbove hc]
        exact ⟨le_rfl, val_self x c⟩
    apply string_injective
    funext j
    obtain ⟨h1, e1⟩ := hθ j.castSucc
    obtain ⟨h2, e2⟩ := hθ j.succ
    have a1 := val_comp x _ _ _ j.castSucc_lt_succ.le h2
    have a2 := val_comp x _ _ _ h1 (θ.toOrderHom.monotone j.castSucc_lt_succ.le)
    rw [e2, one_mul] at a1
    rw [e1, mul_one] at a2
    exact a1.symm.trans a2

/-- The simplex is not of the form `s_i y`. -/
def IsNew {X : SSet.{0}} : ∀ {n : ℕ}, X _⦋n⦌ → Prop
  | 0, _ => True
  | n + 1, x => ¬ ∃ (i : Fin (n + 1)) (y : X _⦋n⦌), x = X.σ i y

variable {g : G} (hg : g ≠ 1) (two : ∀ x : G, x = 1 ∨ x = g)

include hg two

theorem comm_of_two (a b : G) : a * b = b * a := by
  rcases two a with rfl | rfl
  · simp
  · rcases two b with rfl | rfl <;> simp

theorem square : g * g = 1 := by
  rcases two (g * g) with h | h
  · exact h
  · exact absurd (mul_eq_left.1 h) hg

/-- Only `(g, g, …, g)` is not degenerate. -/
theorem isNew_iff (x : (N G) _⦋n⦌) : IsNew x ↔ ∀ i, string x i = g := by
  cases n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ n =>
    change (¬ ∃ (i : Fin (n + 1)) (y : (N G) _⦋n⦌), x = (N G).σ i y) ↔ _
    simp only [degenerate_iff, not_exists]
    exact forall_congr' fun i => ⟨fun h => (two _).resolve_left h, fun h => h ▸ hg⟩

/-- `x.cat.simplicial.two-elements.solution`, step 1. -/
theorem numbers (n : ℕ) : Nat.card ((N G) _⦋n⦌) = 2 ^ n ∧
    Nat.card {x : (N G) _⦋n⦌ // IsNew x} = 1 := by
  have comm := comm_of_two hg two
  constructor
  · rw [Nat.card_congr (Equiv.ofBijective _ (string_bijective comm)), Nat.card_fun]
    have : Nat.card G = 2 := Nat.card_eq_two_iff.2 ⟨1, g, hg.symm, by
      ext x; simpa using two x⟩
    simp [this]
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => Subtype.ext (string_injective ?_)⟩,
      ⟨ofString comm fun _ => g, ?_⟩⟩
    · funext i
      rw [(isNew_iff hg two _).1 x.2, (isNew_iff hg two _).1 y.2]
    · rw [isNew_iff hg two, string_ofString]
      exact fun _ => rfl

end Strings

section Triangle

variable {G : Type} [Group G] {g : G} (hg : g ≠ 1) (two : ∀ x : G, x = 1 ∨ x = g)

/-- The triangle `(g, g)`. -/
def tri : (N G) _⦋2⦌ := ofString (comm_of_two hg two) fun _ => g

theorem tri01 : val (tri hg two) 0 1 (by decide) = g :=
  congrFun (string_ofString (comm_of_two hg two) fun _ : Fin 2 => g) 0

theorem tri12 : val (tri hg two) 1 2 (by decide) = g :=
  congrFun (string_ofString (comm_of_two hg two) fun _ : Fin 2 => g) 1

/-- The edge `x_{02} = g^2 = 1` is degenerate. -/
theorem tri02 : val (tri hg two) 0 2 (by decide) = 1 := by
  rw [val_comp _ 0 1 2 (by decide) (by decide), tri01, tri12, square hg two]

/-- Every simplex of dimension at most `2` is `α^*` of the triangle `(g, g)`: the point, the edge
`g` and the triangle itself are the ones that are not degenerate, and the others repeat them. -/
theorem exists_pull : ∀ (n : ℕ), n ≤ 2 → ∀ x : (N G) _⦋n⦌, ∃ α : ⦋n⦌ ⟶ ⦋2⦌, x = pull α (tri hg two)
  | 0, _, x => ⟨SimplexCategory.const _ _ 0, string_injective (funext fun i => i.elim0)⟩
  | 1, _, x => by
    rcases two (string x 0) with h | h
    · refine ⟨SimplexCategory.mkOfLe 0 0 le_rfl, string_injective (funext fun i => ?_)⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h.trans (val_self (tri hg two) 0).symm
    · refine ⟨SimplexCategory.mkOfLe 0 1 (by decide), string_injective (funext fun i => ?_)⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h.trans (tri01 hg two).symm
  | 2, _, x => by
    rcases two (string x 0) with h | h <;> rcases two (string x 1) with k | k
    · refine ⟨SimplexCategory.mkOfLeComp 0 0 0 le_rfl le_rfl, string_injective (funext fun i => ?_)⟩
      fin_cases i
      · exact h.trans (val_self (tri hg two) 0).symm
      · exact k.trans (val_self (tri hg two) 0).symm
    · refine ⟨SimplexCategory.mkOfLeComp 0 0 1 le_rfl (by decide),
        string_injective (funext fun i => ?_)⟩
      fin_cases i
      · exact h.trans (val_self (tri hg two) 0).symm
      · exact k.trans (tri01 hg two).symm
    · refine ⟨SimplexCategory.mkOfLeComp 0 1 1 (by decide) le_rfl,
        string_injective (funext fun i => ?_)⟩
      fin_cases i
      · exact h.trans (tri01 hg two).symm
      · exact k.trans (val_self (tri hg two) 1).symm
    · refine ⟨SimplexCategory.mkOfLeComp 0 1 2 (by decide) (by decide),
        string_injective (funext fun i => ?_)⟩
      fin_cases i
      · exact h.trans (tri01 hg two).symm
      · exact k.trans (tri12 hg two).symm

/-- The subset of the realisation that consists of the images of the simplices of dimension at
most `2`. -/
def Low (X : SSet.{0}) : Set (Space X) :=
  {p | ∃ n : ℕ, n ≤ 2 ∧ ∃ (x : X _⦋n⦌) (t : Simplex n), p = pt x t}

/-- Every point of the subset lies in the image of the triangle. -/
theorem exists_tri {p : Space (N G)} (hp : p ∈ Low (N G)) : ∃ t, pt (tri hg two) t = p := by
  obtain ⟨n, hn, x, t, rfl⟩ := hp
  obtain ⟨α, rfl⟩ := exists_pull hg two n hn x
  exact ⟨push α t, (pt_pull α _ t).symm⟩

/-- The side `02` is shrunk to the point. -/
theorem side02 {t t' : Simplex 2} (h : t.1 1 = 0) (h' : t'.1 1 = 0) :
    pt (tri hg two) t = pt (tri hg two) t' := by
  have deg : pull (SimplexCategory.δ 1) (tri hg two) =
      pull (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (corner (tri hg two) 0) := by
    refine string_injective (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (tri02 hg two).trans (val_self (corner (tri hg two) 0) 0).symm
  have one (s s' : Simplex 0) : s = s' := by
    apply Subtype.ext
    funext i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    have h1 := s.2.2
    have h2 := s'.2.2
    simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      at h1 h2
    exact h1.trans h2.symm
  have key (t : Simplex 2) (h : t.1 1 = 0) : pt (tri hg two) t =
      pt (corner (tri hg two) 0) (push (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (drop 1 t h)) := by
    rw [← pt_pull, ← deg, pt_pull, push_drop]
  rw [key t h, key t' h', one (push _ _)]

/-- The sides `12` and `01` are glued to the same loop: `(0, a, b) ∼ (a, b, 0)`. -/
theorem side01 {t t' : Simplex 2} (h : t.1 0 = 0) (h' : t'.1 2 = 0) (e : t.1 1 = t'.1 0) :
    pt (tri hg two) t = pt (tri hg two) t' := by
  have loop : pull (SimplexCategory.δ 0) (tri hg two) = pull (SimplexCategory.δ 2) (tri hg two) := by
    refine string_injective (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (tri12 hg two).trans (tri01 hg two).symm
  have same : drop 0 t h = drop 2 t' h' := by
    apply Subtype.ext
    funext i
    have s := t.2.2
    have s' := t'.2.2
    simp only [Nat.reduceAdd, Fin.sum_univ_three] at s s'
    change Fin 2 at i
    fin_cases i
    · exact e
    · change t.1 2 = t'.1 1
      linarith
  rw [← push_drop 0 t h, ← pt_pull, loop, same, pt_pull, push_drop]

end Triangle

section Moments

/-! The points of the realisation are told apart by continuous functions. A point `[x, t]` is a step
function on `[0,1]` with the signs of the corners of `x` on intervals of the lengths `t_i`, up to a
common sign. Its moments of degree `0, 1, 2` are the three sums below. -/

variable {G : Type} [Group G] {m n : ℕ}

open Classical in
/-- The sign of a group element. -/
noncomputable def χ (a : G) : ℝ := if a = 1 then 1 else -1

theorem χ_one : χ (1 : G) = 1 := ite_eq_left rfl

theorem χ_sq (a : G) : χ a * χ a = 1 := by
  unfold χ; split_ifs <;> norm_num

/-- The sign of a corner, compared with the corner `0`. -/
noncomputable def sign (x : (N G) _⦋n⦌) (a : Fin (n + 1)) : ℝ := χ (val x 0 a (Fin.zero_le a))

/-- The three moments. -/
noncomputable def moment (x : (N G) _⦋n⦌) (t : Simplex n) : Fin 3 → ℝ :=
  ![∑ a, sign x a * t.1 a,
    ∑ a, (∑ b, sign x (max a b) * t.1 b) * t.1 a,
    ∑ a, (∑ b, (∑ c, sign x (max a (max b c)) * t.1 c) * t.1 b) * t.1 a]

theorem continuous_moment (x : (N G) _⦋n⦌) (i : Fin 3) : Continuous fun t => moment x t i := by
  have c (a : Fin (n + 1)) : Continuous fun t : Simplex n => t.1 a :=
    (continuous_apply a).comp continuous_subtypeVal
  fin_cases i
  · change Continuous fun t : Simplex n => ∑ a, sign x a * t.1 a
    exact continuous_finsetSum _ fun a _ => continuous_const.mul (c a)
  · change Continuous fun t : Simplex n => ∑ a, (∑ b, sign x (max a b) * t.1 b) * t.1 a
    exact continuous_finsetSum _ fun a _ => (continuous_finsetSum _ fun b _ =>
      continuous_const.mul (c b)).mul (c a)
  · change Continuous fun t : Simplex n =>
      ∑ a, (∑ b, (∑ c, sign x (max a (max b c)) * t.1 c) * t.1 b) * t.1 a
    exact continuous_finsetSum _ fun a _ => (continuous_finsetSum _ fun b _ =>
      (continuous_finsetSum _ fun d _ => continuous_const.mul (c d)).mul (c b)).mul (c a)

variable {g : G} (hg : g ≠ 1) (two : ∀ x : G, x = 1 ∨ x = g)

include hg two

theorem χ_mul (a b : G) : χ (a * b) = χ a * χ b := by
  rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
    simp [χ, hg, square hg two]

theorem sign_pull (α : ⦋m⦌ ⟶ ⦋n⦌) (x : (N G) _⦋n⦌) (a : Fin (m + 1)) :
    sign (pull α x) a = sign x (α.toOrderHom 0) * sign x (α.toOrderHom a) := by
  have h := val_comp x 0 _ _ (Fin.zero_le _) (α.toOrderHom.monotone (Fin.zero_le a))
  have h' := congrArg χ h
  rw [χ_mul hg two] at h'
  change χ (val x _ _ _) = χ (val x _ _ _) * χ (val x _ _ _)
  rw [h', mul_comm, mul_assoc, χ_sq, mul_one]
  rfl

/-- The moments respect the relations of the realisation up to a common sign. -/
theorem moment_pull (α : ⦋m⦌ ⟶ ⦋n⦌) (x : (N G) _⦋n⦌) (t : Simplex m) (i : Fin 3) :
    moment (pull α x) t i = sign x (α.toOrderHom 0) * moment x (push α t) i := by
  have mx (a b : Fin (m + 1)) : α.toOrderHom (max a b) = max (α.toOrderHom a) (α.toOrderHom b) :=
    α.toOrderHom.monotone.map_max
  fin_cases i
  · change ∑ a, sign (pull α x) a * t.1 a = _ * ∑ a, sign x a * (push α t).1 a
    rw [sum_push α t (fun a => sign x a), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [sign_pull hg two, mul_assoc]
  · change ∑ a, (∑ b, sign (pull α x) (max a b) * t.1 b) * t.1 a =
      _ * ∑ a, (∑ b, sign x (max a b) * (push α t).1 b) * (push α t).1 a
    rw [sum_push α t (fun a => ∑ b, sign x (max a b) * (push α t).1 b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_push α t (fun b => sign x (max (α.toOrderHom a) b)), ← mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by rw [sign_pull hg two, mul_assoc, mx]
  · change ∑ a, (∑ b, (∑ c, sign (pull α x) (max a (max b c)) * t.1 c) * t.1 b) * t.1 a =
      _ * ∑ a, (∑ b, (∑ c, sign x (max a (max b c)) * (push α t).1 c) * (push α t).1 b) *
        (push α t).1 a
    rw [sum_push α t (fun a => ∑ b, (∑ c, sign x (max a (max b c)) * (push α t).1 c) *
      (push α t).1 b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_push α t (fun b => ∑ c, sign x (max (α.toOrderHom a) (max b c)) * (push α t).1 c),
      ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_push α t (fun c => sign x (max (α.toOrderHom a) (max (α.toOrderHom b) c))),
      ← mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by rw [sign_pull hg two, mul_assoc, mx, mx]

/-- The products of two moments are continuous functions on the whole realisation. -/
noncomputable def products : C(Space (N G), Fin 3 → Fin 3 → ℝ) :=
  glue (fun n x => ⟨fun t i j => moment x t i * moment x t j,
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_moment x i).mul (continuous_moment x j)⟩) fun m n α x t => by
    funext i j
    change moment (pull α x) t i * moment (pull α x) t j = moment x _ i * moment x _ j
    rw [moment_pull hg two, moment_pull hg two]
    have := χ_sq (val x 0 (α.toOrderHom 0) (Fin.zero_le _))
    change sign x _ * sign x _ = 1 at this
    linear_combination (moment x (push α t) i * moment x (push α t) j) * this

omit hg two in
/-- Two vectors with the same products are equal up to a sign. -/
theorem eq_or_neg {v w : Fin 3 → ℝ} (h : ∀ i j, v i * v j = w i * w j) :
    (∀ i, v i = w i) ∨ ∀ i, v i = -w i := by
  by_cases hw : ∀ i, w i = 0
  · refine .inl fun i => ?_
    have := h i i
    rw [hw i, mul_zero, mul_self_eq_zero] at this
    rw [this, hw i]
  · push Not at hw
    obtain ⟨k, hk⟩ := hw
    rcases mul_self_eq_mul_self_iff.1 (h k k) with e | e
    · refine .inl fun i => mul_right_cancel₀ hk ?_
      have := h i k
      rwa [e] at this
    · refine .inr fun i => mul_right_cancel₀ hk ?_
      have := h i k
      rw [e] at this
      linarith

/-- The moments of the point `t` of the triangle, whose signs are `+, -, +`. -/
theorem moment_tri (t : Simplex 2) : moment (tri hg two) t =
    ![1 - 2 * t.1 1, 1 - 2 * ((t.1 0 + t.1 1) ^ 2 - t.1 0 ^ 2),
      1 - 2 * ((t.1 0 + t.1 1) ^ 3 - t.1 0 ^ 3)] := by
  have s := t.2.2
  simp only [Nat.reduceAdd, Fin.sum_univ_three] at s
  have e0 : sign (tri hg two) 0 = 1 := (congrArg χ (val_self _ _)).trans χ_one
  have e1 : sign (tri hg two) 1 = -1 := (congrArg χ (tri01 hg two)).trans (ite_eq_right hg)
  have e2 : sign (tri hg two) 2 = 1 := (congrArg χ (tri02 hg two)).trans χ_one
  have c : t.1 2 = 1 - t.1 0 - t.1 1 := by linarith
  have m01 : max (0 : Fin 3) 1 = 1 := rfl
  have m02 : max (0 : Fin 3) 2 = 2 := rfl
  have m10 : max (1 : Fin 3) 0 = 1 := rfl
  have m12 : max (1 : Fin 3) 2 = 2 := rfl
  have m20 : max (2 : Fin 3) 0 = 2 := rfl
  have m21 : max (2 : Fin 3) 1 = 2 := rfl
  funext i
  fin_cases i
  · change ∑ a : Fin 3, sign (tri hg two) a * t.1 a = 1 - 2 * t.1 1
    simp only [Fin.sum_univ_three, e0, e1, e2, c]
    simp
    ring
  · change ∑ a : Fin 3, (∑ b : Fin 3, sign (tri hg two) (max a b) * t.1 b) * t.1 a =
      1 - 2 * ((t.1 0 + t.1 1) ^ 2 - t.1 0 ^ 2)
    simp only [Fin.sum_univ_three, max_self, m01, m02, m10, m12, m20, m21, e0, e1, e2, c]
    simp
    ring
  · change ∑ a : Fin 3, (∑ b : Fin 3, (∑ c : Fin 3, sign (tri hg two) (max a (max b c)) * t.1 c) *
      t.1 b) * t.1 a = 1 - 2 * ((t.1 0 + t.1 1) ^ 3 - t.1 0 ^ 3)
    simp only [Fin.sum_univ_three, max_self, m01, m02, m10, m12, m20, m21, e0, e1, e2, c]
    simp
    ring

end Moments

section Disc

/-- The set `{(1+x)²/2 - 1 ≤ y ≤ 1 - (1-x)²/2}` of the plane, a disc bounded by two arcs that are
exchanged by `z ↦ -z`. -/
def Body : Set ℂ := {z | (1 + z.re) ^ 2 / 2 - 1 ≤ z.im ∧ z.im ≤ 1 - (1 - z.re) ^ 2 / 2}

theorem body_convex : Convex ℝ Body := by
  rintro z ⟨h1, h2⟩ w ⟨h3, h4⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have k : 0 ≤ a * (1 - a) * (z.re - w.re) ^ 2 := by positivity
  constructor
  · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h3 hb]
  · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h4 hb]

theorem body_closed : IsClosed Body :=
  (isClosed_le (f := fun z : ℂ => (1 + z.re) ^ 2 / 2 - 1) (g := fun z => z.im)
    (by fun_prop) (by fun_prop)).inter
    (isClosed_le (f := fun z : ℂ => z.im) (g := fun z => 1 - (1 - z.re) ^ 2 / 2) (by fun_prop) (by fun_prop))

/-- The points with strict inequalities are interior. -/
theorem body_interior {z : ℂ} (h1 : (1 + z.re) ^ 2 / 2 - 1 < z.im)
    (h2 : z.im < 1 - (1 - z.re) ^ 2 / 2) : z ∈ interior Body := by
  have ho : IsOpen ({z : ℂ | (1 + z.re) ^ 2 / 2 - 1 < z.im} ∩
      {z : ℂ | z.im < 1 - (1 - z.re) ^ 2 / 2}) :=
    (isOpen_lt (f := fun z : ℂ => (1 + z.re) ^ 2 / 2 - 1) (g := fun z => z.im)
      (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun z : ℂ => z.im) (g := fun z => 1 - (1 - z.re) ^ 2 / 2) (by fun_prop) (by fun_prop))
  refine mem_interior.2 ⟨_, ?_, ho, h1, h2⟩
  exact fun _ h => ⟨le_of_lt h.1, le_of_lt h.2⟩

theorem body_nhds : Body ∈ 𝓝 (0 : ℂ) :=
  mem_interior_iff_mem_nhds.1 (body_interior (by norm_num) (by norm_num))

theorem body_neg {z : ℂ} (h : z ∈ Body) : -z ∈ Body := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> simp only [Complex.neg_re, Complex.neg_im] <;> nlinarith

theorem body_bounded : Bornology.IsVonNBounded ℝ Body := by
  rw [NormedSpace.isVonNBounded_iff]
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
  obtain ⟨h1, h2⟩ := hz
  have hx : |z.re| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hy : |z.im| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (1 + z.re), sq_nonneg (1 - z.re)]
  rw [mem_closedBall_zero_iff]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- The border consists of the two arcs. -/
theorem body_frontier {z : ℂ} (h : z ∈ Body) : z ∈ frontier Body ↔
    z.im = 1 - (1 - z.re) ^ 2 / 2 ∨ z.im = (1 + z.re) ^ 2 / 2 - 1 := by
  rw [body_closed.frontier_eq]
  constructor
  · rintro ⟨-, hn⟩
    by_contra! hc
    exact hn (body_interior (lt_of_le_of_ne h.1 hc.2.symm) (lt_of_le_of_ne h.2 hc.1))
  · intro he
    refine ⟨h, fun hi => ?_⟩
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
    rcases he with he | he
    · have : z + (r / 2 : ℝ) * Complex.I ∈ Body := hb (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith)
      have := this.2
      simp at this
      linarith
    · have : z - (r / 2 : ℝ) * Complex.I ∈ Body := hb (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith)
      have := this.1
      simp at this
      linarith

/-- The radial homeomorphism of the plane that takes the disc `Body` to the round disc. -/
noncomputable def round : ℂ ≃ₜ ℂ :=
  gaugeRescaleHomeomorph Body (Metric.closedBall 0 1) body_convex body_nhds body_bounded
    (convex_closedBall _ _) (Metric.closedBall_mem_nhds _ one_pos)
    (NormedSpace.isVonNBounded_closedBall ℝ ℂ 1)

theorem norm_round (z : ℂ) : ‖round z‖ = gauge Body z := by
  have h := gauge_gaugeRescale Body (t := Metric.closedBall (0 : ℂ) 1)
    (absorbent_nhds_zero (Metric.closedBall_mem_nhds _ one_pos))
    (NormedSpace.isVonNBounded_closedBall ℝ ℂ 1) z
  rw [gauge_closedBall zero_le_one, div_one] at h
  exact h

theorem round_neg (z : ℂ) : round (-z) = -round z := by
  change gaugeRescale _ _ (-z) = -gaugeRescale _ _ z
  rw [gaugeRescale_def, gaugeRescale_def, gauge_neg fun _ => body_neg,
    gauge_neg (fun x hx => by simpa using hx), smul_neg]

theorem round_mem (z : ℂ) : ‖round z‖ ≤ 1 ↔ z ∈ Body := by
  rw [norm_round, gauge_le_one_iff_mem_closure body_convex body_nhds, body_closed.closure_eq]

theorem round_border (z : ℂ) : ‖round z‖ = 1 ↔ z ∈ frontier Body := by
  rw [norm_round, gauge_eq_one_iff_mem_frontier body_convex body_nhds]

/-- Two points of the round disc are identified if they are equal or antipodal points of the
border. -/
def antipodal : Setoid (Metric.closedBall (0 : ℂ) 1) where
  r p q := p = q ∨ (‖p.1‖ = 1 ∧ q.1 = -p.1)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by
        rintro p q (rfl | ⟨h, e⟩)
        · exact .inl rfl
        · exact .inr ⟨by rw [e, norm_neg, h], by rw [e, neg_neg]⟩
      trans := by
        rintro p q r (rfl | ⟨h, e⟩) (rfl | ⟨h', e'⟩)
        · exact .inl rfl
        · exact .inr ⟨h', e'⟩
        · exact .inr ⟨h, e⟩
        · exact .inl (Subtype.ext (by rw [e', e, neg_neg])) }

/-- The projective plane: the disc with antipodal points of its border identified. -/
abbrev ProjectivePlane : Type := Quotient antipodal

end Disc

section Plane

/-- The triangle with the side `02` shrunk to a point is a disc: `t` goes to the first two moments. -/
noncomputable def flat (t : Simplex 2) : ℂ := ⟨1 - 2 * t.1 1, 1 - 2 * t.1 1 * (2 * t.1 0 + t.1 1)⟩

theorem total (t : Simplex 2) : t.1 0 + t.1 1 + t.1 2 = 1 := by
  have s := t.2.2
  simpa only [Nat.reduceAdd, Fin.sum_univ_three] using s

theorem upper_gap (t : Simplex 2) :
    1 - (1 - (flat t).re) ^ 2 / 2 - (flat t).im = 4 * t.1 0 * t.1 1 := by
  simp only [flat]; ring

theorem lower_gap (t : Simplex 2) :
    (flat t).im - ((1 + (flat t).re) ^ 2 / 2 - 1) = 4 * t.1 1 * t.1 2 := by
  have := total t
  simp only [flat]
  linear_combination -4 * t.1 1 * this

theorem flat_mem (t : Simplex 2) : flat t ∈ Body := by
  have h1 := upper_gap t
  have h2 := lower_gap t
  have := mul_nonneg (t.2.1 0) (t.2.1 1)
  have := mul_nonneg (t.2.1 1) (t.2.1 2)
  constructor <;> linarith

theorem flat_border (t : Simplex 2) :
    flat t ∈ frontier Body ↔ t.1 0 * t.1 1 = 0 ∨ t.1 1 * t.1 2 = 0 := by
  rw [body_frontier (flat_mem t)]
  have h1 := upper_gap t
  have h2 := lower_gap t
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

theorem flat_surjective {z : ℂ} (h : z ∈ Body) : ∃ t, flat t = z := by
  obtain ⟨h1, h2⟩ := h
  have hx : -1 ≤ z.re := by nlinarith
  have hx' : z.re ≤ 1 := by nlinarith
  by_cases h0 : z.re = 1
  · refine ⟨⟨![1, 0, 0], fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩, ?_⟩
    rw [h0] at h1 h2
    apply Complex.ext
    · simp [flat, h0]
    · simp only [flat, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
  · have hd : 0 < 1 - z.re := sub_pos.2 (lt_of_le_of_ne hx' h0)
    let d := (1 - z.re) / 2
    let s := (1 - z.im) / (1 - z.re)
    have hs : s * (1 - z.re) = 1 - z.im := div_mul_cancel₀ _ hd.ne'
    have a0 : d ≤ s := by
      rw [le_div_iff₀ hd]; simp only [d]; nlinarith
    have b1 : s ≤ 2 - d := by
      rw [div_le_iff₀ hd]; simp only [d]; nlinarith
    refine ⟨⟨![(s - d) / 2, d, 1 - (s + d) / 2], fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i
      · change 0 ≤ (s - d) / 2; linarith
      · change 0 ≤ d; simp only [d]; linarith
      · change 0 ≤ 1 - (s + d) / 2; linarith
    · simp only [Nat.reduceAdd, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    · apply Complex.ext
      · change 1 - 2 * d = z.re; simp only [d]; ring
      · change 1 - 2 * d * (2 * ((s - d) / 2) + d) = z.im
        have : 2 * d = 1 - z.re := by simp only [d]; ring
        rw [this]
        linear_combination -hs

/-- Only the side `02` is shrunk. -/
theorem flat_inj {t t' : Simplex 2} (h : flat t = flat t') : t = t' ∨ (t.1 1 = 0 ∧ t'.1 1 = 0) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [flat] at hr hi
  have e1 : t.1 1 = t'.1 1 := by linarith
  by_cases h0 : t.1 1 = 0
  · exact .inr ⟨h0, e1 ▸ h0⟩
  · left
    rw [← e1] at hi
    have e0 : t.1 0 = t'.1 0 := by
      apply mul_left_cancel₀ h0
      linarith
    have := total t
    have := total t'
    apply Subtype.ext
    funext i
    change Fin 3 at i
    fin_cases i
    · exact e0
    · exact e1
    · change t.1 2 = t'.1 2; linarith

theorem continuous_flat : Continuous flat := by
  have c (a : Fin 3) : Continuous fun t : Simplex 2 => t.1 a :=
    (continuous_apply a).comp continuous_subtypeVal
  have : flat = fun t => ((1 - 2 * t.1 1 : ℝ) : ℂ) +
      ((1 - 2 * t.1 1 * (2 * t.1 0 + t.1 1) : ℝ) : ℂ) * Complex.I := by
    funext t
    apply Complex.ext <;> simp [flat]
  rw [this]
  exact (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul (c 1)))).add
    ((Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_const.mul (c 1)).mul
      ((continuous_const.mul (c 0)).add (c 1))))).mul continuous_const)

instance : CompactSpace (Simplex 2) := by
  have : IsCompact {t : Fin 3 → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1} := by
    refine (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · rw [Set.ofPred_and]
      refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · rintro t ⟨h0, h1⟩
      exact ⟨h0, fun i => (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans_eq h1⟩
  exact isCompact_iff_compactSpace.1 this

variable {G : Type} [Group G] {g : G} (hg : g ≠ 1) (two : ∀ x : G, x = 1 ∨ x = g)

theorem pt_of_flat {t t' : Simplex 2} (h : flat t = flat t') :
    pt (tri hg two) t = pt (tri hg two) t' := by
  rcases flat_inj h with rfl | ⟨h, h'⟩
  · rfl
  · exact side02 hg two h h'

/-- Antipodal points of the border are glued: the loop is run through twice. -/
theorem pt_of_antipodal {t t' : Simplex 2} (hb : flat t ∈ frontier Body) (h : flat t' = -flat t) :
    pt (tri hg two) t = pt (tri hg two) t' := by
  -- a point of the side `12` and the opposite one on the side `01`
  have key : ∀ {t t' : Simplex 2}, t.1 0 = 0 → flat t' = -flat t →
      pt (tri hg two) t = pt (tri hg two) t' := by
    intro t t' h0 h
    let s : Simplex 2 := push (SimplexCategory.δ 2) (drop 0 t h0)
    have s0 : s.1 0 = t.1 1 := push_δ_succAbove 2 (drop 0 t h0) 0
    have s1 : s.1 1 = t.1 2 := push_δ_succAbove 2 (drop 0 t h0) 1
    have s2 : s.1 2 = 0 := push_δ_self 2 (drop 0 t h0)
    refine (side01 hg two h0 s2 s0.symm).trans (pt_of_flat hg two ?_)
    have e := total t
    rw [h0, zero_add] at e
    have e' : t.1 2 = 1 - t.1 1 := by linarith
    rw [h]
    apply Complex.ext
    · simp only [flat, Complex.neg_re, s1, e']; ring
    · simp only [flat, Complex.neg_im, s0, s1, e', h0]; ring
  have key' : ∀ {t t' : Simplex 2}, t.1 2 = 0 → flat t' = -flat t →
      pt (tri hg two) t = pt (tri hg two) t' := by
    intro t t' h2 h
    let s : Simplex 2 := push (SimplexCategory.δ 0) (drop 2 t h2)
    have s0 : s.1 0 = 0 := push_δ_self 0 (drop 2 t h2)
    have s1 : s.1 1 = t.1 0 := push_δ_succAbove 0 (drop 2 t h2) 0
    refine (side01 hg two s0 h2 s1).symm.trans (pt_of_flat hg two ?_)
    have e := total t
    rw [h2, add_zero] at e
    have e' : t.1 1 = 1 - t.1 0 := by linarith
    rw [h]
    apply Complex.ext
    · simp only [flat, Complex.neg_re, s1, e']; ring
    · simp only [flat, Complex.neg_im, s0, s1, e']; ring
  have mid : t.1 1 = 0 → pt (tri hg two) t = pt (tri hg two) t' := by
    intro h1
    let c : Simplex 2 := ⟨![0, 0, 1], fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_three]⟩
    have hc : flat c = flat t := by
      apply Complex.ext <;> simp [flat, c, h1]
    exact (pt_of_flat hg two hc).symm.trans (key (t := c) rfl (h.trans (by rw [hc])))
  rcases (flat_border t).1 hb with h | h <;> rcases mul_eq_zero.1 h with h | h
  · exact key h ‹_›
  · exact mid h
  · exact mid h
  · exact key' h ‹_›

/-- The products of moments tell apart all points of the triangle that are not glued. -/
theorem flat_of_products (t t' : Simplex 2)
    (h : products hg two (pt (tri hg two) t) = products hg two (pt (tri hg two) t')) :
    flat t = flat t' ∨ (flat t ∈ frontier Body ∧ flat t' = -flat t) := by
  have hp : ∀ i j, moment (tri hg two) t i * moment (tri hg two) t j =
      moment (tri hg two) t' i * moment (tri hg two) t' j :=
    fun i j => congrFun (congrFun h i) j
  rw [moment_tri, moment_tri] at hp
  rcases eq_or_neg hp with e | e
  · left
    have e0 := e 0
    have e1 := e 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    apply Complex.ext
    · exact e0
    · simp only [flat]; linear_combination e1
  · right
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at e0 e1 e2
    have hf : flat t' = -flat t := by
      apply Complex.ext
      · simp only [flat, Complex.neg_re]; linarith
      · simp only [flat, Complex.neg_im]; linear_combination e1
    refine ⟨?_, hf⟩
    -- the numbers `t₀ + t₁`, `t₀' + t₁'`, `0` and `1`, `t₀`, `t₀'` have the same power sums
    have prod : t.1 0 * t'.1 0 = 0 := by
      generalize t.1 0 = a at *
      generalize t'.1 0 = a' at *
      generalize t.1 1 = d at *
      generalize t'.1 1 = d' at *
      have h1 : 1 + a + a' = (a + d) + (a' + d') := by linarith
      have h2 : 1 + a ^ 2 + a' ^ 2 = (a + d) ^ 2 + (a' + d') ^ 2 := by linarith
      have h3 : 1 + a ^ 3 + a' ^ 3 = (a + d) ^ 3 + (a' + d') ^ 3 := by linarith
      generalize a + d = b at *
      generalize a' + d' = b' at *
      have : 6 * (a * a') = 0 := by
        linear_combination ((1 + a + a') ^ 2 + (1 + a + a') * (b + b') + (b + b') ^ 2 -
          3 * (1 + a ^ 2 + a' ^ 2)) * h1 - 3 * (b + b') * h2 + 2 * h3
      linarith
    rw [flat_border]
    rcases mul_eq_zero.1 prod with h | h
    · left; rw [h, zero_mul]
    · right
      have u := upper_gap t'
      have l := lower_gap t
      rw [h, hf] at u
      simp only [Complex.neg_re, Complex.neg_im] at u
      linarith

/-- The points of the triangle that are glued in the realisation. -/
theorem pt_eq_iff (t t' : Simplex 2) : pt (tri hg two) t = pt (tri hg two) t' ↔
    flat t = flat t' ∨ (flat t ∈ frontier Body ∧ flat t' = -flat t) :=
  ⟨fun h => flat_of_products hg two t t' (congrArg _ h),
    fun h => h.elim (pt_of_flat hg two) fun h => pt_of_antipodal hg two h.1 h.2⟩

include hg two in
/-- `x.cat.simplicial.two-elements.solution`, step 2: the subset is the projective plane. -/
theorem plane : Nonempty (Low (N G) ≃ₜ ProjectivePlane) := by
  -- the triangle covers the subset
  let q : C(Simplex 2, Low (N G)) :=
    ⟨fun t => ⟨pt (tri hg two) t, 2, le_rfl, tri hg two, t, rfl⟩,
      (continuous_pt _).subtype_mk _⟩
  have hq : Function.Surjective q := fun p => by
    obtain ⟨t, ht⟩ := exists_tri hg two p.2
    exact ⟨t, Subtype.ext ht⟩
  -- the subset is a Hausdorff space: the products of moments separate its points
  have inj : Function.Injective fun p : Low (N G) => products hg two p.1 := by
    intro p p' h
    obtain ⟨t, rfl⟩ := hq p
    obtain ⟨t', rfl⟩ := hq p'
    exact Subtype.ext ((pt_eq_iff hg two t t').2 (flat_of_products hg two t t' h))
  have : T2Space (Low (N G)) :=
    T2Space.of_injective_continuous inj ((products hg two).continuous.comp continuous_subtypeVal)
  have quot : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hq
  -- the triangle covers the disc
  let r : C(Simplex 2, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun t => ⟨round (flat t), mem_closedBall_zero_iff.2 ((round_mem _).2 (flat_mem t))⟩,
      (round.continuous.comp continuous_flat).subtype_mk _⟩
  have hr : Function.Surjective r := fun z => by
    have hz : round.symm z.1 ∈ Body := by
      rw [← round_mem, round.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 z.2
    obtain ⟨t, ht⟩ := flat_surjective hz
    exact ⟨t, Subtype.ext (by change round (flat t) = _; rw [ht, round.apply_symm_apply])⟩
  have quot' : IsQuotientMap r := r.continuous.isClosedMap.isQuotientMap r.continuous hr
  let s : C(Simplex 2, ProjectivePlane) :=
    ⟨fun t => Quotient.mk _ (r t), continuous_quotient_mk'.comp r.continuous⟩
  have quot'' : IsQuotientMap s := isQuotientMap_quotient_mk'.comp quot'
  -- the same points are identified
  have same (t t' : Simplex 2) : q t = q t' ↔ s t = s t' := by
    have h1 : q t = q t' ↔ pt (tri hg two) t = pt (tri hg two) t' := Subtype.ext_iff
    have h2 : s t = s t' ↔ (r t = r t' ∨ (‖(r t).1‖ = 1 ∧ (r t').1 = -(r t).1)) := Quotient.eq
    have h3 : r t = r t' ↔ flat t = flat t' := Subtype.ext_iff.trans round.injective.eq_iff
    have h4 : (r t').1 = -(r t).1 ↔ flat t' = -flat t := by
      change round (flat t') = -round (flat t) ↔ _
      rw [← round_neg, round.injective.eq_iff]
    have h5 : ‖(r t).1‖ = 1 ↔ flat t ∈ frontier Body := round_border _
    rw [h1, h2, h3, h4, h5, pt_eq_iff]
  have f1 : Function.FactorsThrough s q := fun t t' h => (same t t').1 h
  have f2 : Function.FactorsThrough q s := fun t t' h => (same t t').2 h
  have a (t : Simplex 2) : quot.lift s f1 (q t) = s t :=
    congrArg (fun f : C(Simplex 2, ProjectivePlane) => f t) (quot.lift_comp s f1)
  have b (t : Simplex 2) : quot''.lift q f2 (s t) = q t :=
    congrArg (fun f : C(Simplex 2, Low (N G)) => f t) (quot''.lift_comp q f2)
  exact ⟨{
    toFun := quot.lift s f1
    invFun := quot''.lift q f2
    left_inv := fun p => by
      obtain ⟨t, rfl⟩ := hq p
      rw [a, b]
    right_inv := fun p => by
      obtain ⟨t, rfl⟩ := quot''.surjective p
      rw [b, a]
    continuous_toFun := (quot.lift s f1).continuous
    continuous_invFun := (quot''.lift q f2).continuous }⟩

end Plane

/-- `x.cat.simplicial.two-elements.solution`. Let `G = {1, g}` with `g ≠ 1`; then `g² = 1`. The nerve
of `G` has `2^n` simplices of dimension `n`, and exactly one of them, the string `(g, …, g)`, is not
of the form `s_i y`. The subset of the realisation that consists of the images of the simplices of
dimension at most `2` is homeomorphic to the projective plane, the disc with antipodal points of its
border identified. -/
theorem twoElements {G : Type} [Group G] {g : G} (hg : g ≠ 1) (two : ∀ x : G, x = 1 ∨ x = g) :
    g * g = 1 ∧
    (∀ n : ℕ, Nat.card ((N G) _⦋n⦌) = 2 ^ n ∧ Nat.card {x : (N G) _⦋n⦌ // IsNew x} = 1 ∧
      ∀ x : (N G) _⦋n⦌, IsNew x ↔ ∀ i, string x i = g) ∧
    Nonempty (Low (N G) ≃ₜ ProjectivePlane) :=
  ⟨square hg two, fun n => ⟨(numbers hg two n).1, (numbers hg two n).2, isNew_iff hg two⟩,
    plane hg two⟩

end Arche.Lessons.SimplicialSets.TwoElements
