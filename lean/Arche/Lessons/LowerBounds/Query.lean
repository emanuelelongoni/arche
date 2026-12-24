import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Decision trees, certificates, sensitivity and the degree of a function of `n` bits. -/

namespace Arche.Lessons.LowerBounds.Query

open Finset

/-- An input: `n` bits. -/
abbrev Cube (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- A decision tree. The first subtree belongs to `x_i = 0`, the second one to `x_i = 1`. -/
inductive Tree (n : ℕ)
  | leaf (b : Bool)
  | node (i : Fin n) (t₀ t₁ : Tree n)

/-- The bit at the leaf that `x` reaches. -/
def Tree.eval : Tree n → Cube n → Bool
  | .leaf b, _ => b
  | .node i t₀ t₁, x => if x i then t₁.eval x else t₀.eval x

/-- The largest number of inner nodes on a path. -/
def Tree.depth : Tree n → ℕ
  | .leaf _ => 0
  | .node _ t₀ t₁ => max t₀.depth t₁.depth + 1

def Tree.Computes (t : Tree n) (f : Cube n → Bool) : Prop := ∀ x, t.eval x = f x

/-- The least depth of a decision tree for `f`. -/
noncomputable def D (f : Cube n → Bool) : ℕ := sInf {d | ∃ t : Tree n, t.Computes f ∧ t.depth = d}

/-- `S` is a certificate of `f` at `x`. -/
def IsCert (f : Cube n → Bool) (x : Cube n) (S : Finset (Fin n)) : Prop :=
  ∀ y : Cube n, (∀ i ∈ S, y i = x i) → f y = f x

/-- The least number such that `f` has at every `x` a certificate with at most so many
elements. -/
noncomputable def C (f : Cube n → Bool) : ℕ := sInf {c | ∀ x, ∃ S, IsCert f x S ∧ S.card ≤ c}

/-- The input `x` with the place `i` changed. -/
def change (x : Cube n) (i : Fin n) : Cube n := Function.update x i (!x i)

/-- The places that are sensitive for `f` at `x`. -/
def sensitive (f : Cube n → Bool) (x : Cube n) : Finset (Fin n) :=
  univ.filter fun i => f (change x i) ≠ f x

/-- The sensitivity: the largest number of sensitive places. -/
def s (f : Cube n → Bool) : ℕ := univ.sup fun x => (sensitive f x).card

/-- A bit as a real number. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The value of `∑_S c_S ∏_{i ∈ S} x_i` at `x`. -/
noncomputable def value (c : Finset (Fin n) → ℝ) (x : Cube n) : ℝ := ∑ S, c S * ∏ i ∈ S, bit (x i)

/-- The input with ones exactly at the places in `T`. -/
def point (T : Finset (Fin n)) : Cube n := fun i => decide (i ∈ T)

theorem prod_bit (S : Finset (Fin n)) (x : Cube n) :
    ∏ i ∈ S, bit (x i) = if ∀ i ∈ S, x i = true then 1 else 0 := by
  unfold bit
  rw [Finset.prod_ite_zero]
  simp

/-- At the input with ones exactly at `T` the value is the sum of the `c_S` with `S ⊆ T`. -/
theorem value_point (c : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    value c (point T) = ∑ S ∈ T.powerset, c S := by
  unfold value
  simp only [prod_bit, point, decide_eq_true_eq, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S; simp [Finset.subset_iff]

/-- Only the polynomial `0` is `0` on the cube: look at a smallest `S` with `c_S ≠ 0`. -/
theorem unique_zero (c : Finset (Fin n) → ℝ) (h : ∀ x, value c x = 0) : c = 0 := by
  by_contra hc
  obtain ⟨S₀, hS₀⟩ := Function.ne_iff.1 hc
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (univ.filter fun S => c S ≠ 0) Finset.card
    ⟨S₀, by simpa using hS₀⟩
  rw [Finset.mem_filter] at hS
  have h1 := h (point S)
  rw [value_point, Finset.sum_eq_single S] at h1
  · exact hS.2 h1
  · intro T hT hne
    by_contra h0
    have := hmin T (by simpa using h0)
    exact hne (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.1 hT) this)
  · intro h; exact absurd (Finset.mem_powerset_self S) h

/-! The functions on the cube that are combinations of the products `∏_{i ∈ S} x_i`, `|S| ≤ k`. -/

/-- `g` is given on the cube by a polynomial `∑ c_S ∏_{i ∈ S} x_i` of degree at most `k`. -/
def OfDegree (k : ℕ) (g : Cube n → ℝ) : Prop :=
  ∃ c : Finset (Fin n) → ℝ, (∀ S, c S ≠ 0 → S.card ≤ k) ∧ ∀ x, value c x = g x

theorem OfDegree.mono {j k : ℕ} (h : j ≤ k) {g : Cube n → ℝ} (hg : OfDegree j g) :
    OfDegree k g := by
  obtain ⟨c, hc, h'⟩ := hg
  exact ⟨c, fun S hS => (hc S hS).trans h, h'⟩

theorem OfDegree.add {k : ℕ} {g h : Cube n → ℝ} (hg : OfDegree k g) (hh : OfDegree k h) :
    OfDegree k (fun x => g x + h x) := by
  obtain ⟨c, hc, h1⟩ := hg
  obtain ⟨d, hd, h2⟩ := hh
  refine ⟨fun S => c S + d S, fun S hS => ?_, fun x => ?_⟩
  · by_contra h
    exact hS (by simp only [not_imp_comm.1 (hc S) h, not_imp_comm.1 (hd S) h, add_zero])
  · simp only [← h1, ← h2]; simp [value, add_mul, Finset.sum_add_distrib]

theorem ofDegree_const (k : ℕ) (a : ℝ) : OfDegree k (fun _ : Cube n => a) := by
  classical
  refine ⟨fun S => if S = ∅ then a else 0, fun S hS => ?_, fun x => ?_⟩
  · have : S = ∅ := by by_contra h; simp [h] at hS
    simp [this]
  · simp [value, ite_mul]

/-- Multiply by a factor `x_i` or `1 - x_i`. The power `x_i²` is replaced by `x_i`. -/
theorem OfDegree.factor {k : ℕ} {g : Cube n → ℝ} (hg : OfDegree k g) (i : Fin n) (b : Bool) :
    OfDegree (k + 1) (fun x => bit (x i == b) * g x) := by
  classical
  obtain ⟨c, hc, h1⟩ := hg
  -- first the factor `x_i`
  have hx : OfDegree (k + 1) (fun x => bit (x i) * g x) := by
    refine ⟨fun T => ∑ S, if insert i S = T then c S else 0, fun T hT => ?_, fun x => ?_⟩
    · obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
      by_cases h : insert i S = T
      · rw [ite_eq_left h] at hS
        rw [← h]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hc S hS) 1)
      · rw [ite_eq_right h] at hS; exact absurd rfl hS
    · unfold value
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm, ← h1, value, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _), prod_bit, prod_bit]
      simp only [Finset.mem_insert, forall_eq_or_imp, bit]
      by_cases h : x i = true <;> simp [h]
  cases b with
  | true => simpa using hx
  | false =>
    obtain ⟨d, hd, h2⟩ := hx
    have hneg : OfDegree (k + 1) (fun x => -(bit (x i) * g x)) := by
      refine ⟨fun S => -d S, fun S hS => hd S (by simpa using hS), fun x => ?_⟩
      simp only at h2 ⊢; rw [← h2]; simp [value]
    have := (OfDegree.mono (Nat.le_succ k) ⟨c, hc, h1⟩).add hneg
    convert this using 2 with x
    cases x i <;> simp [bit]

theorem OfDegree.sum {k : ℕ} (l : List (Cube n → ℝ)) (h : ∀ g ∈ l, OfDegree k g) :
    OfDegree k (fun x => (l.map fun g => g x).sum) := by
  induction l with
  | nil => simpa using ofDegree_const k 0
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h g (by simp)).add (ih fun g' hg' => h g' (by simp [hg']))

/-- The product of factors `x_i` or `1 - x_i` along a list. -/
theorem ofDegree_path (l : List (Fin n × Bool)) :
    OfDegree l.length (fun x => (l.map fun p => bit (x p.1 == p.2)).prod) := by
  induction l with
  | nil => simpa using ofDegree_const 0 1
  | cons p l ih => simpa using ih.factor p.1 p.2

/-- There is exactly one polynomial `∑_S c_S ∏_{i ∈ S} x_i` that is equal to `f` on the cube. -/
theorem exists_unique (f : Cube n → Bool) : ∃! c, ∀ x, value c x = bit (f x) := by
  classical
  -- add the products `∏_{a_i=1} x_i ∏_{a_i=0} (1 - x_i)` over all `a` with `f(a) = 1`
  let l : List (Cube n → ℝ) := (univ.filter fun a : Cube n => f a = true).toList.map fun a x =>
    ((List.finRange n).map fun i => bit (x i == a i)).prod
  have hl : OfDegree n (fun x => (l.map fun g => g x).sum) := by
    refine OfDegree.sum l fun g hg => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
    have := ofDegree_path ((List.finRange n).map fun i => (i, a i))
    simpa [Function.comp_def] using this
  obtain ⟨c, -, hc⟩ := hl
  have hc' : ∀ x, value c x = bit (f x) := fun x => by
    rw [hc]
    have hpt : ∀ a : Cube n, ((List.finRange n).map fun i => bit (x i == a i)).prod =
        if a = x then 1 else 0 := fun a => by
      rw [← List.ofFn_eq_map, List.prod_ofFn]
      by_cases h : a = x
      · simp [h, bit]
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
        rw [ite_eq_right h]
        exact Finset.prod_eq_zero (mem_univ i) (by simp [bit, Ne.symm hi])
    simp only [l, List.map_map, Function.comp_def, hpt]
    rw [Finset.sum_map_toList]
    simp [bit]
  refine ⟨c, hc', fun d hd => ?_⟩
  have := unique_zero (fun S => d S - c S) fun x => by
    have : value (fun S => d S - c S) x = value d x - value c x := by
      simp [value, sub_mul, Finset.sum_sub_distrib]
    rw [this, hd, hc', sub_self]
  funext S
  exact sub_eq_zero.1 (congrFun this S)

/-- The coefficients of the polynomial of `f`. -/
noncomputable def coeff (f : Cube n → Bool) : Finset (Fin n) → ℝ := (exists_unique f).choose

theorem coeff_spec (f : Cube n → Bool) (x : Cube n) : value (coeff f) x = bit (f x) :=
  (exists_unique f).choose_spec.1 x

theorem coeff_unique (f : Cube n → Bool) (c : Finset (Fin n) → ℝ)
    (h : ∀ x, value c x = bit (f x)) : coeff f = c :=
  ((exists_unique f).choose_spec.2 c h).symm

open Classical in
/-- The degree: the largest `|S|` with `c_S ≠ 0`, and `0` for the polynomial `0`. -/
noncomputable def deg (f : Cube n → Bool) : ℕ :=
  (univ.filter fun S => coeff f S ≠ 0).sup Finset.card

theorem deg_le {f : Cube n → Bool} {k : ℕ} (h : OfDegree k (fun x => bit (f x))) : deg f ≤ k := by
  classical
  obtain ⟨c, hc, h1⟩ := h
  refine Finset.sup_le fun S hS => hc S ?_
  rw [Finset.mem_filter, coeff_unique f c h1] at hS
  exact hS.2

/-- The tree that reads all places of a list and then goes on with `k`, which gets the input as far
as it is known; `a` is what is assumed about the other places. -/
def ask : List (Fin n) → (Cube n → Tree n) → Cube n → Tree n
  | [], k, a => k a
  | i :: l, k, a => .node i (ask l k (Function.update a i false)) (ask l k (Function.update a i true))

theorem ask_depth (l : List (Fin n)) (k : Cube n → Tree n) (a : Cube n) (B : ℕ)
    (h : ∀ a, (k a).depth ≤ B) : (ask l k a).depth ≤ l.length + B := by
  induction l generalizing a with
  | nil => simpa [ask] using h a
  | cons i l ih =>
    have h1 := ih (Function.update a i false)
    have h2 := ih (Function.update a i true)
    simp only [ask, Tree.depth, List.length_cons]
    omega

theorem ask_eval (l : List (Fin n)) (k : Cube n → Tree n) (a x : Cube n) :
    (ask l k a).eval x = (k fun j => if j ∈ l then x j else a j).eval x := by
  induction l generalizing a with
  | nil => simp [ask]
  | cons i l ih =>
    have e : ∀ b, x i = b → (fun j => if j ∈ l then x j else Function.update a i b j) =
        fun j => if j ∈ i :: l then x j else a j := fun b hb => by
      funext j
      by_cases hj : j ∈ l
      · simp [hj]
      · by_cases hji : j = i
        · subst hji; simp [hj, hb]
        · simp [hj, hji]
    simp only [ask, Tree.eval]
    cases hb : x i
    · simp only [Bool.false_eq_true, ite_false]; rw [ih, e false hb]
    · simp only [ite_true]; rw [ih, e true hb]

/-- Some tree computes `f`: read all places. -/
theorem exists_tree (f : Cube n → Bool) : ∃ t : Tree n, t.Computes f ∧ t.depth ≤ n := by
  refine ⟨ask (List.finRange n) (fun a => .leaf (f a)) fun _ => false, fun x => ?_, ?_⟩
  · rw [ask_eval]; simp [Tree.eval]
  · simpa using ask_depth (List.finRange n) (fun a => .leaf (f a)) (fun _ => false) 0
      fun _ => le_rfl

theorem D_spec (f : Cube n → Bool) : ∃ t : Tree n, t.Computes f ∧ t.depth = D f := by
  obtain ⟨t, ht, -⟩ := exists_tree f
  exact Nat.sInf_mem (s := {d | ∃ t : Tree n, t.Computes f ∧ t.depth = d}) ⟨_, t, ht, rfl⟩

theorem D_le {f : Cube n → Bool} {t : Tree n} (h : t.Computes f) : D f ≤ t.depth :=
  Nat.sInf_le ⟨t, h, rfl⟩

theorem C_spec (f : Cube n → Bool) (x : Cube n) : ∃ S, IsCert f x S ∧ S.card ≤ C f := by
  refine Nat.sInf_mem (s := {c | ∀ x, ∃ S, IsCert f x S ∧ S.card ≤ c}) ⟨n, fun x => ?_⟩ x
  exact ⟨univ, fun y hy => by rw [show y = x from funext fun i => hy i (mem_univ i)], by simp⟩

theorem C_le {f : Cube n → Bool} {c : ℕ} (h : ∀ x, ∃ S, IsCert f x S ∧ S.card ≤ c) : C f ≤ c :=
  Nat.sInf_le h

theorem le_s (f : Cube n → Bool) (x : Cube n) : (sensitive f x).card ≤ s f :=
  Finset.le_sup (f := fun x => (sensitive f x).card) (mem_univ x)

end Arche.Lessons.LowerBounds.Query
