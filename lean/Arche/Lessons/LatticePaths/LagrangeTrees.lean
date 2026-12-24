import Arche.Lessons.Partitions.Exponential
import Arche.Lessons.Partitions.Substitution

namespace Arche.Lessons.LatticePaths.LagrangeTrees
open Finset Relation Classical
open Partitions.Exponential (egf sizes Fiber invFact cancelFact)
noncomputable section

/-! ### Rooted forests

A function `q : V → Option V` gives each vertex its parent, or none. -/

section Forests
variable {V : Type} [Fintype V] [DecidableEq V]

/-- There are no cycles: nobody is a proper descendant of itself. -/
def IsForest (q : V → Option V) : Prop := ∀ v, ¬ TransGen (fun u w => q u = some w) v v

/-- `u` lies in the tree below `w`. -/
abbrev Under (q : V → Option V) (u w : V) : Prop := ReflTransGen (fun u w => q u = some w) u w

/-- The number `d(v)` of the children of `v`. -/
def children (q : V → Option V) (v : V) : ℕ := #{u | q u = some v}

/-- The number of the roots, that is, of the trees. -/
def trees (q : V → Option V) : ℕ := #{u | q u = none}

omit [DecidableEq V] in
lemma forest_induction {q : V → Option V} (h : IsForest q) {P : V → Prop}
    (root : ∀ v, q v = none → P v) (step : ∀ u w, q u = some w → P w → P u) (v : V) : P v := by
  let r : V → V → Prop := fun w u => TransGen (fun u w => q u = some w) u w
  have : IsTrans V r := ⟨fun _ _ _ x y => y.trans x⟩
  have : Std.Irrefl r := ⟨fun v => h v⟩
  refine (Finite.wellFounded_of_trans_of_irrefl r).induction v fun u ih => ?_
  cases e : q u with
  | none => exact root u e
  | some w => exact step u w e (ih w (.single e))

omit [DecidableEq V] in
/-- Each vertex of a forest lies below exactly one root. -/
lemma exists_root {q : V → Option V} (h : IsForest q) :
    ∃ rt : V → V, (∀ v, q (rt v) = none ∧ Under q v (rt v)) ∧
      ∀ v r, q r = none → Under q v r → r = rt v := by
  have ex : ∀ v, ∃ r, q r = none ∧ Under q v r := forest_induction h
    (fun v e => ⟨v, e, .refl⟩) fun u w e ⟨r, hr, a⟩ => ⟨r, hr, .head e a⟩
  choose rt hrt using ex
  refine ⟨rt, hrt, fun v r hr a => ?_⟩
  have key : ∀ v s, q s = none → Under q v s → Under q v r → r = s :=
    forest_induction h (P := fun v => ∀ s, q s = none → Under q v s → Under q v r → r = s)
      (fun v e s _ a b => by
        rcases ReflTransGen.cases_head a with rfl | ⟨w, hw, -⟩
        · rcases ReflTransGen.cases_head b with rfl | ⟨w, hw, -⟩
          · rfl
          · rw [e] at hw; cases hw
        · rw [e] at hw; cases hw)
      (fun u w e ih s hs a b => by
        have go : ∀ s, q s = none → Under q u s → Under q w s := fun s hs a => by
          rcases ReflTransGen.cases_head a with rfl | ⟨w', hw, a⟩
          · rw [hs] at e; cases e
          · rw [e] at hw; cases hw; exact a
        exact ih s hs (go s hs a) (go r hr b))
  exact key v _ (hrt v).1 (hrt v).2 a

/-- Each vertex is a root or the child of one vertex. -/
lemma sum_children (q : V → Option V) : ∑ v, children q v + trees q = Fintype.card V := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset V)) (f := q) (t := univ)
    (fun _ _ => mem_univ _)
  rw [Fintype.sum_option] at h
  rw [card_univ] at h
  rw [h, add_comm]; rfl

/-! ### Step 3: building a forest edge by edge -/

/-- The forest after the edges in the list. An edge is written as (parent, child), and the last
edge stands at the head of the list. In the beginning all vertices are roots. -/
def built : List (V × V) → V → Option V
  | [] => fun _ => none
  | e :: s => Function.update (built s) e.2 (some e.1)

/-- An edge joins a vertex to the root of another tree. -/
def Allowed (q : V → Option V) (v r : V) : Prop := q r = none ∧ ¬ Under q v r

/-- Each edge of the list is allowed at its time. -/
def Building : List (V × V) → Prop
  | [] => True
  | e :: s => Building s ∧ Allowed (built s) e.1 e.2

omit [Fintype V] in
lemma forest_add {q : V → Option V} (h : IsForest q) {v r : V} (a : Allowed q v r) :
    IsForest (Function.update q r (some v)) := by
  have key : ∀ x y, TransGen (fun u w => Function.update q r (some v) u = some w) x y →
      TransGen (fun u w => q u = some w) x y ∨ (Under q x r ∧ Under q v y) := by
    intro x y t
    induction t with
    | @single y e =>
      by_cases xr : x = r
      · subst xr
        rw [Function.update_self] at e
        cases e
        exact .inr ⟨.refl, .refl⟩
      · rw [Function.update_of_ne xr] at e
        exact .inl (.single e)
    | @tail y z _ e ih =>
      by_cases yr : y = r
      · subst yr
        rw [Function.update_self] at e
        cases e
        exact .inr ⟨ih.elim (fun t => t.to_reflTransGen) fun t => t.1, .refl⟩
      · rw [Function.update_of_ne yr] at e
        exact ih.imp (fun t => t.tail e) fun t => ⟨t.1, t.2.tail e⟩
  intro x t
  rcases key x x t with t | ⟨t, t'⟩
  · exact h x t
  · exact a.2 (t'.trans t)

omit [Fintype V] in
/-- A part of a forest is a forest. -/
lemma forest_remove {q : V → Option V} (h : IsForest q) (r : V) :
    IsForest (Function.update q r none) := fun x t => h x <| TransGen.mono (fun u w e => by
  by_cases ur : u = r
  · subst ur; rw [Function.update_self] at e; cases e
  · rwa [Function.update_of_ne ur] at e) _ _ t

lemma trees_add {q : V → Option V} {r : V} (hr : q r = none) (v : V) :
    trees (Function.update q r (some v)) + 1 = trees q := by
  have : ({u | Function.update q r (some v) u = none} : Finset V) =
      ({u | q u = none} : Finset V).erase r := by
    ext u
    by_cases ur : u = r <;> simp [ur, Function.update_of_ne]
  rw [trees, this, trees]
  exact card_erase_add_one (by simp [hr])

lemma children_add {q : V → Option V} {r : V} (hr : q r = none) (v w : V) :
    children (Function.update q r (some v)) w = children q w + if v = w then 1 else 0 := by
  split_ifs with e
  · subst e
    have : ({u | Function.update q r (some v) u = some v} : Finset V) =
        insert r ({u | q u = some v} : Finset V) := by
      ext u
      by_cases ur : u = r <;> simp [ur, Function.update_of_ne]
    rw [children, this, card_insert_of_notMem (by simp [hr]), children]
  · rw [children, children, add_zero]
    congr 1
    ext u
    by_cases ur : u = r <;> simp [ur, Function.update_of_ne, hr, e]

lemma built_facts {s : List (V × V)} (h : Building s) :
    IsForest (built s) ∧ trees (built s) + s.length = Fintype.card V ∧
      ∀ v, children (built s) v = (s.map Prod.fst).count v := by
  induction s with
  | nil =>
    refine ⟨fun v t => ?_, by simp [built, trees], fun v => by simp [built, children]⟩
    obtain ⟨w, e, -⟩ := TransGen.head'_iff.mp t
    cases e
  | cons e s ih =>
    obtain ⟨h1, h2, h3⟩ := ih h.1
    refine ⟨forest_add h1 h.2, ?_, fun v => ?_⟩
    · have := trees_add h.2.1 e.1
      rw [List.length_cons, built]; omega
    · rw [built, children_add h.2.1, h3, List.map_cons, List.count_cons]
      simp

/-- When there are `m` trees, there are `m-1` roots of trees that do not contain `v`. -/
lemma card_allowed {q : V → Option V} (h : IsForest q) (v : V) :
    #{r | Allowed q v r} = trees q - 1 := by
  obtain ⟨rt, h1, h2⟩ := exists_root h
  have : ({r | Allowed q v r} : Finset V) = ({u | q u = none} : Finset V).erase (rt v) := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    simp only [Allowed]
    exact ⟨fun ⟨a, b⟩ => ⟨fun e => b (e ▸ (h1 v).2), a⟩, fun ⟨a, b⟩ => ⟨b, fun t => a (h2 v r b t)⟩⟩
  rw [this, trees, card_erase_of_mem (by simp [(h1 v).1])]

/-- The ways to build with a given word of parents. -/
def withParents : List V → Finset (List (V × V))
  | [] => {[]}
  | v :: w => ((withParents w).sigma fun s => {r | Allowed (built s) v r}).image
      fun p => (v, p.2) :: p.1

lemma mem_withParents {w : List V} {s : List (V × V)} :
    s ∈ withParents w ↔ Building s ∧ s.map Prod.fst = w := by
  induction w generalizing s with
  | nil => cases s <;> simp [withParents, Building]
  | cons v w ih =>
    simp only [withParents, mem_image, mem_sigma, mem_filter, mem_univ, true_and, Sigma.exists, ih]
    constructor
    · rintro ⟨s, r, ⟨⟨a, rfl⟩, b⟩, rfl⟩
      exact ⟨⟨a, b⟩, rfl⟩
    · cases s with
      | nil => simp
      | cons e s =>
        rintro ⟨⟨a, b⟩, c⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj c
        exact ⟨s, e.2, ⟨⟨a, rfl⟩, b⟩, rfl⟩

/-- There are `(n-1)(n-2)⋯k` choices for the children. -/
lemma card_withParents (w : List V) :
    #(withParents w) = (Fintype.card V - 1).descFactorial w.length := by
  induction w with
  | nil => simp [withParents]
  | cons v w ih =>
    rw [withParents, card_image_of_injective _ (by
      rintro ⟨s, r⟩ ⟨s', r'⟩ e
      simp only [List.cons.injEq, Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl⟩ := e
      rfl), card_sigma, sum_congr rfl (g := fun _ => Fintype.card V - 1 - w.length), sum_const, ih,
      smul_eq_mul, List.length_cons, Nat.descFactorial_succ, mul_comm]
    intro s hs
    obtain ⟨h1, h2⟩ := mem_withParents.mp hs
    obtain ⟨f, t, -⟩ := built_facts h1
    rw [card_allowed f, ← h2, List.length_map]
    omega

/-- All ways to build with `m` edges. -/
def buildings (V : Type) [Fintype V] [DecidableEq V] : ℕ → Finset (List (V × V))
  | 0 => {[]}
  | m+1 => ((buildings V m).sigma fun s => {e : V × V | Allowed (built s) e.1 e.2}).image
      fun p => p.2 :: p.1

lemma mem_buildings {m : ℕ} {s : List (V × V)} :
    s ∈ buildings V m ↔ Building s ∧ s.length = m := by
  induction m generalizing s with
  | zero => cases s <;> simp [buildings, Building]
  | succ m ih =>
    simp only [buildings, mem_image, mem_sigma, mem_filter, mem_univ, true_and, Sigma.exists, ih]
    constructor
    · rintro ⟨s, e, ⟨⟨a, rfl⟩, b⟩, rfl⟩
      exact ⟨⟨a, b⟩, rfl⟩
    · cases s with
      | nil => simp
      | cons e s =>
        rintro ⟨⟨a, b⟩, c⟩
        exact ⟨s, e, ⟨⟨a, by simpa using c⟩, b⟩, rfl⟩

/-- Each forest with `m` edges arises from each of the `m!` orders of its edges exactly once: each
of the `m` edges can be the last one, and the others are then in some order. -/
lemma card_orders (m : ℕ) (q : V → Option V) (h : IsForest q)
    (e : trees q + m = Fintype.card V) : #{s ∈ buildings V m | built s = q} = m.factorial := by
  induction m generalizing q with
  | zero =>
    have all : ∀ v, q v = none := fun v => by
      have : ({u | q u = none} : Finset V) = univ := (card_eq_iff_eq_univ _).mp (by rw [← e, add_zero, trees])
      have hv := mem_univ v
      rw [← this] at hv
      exact (mem_filter.mp hv).2
    have : q = fun _ => none := funext all
    subst this
    rw [buildings, filter_singleton, ite_eq_left (show built [] = fun _ : V => none from rfl), card_singleton,
      Nat.factorial_zero]
  | succ m ih =>
    -- the child of the last edge
    have maps : ∀ s ∈ ({s ∈ buildings V (m+1) | built s = q} : Finset _),
        (s.head?.map Prod.snd) ∈ (({r | q r ≠ none} : Finset V).image some) := by
      intro s hs'
      obtain ⟨hs, rfl⟩ := mem_filter.mp hs'
      clear hs'
      cases s with
      | nil => cases (mem_buildings.mp hs).2
      | cons e s =>
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, by simp [built]⟩)
    rw [card_eq_sum_card_fiberwise maps, sum_image fun _ _ _ _ h => Option.some_injective _ h,
      sum_congr rfl (g := fun _ => m.factorial), sum_const, smul_eq_mul, Nat.factorial_succ]
    · congr 1
      have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun r => q r = none)
      rw [card_univ] at this
      unfold trees at e
      simp only [ne_eq]
      omega
    · intro r hr
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hr).2
      have back : Function.update (Function.update q r none) r (some v) = q := by
        rw [Function.update_idem, ← hv, Function.update_eq_self]
      have t := trees_add (q := Function.update q r none) (r := r) (by simp) v
      rw [back] at t
      rw [← ih _ (forest_remove h r) (by omega)]
      refine (card_bij (fun s _ => (v, r) :: s) ?_ (fun _ _ _ _ h => (List.cons.inj h).2) ?_).symm
      · intro s hs
        obtain ⟨hs, eq⟩ := mem_filter.mp hs
        obtain ⟨hs, len⟩ := mem_buildings.mp hs
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_buildings.mpr
          ⟨⟨hs, by rw [eq]; simp, fun u => ?_⟩, by simp [len]⟩, by rw [built, eq]; exact back⟩, rfl⟩
        rw [eq] at u
        refine h r (TransGen.head' hv (ReflTransGen.mono (fun x y e => ?_) _ _ u))
        by_cases xr : x = r
        · subst xr; rw [Function.update_self] at e; cases e
        · rwa [Function.update_of_ne xr] at e
      · intro s h1
        obtain ⟨h2, hr⟩ := mem_filter.mp h1
        obtain ⟨h3, eq⟩ := mem_filter.mp h2
        obtain ⟨hs, len⟩ := mem_buildings.mp h3
        clear h1 h2 h3
        cases s with
        | nil => simp at hr
        | cons e s =>
          obtain ⟨v', r'⟩ := e
          obtain rfl : r' = r := by simpa using hr
          have : v' = v := by
            have := congrFun eq r'
            rw [hv, built] at this
            simpa using this
          subst this
          refine ⟨s, mem_filter.mpr ⟨mem_buildings.mpr ⟨hs.1, by simpa using len⟩, ?_⟩, rfl⟩
          rw [← eq, built, Function.update_idem]
          exact (Function.update_eq_self_iff.mpr hs.2.1.symm).symm
end Forests

/-- The rooted forests on `n` vertices with given numbers of children. Their number is `F`. -/
def withChildren {n : ℕ} (d : Fin n → ℕ) : Finset (Fin n → Option (Fin n)) :=
  {q | IsForest q ∧ ∀ v, children q v = d v}

/-- The words of length `m` in which each `v` occurs `d v` times. -/
def words {n : ℕ} (m : ℕ) (d : Fin n → ℕ) : Finset (Fin m → Fin n) := {g | ∀ v, sizes g v = d v}

lemma card_words {n m : ℕ} (d : Fin n → ℕ) (h : ∑ v, d v = m) :
    #(words m d) * ∏ v, (d v).factorial = m.factorial := by
  let l : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm d
  rw [Partitions.Exponential.multinom l (mem_finsuppAntidiag.mpr ⟨h, subset_univ _⟩)]
  simp only [Partitions.Exponential.orderCount]
  rw [← sum_filter, sum_const, smul_eq_mul]
  congr 2
  ext g
  simp only [words, mem_filter, mem_univ, true_and]
  exact ⟨fun h => Finsupp.ext h, fun h v => by rw [h]; rfl⟩

/-- Count the ways to build in two ways. -/
lemma double_count {n m k : ℕ} (hk : m + k = n) (d : Fin n → ℕ) (h : ∑ v, d v = m) :
    #(withChildren d) * m.factorial = #(words m d) * (n-1).descFactorial m := by
  let S : Finset (List (Fin n × Fin n)) :=
    {s ∈ buildings (Fin n) m | ∀ v, (s.map Prod.fst).count v = d v}
  have one : #S = #(withChildren d) * m.factorial := by
    rw [card_eq_sum_card_fiberwise (f := built) (t := withChildren d), sum_const_nat]
    · intro q hq
      obtain ⟨-, hq, hd⟩ := mem_filter.mp hq
      rw [← card_orders m q hq (by
        have := sum_children q
        simp only [hd, h] at this
        omega)]
      congr 1
      ext s
      simp only [S, mem_filter]
      refine ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, fun v => ?_⟩, a.2⟩⟩
      rw [← (built_facts (mem_buildings.mp a.1).1).2.2, a.2, hd]
    · intro s hs
      obtain ⟨hs, hd⟩ := mem_filter.mp hs
      have := built_facts (mem_buildings.mp hs).1
      exact mem_filter.mpr ⟨mem_univ _, this.1, fun v => by rw [this.2.2, hd]⟩
  have count : ∀ (g : Fin m → Fin n) v, (List.ofFn g).count v = sizes g v := fun g v => by
    rw [List.count_ofFn]
    exact (Fintype.card_subtype _).symm
  have two : #S = #(words m d) * (n-1).descFactorial m := by
    rw [card_eq_sum_card_fiberwise (f := fun s => s.map Prod.fst) (t := (words m d).image List.ofFn),
      sum_image fun _ _ _ _ h => List.ofFn_injective h, sum_const_nat]
    · intro g hg
      have := card_withParents (List.ofFn g)
      rw [Fintype.card_fin, List.length_ofFn] at this
      rw [← this]
      congr 1
      ext s
      simp only [S, mem_filter, mem_buildings, mem_withParents]
      refine ⟨fun a => ⟨a.1.1.1, a.2⟩, fun a => ⟨⟨⟨a.1, ?_⟩, fun v => ?_⟩, a.2⟩⟩
      · simpa using congrArg List.length a.2
      · rw [a.2, count]; exact (mem_filter.mp hg).2 v
    · intro s hs
      obtain ⟨hs, hd⟩ := mem_filter.mp hs
      have len := (mem_buildings.mp hs).2
      subst len
      refine mem_image.mpr ⟨fun i => (s.get i).1, mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩, ?_⟩
      · rw [← count, ← hd]
        congr 1
        exact List.ext_getElem (by simp) (by simp)
      · exact List.ext_getElem (by simp) (by simp)
  rw [← one, two]

/-- Step 3. -/
theorem step3 {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (d : Fin n → ℕ) (h : ∑ v, d v = n-k) :
    (#(withChildren d) * (n-k).factorial : ℚ) =
      (n-k).factorial / (∏ v, (d v).factorial : ℕ) * ((n-1).factorial / (k-1).factorial) := by
  have h1 := double_count (k := k) (by omega) d h
  have h2 := card_words d h
  have h3 := Nat.factorial_mul_descFactorial (show n-k ≤ n-1 by omega)
  rw [show n-1-(n-k) = k-1 by omega] at h3
  have z1 : ((∏ v, (d v).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (prod_ne_zero_iff.mpr fun v _ => Nat.factorial_ne_zero _)
  have z2 : ((k-1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show (#(withChildren d) * (n-k).factorial : ℚ) = #(words (n-k) d) * (n-1).descFactorial (n-k)
    by exact_mod_cast h1, ← h2, ← h3]
  push_cast at z1 ⊢
  field_simp

/-! ### Step 1: one solution -/
section Solution
open PowerSeries
variable {R : Type*} [CommRing R]

/-- `f` has the constant coefficient `0`, and `f = X φ(f)`. -/
def Sol (φ f : R⟦X⟧) : Prop := constantCoeff f = 0 ∧ f = X * φ.subst f

/-- The coefficients of `φ(f)` below `X^m` depend only on those of `f` below `X^m`. -/
lemma depends {φ f g : R⟦X⟧} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) {m : ℕ}
    (h : X^m ∣ f - g) : X^m ∣ φ.subst f - φ.subst g := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [map_sub, sub_eq_zero, Partitions.Substitution.finiteCoeff hf,
    Partitions.Substitution.finiteCoeff hg]
  refine sum_congr rfl fun d _ => ?_
  have := X_pow_dvd_iff.mp (h.trans (sub_dvd_pow_sub_pow f g d)) j hj
  rw [map_sub, sub_eq_zero] at this
  rw [this]

lemma unique_solution {φ f g : R⟦X⟧} (hf : Sol φ f) (hg : Sol φ g) : f = g := by
  have key : ∀ m : ℕ, X^m ∣ f - g := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hf.2, hg.2, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left X (depends hf.1 hg.1 ih)
  ext n
  have := X_pow_dvd_iff.mp (key (n+1)) n (by omega)
  rwa [map_sub, sub_eq_zero] at this

/-- The coefficients are determined one after the other. -/
def approx (φ : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 0
  | m+1 => X * φ.subst (approx φ m)

/-- Step 1. -/
theorem step1 (φ : R⟦X⟧) : ∃! f, Sol φ f := by
  have z : ∀ m, constantCoeff (approx φ m) = 0 := fun m => by cases m <;> simp [approx]
  have near : ∀ m, X^m ∣ approx φ (m+1) - approx φ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      change X^(m+1) ∣ X * φ.subst (approx φ (m+1)) - X * φ.subst (approx φ m)
      rw [← mul_sub, pow_succ']
      exact mul_dvd_mul_left X (depends (z (m+1)) (z m) ih)
  have stable : ∀ d j, coeff j (approx φ (j+1+d)) = coeff j (approx φ (j+1)) := by
    intro d j
    induction d with
    | zero => rw [Nat.add_zero]
    | succ d ih =>
      have := X_pow_dvd_iff.mp (near (j+1+d)) j (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [← ih, ← this]; rfl
  let f : R⟦X⟧ := PowerSeries.mk fun j => coeff j (approx φ (j+1))
  have limit : ∀ m, X^m ∣ f - approx φ m := by
    intro m
    rw [X_pow_dvd_iff]
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ m by omega)
    rw [map_sub, sub_eq_zero, coeff_mk, stable]
  have hf : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply, z]
  have sol : f = X * φ.subst f := by
    ext n
    have h1 := X_pow_dvd_iff.mp (limit (n+1)) n (by omega)
    have h2 : X^(n+1) ∣ X * φ.subst f - X * φ.subst (approx φ n) := by
      rw [← mul_sub, pow_succ']
      exact mul_dvd_mul_left X (depends hf (z n) (limit n))
    have h2 := X_pow_dvd_iff.mp h2 n (by omega)
    rw [map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2, approx]
  exact ⟨f, ⟨hf, sol⟩, fun g hg => unique_solution hg ⟨hf, sol⟩⟩
end Solution

/-! ### Step 2: trees and forests with weights -/
section Weights
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {R : Type*} [CommRing R] (φ : ℕ → R)

/-- The weight of a forest: a vertex with `d` children contributes `φ_d`. -/
def weight (q : V → Option V) : R := ∏ v, φ (children q v)

/-- The sum of the weights of the forests with `k` trees on the vertices `V`. -/
def forestSum (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) : R :=
  ∑ q : V → Option V with IsForest q ∧ trees q = k, weight φ q

/-- The same forest with other names of the vertices. -/
def rename (e : V ≃ W) (q : V → Option V) : W → Option W := fun w => (q (e.symm w)).map e

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma rename_symm (e : V ≃ W) (q : V → Option V) : rename e.symm (rename e q) = q := by
  funext v
  simp [rename, Function.comp_def]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma rename_none (e : V ≃ W) (q : V → Option V) (u : W) :
    rename e q u = none ↔ q (e.symm u) = none := by simp [rename]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma rename_some (e : V ≃ W) (q : V → Option V) (u w : W) :
    rename e q u = some w ↔ q (e.symm u) = some (e.symm w) := by
  rw [rename, Option.map_eq_some_iff]
  exact ⟨fun ⟨a, h, e⟩ => by rw [h, ← e, Equiv.symm_apply_apply], fun h => ⟨_, h, by simp⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma forest_rename (e : V ≃ W) {q : V → Option V} (h : IsForest q) : IsForest (rename e q) :=
  fun v t => h (e.symm v) (TransGen.lift (p := fun u w => q u = some w) e.symm
    (fun a b r => (rename_some e q a b).mp r) _ _ t)

omit [DecidableEq V] [DecidableEq W] in
lemma trees_rename (e : V ≃ W) (q : V → Option V) : trees (rename e q) = trees q :=
  card_equiv e.symm fun u => by simp [rename_none]

lemma children_rename (e : V ≃ W) (q : V → Option V) (w : W) :
    children (rename e q) w = children q (e.symm w) :=
  card_equiv e.symm fun u => by simp [rename_some]

lemma weight_rename (e : V ≃ W) (q : V → Option V) : weight φ (rename e q) = weight φ q := by
  simp only [weight, children_rename]
  exact e.symm.prod_comp fun v => φ (children q v)

lemma forestSum_rename (e : V ≃ W) (k : ℕ) : forestSum φ V k = forestSum φ W k := by
  refine sum_bij' (fun q _ => rename e q) (fun q _ => rename e.symm q) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨-, h, t⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _, forest_rename e h, (trees_rename e q).trans t⟩
  · intro q hq
    obtain ⟨-, h, t⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _, forest_rename e.symm h, (trees_rename e.symm q).trans t⟩
  · exact fun q _ => rename_symm e q
  · exact fun q _ => rename_symm e.symm q
  · exact fun q _ => (weight_rename φ e q).symm

/-! A root together with a set of trees is a tree. -/

/-- Hang the trees of a forest below a new root, which is called `none`. -/
def hang (q : W → Option W) : Option W → Option (Option W)
  | none => none
  | some w => some (q w)

omit [Fintype W] [DecidableEq W] in
lemma forest_hang {q : W → Option W} : IsForest (hang q) ↔ IsForest q := by
  refine ⟨fun h v t => h (some v) (TransGen.lift
    (p := fun u w => hang q u = some w) some (fun a b r => congrArg some r) _ _ t),
    fun h v t => ?_⟩
  cases v with
  | none =>
    obtain ⟨w, e, -⟩ := TransGen.head'_iff.mp t
    cases e
  | some v =>
    have key : ∀ y, TransGen (fun u w => hang q u = some w) (some v) y →
        ∀ w, y = some w → TransGen (fun u w => q u = some w) v w := by
      intro y t
      induction t with
      | single e => rintro w rfl; exact .single (Option.some.inj e)
      | @tail y z _ e ih =>
        rintro w rfl
        cases y with
        | none => cases e
        | some y => exact (ih y rfl).tail (Option.some.inj e)
    exact h v (key _ t v rfl)

omit [DecidableEq W] in
lemma trees_hang (q : W → Option W) : trees (hang q) = 1 := by
  rw [trees, card_eq_one]
  refine ⟨none, ?_⟩
  ext u
  rw [mem_filter, mem_singleton]
  cases u <;> simp [hang]

lemma weight_hang (q : W → Option W) : weight φ (hang q) = φ (trees q) * weight φ q := by
  have h1 : children (hang q) none = trees q := by
    refine (card_bij (fun u _ => some u) ?_ (fun _ _ _ _ h => Option.some.inj h) ?_).symm
    · exact fun u hu => mem_filter.mpr ⟨mem_univ _, congrArg some (mem_filter.mp hu).2⟩
    · intro u hu
      cases u with
      | none => cases (mem_filter.mp hu).2
      | some u => exact ⟨u, mem_filter.mpr ⟨mem_univ _, Option.some.inj (mem_filter.mp hu).2⟩, rfl⟩
  have h2 : ∀ v, children (hang q) (some v) = children q v := fun v => by
    refine (card_bij (fun u _ => some u) ?_ (fun _ _ _ _ h => Option.some.inj h) ?_).symm
    · exact fun u hu => mem_filter.mpr ⟨mem_univ _, congrArg some (mem_filter.mp hu).2⟩
    · intro u hu
      cases u with
      | none => cases (mem_filter.mp hu).2
      | some u => exact ⟨u, mem_filter.mpr ⟨mem_univ _, Option.some.inj (mem_filter.mp hu).2⟩, rfl⟩
  rw [weight, Fintype.prod_option, h1]
  simp only [h2, weight]

/-- Choose the root of a tree on `n+1` vertices. The rest is a forest on `n` vertices. -/
lemma tree_succ (n : ℕ) : forestSum φ (Fin (n+1)) 1 =
    (n+1 : ℕ) * ∑ q : Fin n → Option (Fin n) with IsForest q, φ (trees q) * weight φ q := by
  have root : ∀ r : Fin (n+1), ∑ q : Fin (n+1) → Option (Fin (n+1)) with
      (IsForest q ∧ trees q = 1) ∧ q r = none, weight φ q =
        ∑ q : Fin n → Option (Fin n) with IsForest q, φ (trees q) * weight φ q := by
    intro r
    let e := finSuccEquiv' r
    have er : e r = none := finSuccEquiv'_at r
    refine (sum_bij (fun q _ => rename e.symm (hang q)) ?_ ?_ ?_ ?_).symm
    · intro q hq
      refine mem_filter.mpr ⟨mem_univ _, ⟨forest_rename _ (forest_hang.mpr (mem_filter.mp hq).2),
        by rw [trees_rename, trees_hang]⟩, (rename_none _ _ _).mpr ?_⟩
      rw [Equiv.symm_symm, er]; rfl
    · intro q _ q' _ h
      have h := congrArg (rename e) h
      rw [show ∀ p, rename e (rename e.symm p) = p from rename_symm e.symm] at h
      rw [show ∀ p, rename e (rename e.symm p) = p from rename_symm e.symm] at h
      exact funext fun w => Option.some.inj (congrFun h (some w))
    · intro p hp
      obtain ⟨-, ⟨f, t⟩, hr⟩ := mem_filter.mp hp
      have ex : ∀ w, ∃ o, rename e p (some w) = some o := fun w => by
        refine Option.ne_none_iff_exists'.mp fun h => ?_
        obtain ⟨s, hs⟩ := card_eq_one.mp t
        have h1 : r ∈ ({u | p u = none} : Finset _) := by simp [hr]
        have h2 : e.symm (some w) ∈ ({u | p u = none} : Finset _) :=
          mem_filter.mpr ⟨mem_univ _, (rename_none _ _ _).mp h⟩
        rw [hs, mem_singleton] at h1 h2
        have := congrArg e (h2.trans h1.symm)
        rw [er, Equiv.apply_symm_apply] at this
        cases this
      choose q hq using ex
      have eq : rename e p = hang q := by
        funext w
        cases w with
        | none => exact (rename_none _ _ _).mpr (by rw [← er, Equiv.symm_apply_apply, hr])
        | some w => exact hq w
      refine ⟨q, mem_filter.mpr ⟨mem_univ _, forest_hang.mp (eq ▸ forest_rename e f)⟩, ?_⟩
      rw [← eq, rename_symm]
    · exact fun q _ => by rw [weight_rename, weight_hang]
  have total : forestSum φ (Fin (n+1)) 1 = ∑ r : Fin (n+1),
      ∑ q : Fin (n+1) → Option (Fin (n+1)) with (IsForest q ∧ trees q = 1) ∧ q r = none,
        weight φ q := by
    have sep : ∀ r : Fin (n+1), ∑ q : Fin (n+1) → Option (Fin (n+1)) with
        (IsForest q ∧ trees q = 1) ∧ q r = none, weight φ q =
          ∑ q : Fin (n+1) → Option (Fin (n+1)) with IsForest q ∧ trees q = 1,
            if q r = none then weight φ q else 0 := fun r => by rw [← filter_filter, sum_filter]
    rw [sum_congr rfl fun r _ => sep r, sum_comm, forestSum]
    refine sum_congr rfl fun q hq => ?_
    rw [← sum_filter, sum_const, show #{r | q r = none} = 1 from (mem_filter.mp hq).2.2, one_smul]
  rw [total, sum_congr rfl fun r _ => root r, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-! A forest with `k` trees is a set of `k` trees. First the trees are numbered. -/

/-- The trees of the forest `q` are numbered by `0, …, k-1`, and `f v` is the number of the tree
that contains `v`. -/
def Numbering {k : ℕ} (f : V → Fin k) (q : V → Option V) : Prop :=
  IsForest q ∧ (∀ u w, q u = some w → f u = f w) ∧ ∀ i, ∃! r, q r = none ∧ f r = i

/-- The `k` trees of a forest can be numbered in `k!` ways. -/
lemma card_numberings (k : ℕ) (q : V → Option V) : #{f : V → Fin k | Numbering f q} =
    if IsForest q ∧ trees q = k then k.factorial else 0 := by
  by_cases h : IsForest q
  swap
  · rw [ite_eq_right fun a => h a.1, card_eq_zero, filter_eq_empty_iff]
    exact fun f _ a => h a.1
  obtain ⟨rt, h1, h2⟩ := exists_root h
  let Root := {r // q r = none}
  have cR : Fintype.card Root = trees q := Fintype.card_subtype _
  have cE : Fintype.card (Root ≃ Fin k) = if IsForest q ∧ trees q = k then k.factorial else 0 := by
    split_ifs with a
    · rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (cR.trans a.2)), cR, a.2]
    · refine Fintype.card_eq_zero_iff.mpr ⟨fun e => a ⟨h, ?_⟩⟩
      rw [← cR, Fintype.card_congr e, Fintype.card_fin]
  have stay : ∀ r, q r = none → rt r = r := fun r hr => (h2 r r hr .refl).symm
  rw [← cE, ← card_univ]
  symm
  refine card_bij (fun e _ v => e ⟨rt v, (h1 v).1⟩) ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _, h, fun u w a => ?_, fun i => ⟨(e.symm i).1, ⟨(e.symm i).2, ?_⟩,
      ?_⟩⟩
    · have : rt w = rt u := h2 u _ (h1 w).1 (.head a (h1 w).2)
      simp only [this]
    · simp only [stay _ (e.symm i).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    · rintro r ⟨hr, rfl⟩
      simp only [stay r hr, Equiv.symm_apply_apply]
  · intro e _ e' _ eq
    ext ⟨r, hr⟩
    have := congrFun eq r
    simp only [stay r hr] at this
    rw [this]
  · intro f hf
    obtain ⟨-, -, a, b⟩ := mem_filter.mp hf
    let e : Root → Fin k := fun r => f r.1
    have be : Function.Bijective e := by
      refine ⟨fun r r' eq => Subtype.ext ((b (f r.1)).unique ⟨r.2, rfl⟩ ⟨r'.2, eq.symm⟩), fun i => ?_⟩
      obtain ⟨r, ⟨hr, e⟩, -⟩ := b i
      exact ⟨⟨r, hr⟩, e⟩
    refine ⟨Equiv.ofBijective e be, mem_univ _, funext fun v => ?_⟩
    change f (rt v) = f v
    have := (h1 v).2
    generalize rt v = r at this
    induction this with
    | refl => rfl
    | tail _ s ih => rw [← ih]; exact (a _ _ s).symm

/-- Put the trees on the parts `f = i` together. -/
def join {k : ℕ} (f : V → Fin k) (x : ∀ i, Fiber f i → Option (Fiber f i)) : V → Option V :=
  fun v => (x (f v) ⟨v, rfl⟩).map Subtype.val

section Join
variable {k : ℕ} {f : V → Fin k} (x : ∀ i, Fiber f i → Option (Fiber f i))

omit [Fintype V] [DecidableEq V] in
lemma join_some {i : Fin k} (u : Fiber f i) (w : V) :
    join f x u.1 = some w ↔ ∃ w', x i u = some w' ∧ w'.1 = w := by
  obtain ⟨u, rfl⟩ := u
  simp only [join, Option.map_eq_some_iff]

omit [Fintype V] [DecidableEq V] in
lemma join_none {i : Fin k} (u : Fiber f i) : join f x u.1 = none ↔ x i u = none := by
  obtain ⟨u, rfl⟩ := u
  simp only [join, Option.map_eq_none_iff]

omit [DecidableEq V] in
lemma numbering_join : Numbering f (join f x) ↔ ∀ i, IsForest (x i) ∧ trees (x i) = 1 := by
  have roots : ∀ i, (∃! r, join f x r = none ∧ f r = i) ↔ trees (x i) = 1 := fun i => by
    rw [trees, ← Fintype.existsUnique_iff_card_one]
    constructor
    · rintro ⟨r, ⟨a, b⟩, c⟩
      exact ⟨⟨r, b⟩, (join_none x ⟨r, b⟩).mp a, fun s hs =>
        Subtype.ext (c s.1 ⟨(join_none x s).mpr hs, s.2⟩)⟩
    · rintro ⟨r, a, c⟩
      exact ⟨r.1, ⟨(join_none x r).mpr a, r.2⟩, fun s hs =>
        congrArg Subtype.val (c ⟨s, hs.2⟩ ((join_none x ⟨s, hs.2⟩).mp hs.1))⟩
  constructor
  · rintro ⟨h, -, r⟩ i
    refine ⟨fun v t => h v.1 (TransGen.lift
      (p := fun u w => join f x u = some w) Subtype.val (fun a b r => ?_) _ _ t), (roots i).mp (r i)⟩
    exact (join_some x a b.1).mpr ⟨b, r, rfl⟩
  · intro h
    refine ⟨fun v t => ?_, fun u w e => ?_, fun i => (roots i).mpr (h i).2⟩
    · have key : ∀ w, TransGen (fun u w => join f x u = some w) v w →
          ∃ hw : f w = f v, TransGen (fun a b => x (f v) a = some b) ⟨v, rfl⟩ ⟨w, hw⟩ := by
        intro w t
        induction t with
        | single e =>
          obtain ⟨w', e', rfl⟩ := (join_some x ⟨v, rfl⟩ _).mp e
          exact ⟨w'.2, .single e'⟩
        | tail _ e ih =>
          obtain ⟨hw, t⟩ := ih
          obtain ⟨w', e', rfl⟩ := (join_some x ⟨_, hw⟩ _).mp e
          exact ⟨w'.2, t.tail e'⟩
      obtain ⟨_, t⟩ := key v t
      exact (h (f v)).1 _ t
    · obtain ⟨w', -, rfl⟩ := (join_some x ⟨u, rfl⟩ _).mp e
      exact w'.2.symm

lemma weight_join : weight φ (join f x) = ∏ i, weight φ (x i) := by
  rw [weight, ← (Equiv.sigmaFiberEquiv f).prod_comp, Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => prod_congr rfl fun v _ => congrArg φ ?_
  refine (card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_).symm
  · exact fun u hu => mem_filter.mpr ⟨mem_univ _,
      (join_some x u _).mpr ⟨v, (mem_filter.mp hu).2, rfl⟩⟩
  · intro u hu
    obtain ⟨w', e, h⟩ := (join_some x ⟨u, rfl⟩ _).mp (mem_filter.mp hu).2
    have fu : f u = i := by rw [← w'.2, h]; exact v.2
    refine ⟨⟨u, fu⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    obtain ⟨w', e, h⟩ := (join_some x ⟨u, fu⟩ _).mp (mem_filter.mp hu).2
    rw [e]
    exact congrArg some (Subtype.ext h)
end Join

/-- The sum over all forests whose trees are numbered by `f` is a product. -/
lemma sum_numbering {n k : ℕ} (f : Fin n → Fin k) :
    ∏ i, forestSum φ (Fin (sizes f i)) 1 = ∑ q with Numbering f q, weight φ q := by
  have one : ∀ i, forestSum φ (Fin (sizes f i)) 1 = forestSum φ (Fiber f i) 1 := fun i =>
    (forestSum_rename φ (Fintype.equivFinOfCardEq (by
      simp only [sizes, Finsupp.equivFunOnFinite_symm_apply_apply])) 1).symm
  rw [prod_congr rfl fun i _ => one i]
  simp only [forestSum]
  rw [prod_univ_sum]
  refine sum_bij (fun x _ => join f x) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (numbering_join x).mpr fun i =>
      (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).2⟩
  · intro x _ y _ h
    funext i ⟨u, hu⟩
    subst hu
    exact Option.map_injective Subtype.val_injective (congrFun h u)
  · intro q hq
    have hq := (mem_filter.mp hq).2
    have ex : ∀ i (u : Fiber f i), ∃ o : Option (Fiber f i), o.map Subtype.val = q u.1 := by
      intro i u
      cases e : q u.1 with
      | none => exact ⟨none, rfl⟩
      | some w => exact ⟨some ⟨w, by rw [← hq.2.1 _ _ e]; exact u.2⟩, rfl⟩
    choose x hx using ex
    have eq : join f x = q := funext fun v => hx _ _
    exact ⟨x, Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,
      (numbering_join x).mp (eq ▸ hq) i⟩, eq⟩
  · exact fun x _ => (weight_join φ x).symm

open PowerSeries
variable [Algebra ℚ R]

/-- The series `t = ∑ t_n X^n/n!`, where `t_n` is the sum of the weights of the trees on `n`
vertices. -/
def treeSeries : R⟦X⟧ := egf fun n => forestSum φ (Fin n) 1

/-- `t^k/k!` belongs to the forests with `k` trees. The numbered parts are counted by the
certificate of comb.partitions.exponential. -/
lemma power_treeSeries (n k : ℕ) : (n.factorial : R) * coeff n (treeSeries φ ^ k) =
    k.factorial * forestSum φ (Fin n) k := by
  rw [treeSeries, Partitions.Exponential.ordered]
  simp only [Partitions.Exponential.weight, sum_numbering]
  rw [sum_congr rfl fun f _ => sum_filter (Numbering f) (weight φ), sum_comm, forestSum, sum_filter, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, sum_const, card_numberings, nsmul_eq_mul]
  split_ifs <;> simp

lemma factorial_unit (n : ℕ) : IsUnit (n.factorial : R) := .of_mul_eq_one _ (cancelFact n)

/-- `φ_d`, so that `φ = ∑ φ_d X^d/d!`. -/
def scaled (ψ : R⟦X⟧) (d : ℕ) : R := d.factorial * coeff d ψ

/-- `t = X φ(t)`. -/
lemma treeSeries_solution (ψ : R⟦X⟧) : Sol ψ (treeSeries (scaled ψ)) := by
  have z : constantCoeff (treeSeries (scaled ψ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, treeSeries, egf, coeff_mk, forestSum, sum_eq_zero,
      zero_mul]
    intro q hq
    have := (mem_filter.mp hq).2.2
    simp [trees] at this
  refine ⟨z, ?_⟩
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, z]
  | succ n =>
    apply (factorial_unit (R := R) (n+1)).mul_left_cancel
    have h1 := power_treeSeries (scaled ψ) (n+1) 1
    rw [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, tree_succ] at h1
    rw [h1, coeff_succ_X_mul, Partitions.Substitution.finiteCoeff z, Nat.factorial_succ,
      Nat.cast_mul, mul_assoc]
    congr 1
    rw [← sum_fiberwise_of_maps_to (g := trees) (t := range (n+1)) (fun q _ => by
      have := sum_children q
      rw [Fintype.card_fin] at this
      exact mem_range.mpr (by omega)) (fun q => scaled ψ (trees q) * weight (scaled ψ) q), mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_left_comm, power_treeSeries, forestSum, mul_sum, mul_sum, filter_filter]
    refine sum_congr rfl fun q hq => ?_
    rw [(mem_filter.mp hq).2.2, scaled]
    ring

/-- Step 2: `n!/k! [X^n] f^k` is the sum of the weights of the forests with `k` trees. -/
theorem step2 {ψ f : R⟦X⟧} (hf : Sol ψ f) (n k : ℕ) :
    (n.factorial : R) * coeff n (f^k) = k.factorial * forestSum (scaled ψ) (Fin n) k := by
  rw [unique_solution hf (treeSeries_solution ψ), power_treeSeries]
end Weights

/-! ### Step 4: the formula -/
section Formula
open PowerSeries
variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- The forests with `k` trees, sorted by the numbers of children. -/
lemma forestSum_eq {n k : ℕ} (hn : k ≤ n) (ψ : R⟦X⟧) :
    forestSum (scaled ψ) (Fin n) k = (n-1).descFactorial (n-k) * coeff (n-k) (ψ^n) := by
  have power : ψ^n = ∏ _v : Fin n, ψ := by simp
  rw [power, coeff_prod, mul_sum, forestSum]
  have maps : ∀ q ∈ ({q | IsForest q ∧ trees q = k} : Finset (Fin n → Option (Fin n))),
      (Finsupp.equivFunOnFinite.symm (children q) : Fin n →₀ ℕ) ∈ finsuppAntidiag univ (n-k) := by
    intro q hq
    have h1 := sum_children q
    rw [(mem_filter.mp hq).2.2, Fintype.card_fin] at h1
    refine mem_finsuppAntidiag.mpr ⟨?_, subset_univ _⟩
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    omega
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun d hd => ?_
  have hd : ∑ v, d v = n-k := (mem_finsuppAntidiag.mp hd).1
  have set : ({q ∈ ({q | IsForest q ∧ trees q = k} : Finset (Fin n → Option (Fin n))) |
      Finsupp.equivFunOnFinite.symm (children q) = d} : Finset _) = withChildren d := by
    ext q
    simp only [withChildren, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, -⟩, rfl⟩
      exact ⟨a, fun v => rfl⟩
    · rintro ⟨a, b⟩
      refine ⟨⟨a, ?_⟩, Finsupp.ext b⟩
      have := sum_children q
      simp only [b, Fintype.card_fin] at this
      omega
  have count : #(withChildren d) * ∏ v, (d v).factorial = (n-1).descFactorial (n-k) := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n-k)) ?_
    rw [mul_right_comm, double_count (k := k) (by omega) d hd, mul_right_comm, card_words d hd,
      mul_comm]
  rw [set, sum_congr rfl (g := fun _ => ∏ v, scaled ψ (d v)), sum_const, nsmul_eq_mul, ← count]
  · simp only [scaled, prod_mul_distrib]
    push_cast; ring
  · intro q hq
    exact prod_congr rfl fun v _ => by rw [(mem_filter.mp hq).2.2 v]

/-- comb.partitions.lagrange.proof-by-labelled-trees. There is exactly one `f` with constant
coefficient `0` and `f = X φ(f)`, its powers have the coefficients of the formula, and it is the
inverse of `X/φ` under substitution: there is exactly one series `g` with `g φ = X`, its constant
coefficient is `0`, and both `g(f) = X` and `f(g) = X`. -/
theorem lagrange (φ : R⟦X⟧) (unit : IsUnit (constantCoeff φ)) :
    (∃! f, Sol φ f) ∧ (∀ f, Sol φ f → ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      coeff n (f^k) = algebraMap ℚ R ((k : ℚ)/n) * coeff (n-k) (φ^n)) ∧
    (∃! g : R⟦X⟧, g * φ = X) ∧ ∀ f, Sol φ f → ∀ g : R⟦X⟧, g * φ = X →
      constantCoeff g = 0 ∧ g.subst f = X ∧ f.subst g = X := by
  have unitφ : IsUnit φ := isUnit_iff_constantCoeff.mpr unit
  refine ⟨step1 φ, fun f hf n k hk hn => ?_, ?_, fun f hf g hg => ?_⟩
  · apply (factorial_unit (R := R) n).mul_left_cancel
    rw [step2 hf, forestSum_eq hn, ← mul_assoc, ← mul_assoc]
    congr 1
    have h := Nat.factorial_mul_descFactorial (show n-k ≤ n-1 by omega)
    rw [show n-1-(n-k) = k-1 by omega] at h
    have h1 : (k.factorial : ℚ) * (n-1).descFactorial (n-k) = n.factorial * (k/n) := by
      have e : k.factorial * (n-1).descFactorial (n-k) * n = n.factorial * k := by
        rw [← Nat.mul_factorial_pred (show k ≠ 0 by omega),
          ← Nat.mul_factorial_pred (show n ≠ 0 by omega), ← h]
        ring
      have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      exact_mod_cast e
    have := congrArg (algebraMap ℚ R) h1
    simpa only [map_mul, map_natCast] using this
  · obtain ⟨u, rfl⟩ := unitφ
    exact ⟨X * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧), u.inv_mul_cancel_right X, fun g hg => u.eq_mul_inv_iff_mul_eq.mpr hg⟩
  · have hz : constantCoeff g = 0 := by
      apply unit.mul_right_cancel
      rw [← map_mul, hg, constantCoeff_X, zero_mul]
    have hs := HasSubst.of_constantCoeff_zero' hf.1
    have t := congrArg (PowerSeries.subst f) hg
    rw [subst_mul hs, subst_X hs] at t
    have u : IsUnit (PowerSeries.subst f φ) := by
      rw [← coe_substAlgHom hs]
      exact unitφ.map _
    have e : g.subst f = X := u.mul_right_cancel (t.trans hf.2)
    exact ⟨hz, e, ((Partitions.Substitution.inverse hz).2 f hf.1 e).1⟩
end Formula
end
end Arche.Lessons.LatticePaths.LagrangeTrees
