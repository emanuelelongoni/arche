import Mathlib

namespace Arche.Lessons.Astra.ClaimsSameEverywhere1.Sorting
set_option autoImplicit false

structure Gate (n : ℕ) where
  i : Fin n
  j : Fin n
  lt : i < j

abbrev Net (n : ℕ) := List (Gate n)

variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]

def step (g : Gate n) (x : Fin n → α) (k : Fin n) : α :=
  if k = g.i then min (x g.i) (x g.j)
  else if k = g.j then max (x g.i) (x g.j)
  else x k

def run : Net n → (Fin n → α) → Fin n → α
  | [], x => x
  | g :: N, x => run N (step g x)

lemma step_map (g : Gate n) (f : α → β) (hf : Monotone f) (x : Fin n → α) :
    step g (f ∘ x) = f ∘ step g x := by
  funext k
  unfold step
  simp only [Function.comp_apply]
  split_ifs <;> simp [hf.map_min,hf.map_max]

theorem gate (N : Net n) (f : α → β) (hf : Monotone f) (x : Fin n → α) :
    run N (f ∘ x) = f ∘ run N x := by
  induction N generalizing x with
  | nil => rfl
  | cons g N ih => rw [run,step_map g f hf,ih,run]

/-- At each step even equal entries are accounted for. -/
def route (g : Gate n) (x : Fin n → α) : Equiv.Perm (Fin n) :=
  if x g.i ≤ x g.j then Equiv.refl _ else Equiv.swap g.i g.j

lemma step_route (g : Gate n) (x : Fin n → α) : step g x = x ∘ route g x := by
  funext k
  unfold step route
  have ne := g.lt.ne
  by_cases h : x g.i ≤ x g.j
  · simp [h]
    split_ifs <;> grind
  · have h' := (not_le.mp h).le
    by_cases a : k = g.i
    · simp [h,a,min_eq_right h']
    by_cases b : k = g.j
    · simp [h,b,ne.symm,max_eq_left h']
    simp [h,a,b,Equiv.swap_apply_of_ne_of_ne a b]

lemma permutation (N : Net n) (x : Fin n → α) :
    ∃ p : Equiv.Perm (Fin n), run N x = x ∘ p := by
  induction N generalizing x with
  | nil => exact ⟨Equiv.refl _,rfl⟩
  | cons g N ih =>
    obtain ⟨p,hp⟩ := ih (step g x)
    refine ⟨p.trans (route g x),?_⟩
    rw [run,hp,step_route]
    rfl

def Sorts (N : Net n) (α : Type*) [LinearOrder α] :=
  ∀ x : Fin n → α, Monotone (run N x) ∧ ∃ p : Equiv.Perm (Fin n), run N x = x ∘ p

theorem zero_one (N : Net n) (h : ∀ x : Fin n → Fin 2, Monotone (run N x))
    (α : Type*) [LinearOrder α] : Sorts N α := by
  intro x
  refine ⟨?_,permutation N x⟩
  intro i j hij
  by_contra bad
  let f (z : α) : Fin 2 := if run N x i ≤ z then 1 else 0
  have hf : Monotone f := by
    intro a b hab
    unfold f
    split_ifs <;> first | exact le_rfl | decide | order
  have hh := h (f ∘ x) hij
  rw [gate N f hf] at hh
  simp [f,bad] at hh

end Arche.Lessons.Astra.ClaimsSameEverywhere1.Sorting

namespace Arche.Lessons.Astra.ClaimsSameEverywhere1.Sorting
set_option autoImplicit false
variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- One bit per gate records which permutation was used. -/
def history : (N : Net n) → (Fin n → α) → Fin N.length → Bool
  | [], _ => Fin.elim0
  | g :: N, x => Fin.cons (decide (x g.i ≤ x g.j)) (history N (step g x))

lemma reversible (N : Net n) {x y : Fin n → α}
    (h : history N x = history N y) (r : run N x = run N y) : x = y := by
  induction N generalizing x y with
  | nil => exact r
  | cons g N ih =>
    have head : decide (x g.i ≤ x g.j) = decide (y g.i ≤ y g.j) := congrFun h 0
    have tail : history N (step g x) = history N (step g y) := by
      funext i
      simpa only [history,Fin.cons_succ] using congrFun h i.succ
    have eq : route g x = route g y := by
      have e : x g.i ≤ x g.j ↔ y g.i ≤ y g.j := by simpa using head
      simp only [route,e]
    have hs := ih tail r
    rw [step_route,step_route,eq] at hs
    exact (route g y).surjective.injective_comp_right hs

lemma count_bound (N : Net n) (h : Sorts N ℝ) : n.factorial ≤ 2 ^ N.length := by
  let cast (i : Fin n) : ℝ := i.val
  have hc : StrictMono cast := fun _ _ h => by unfold cast; exact_mod_cast (Fin.lt_def.mp h)
  have out (p : Equiv.Perm (Fin n)) : run N (cast ∘ p) = cast := by
    obtain ⟨hm,q,hq⟩ := h (cast ∘ p)
    rw [hq] at hm ⊢
    have hs : StrictMono (p ∘ q) := by
      intro i j hij
      exact lt_of_le_of_ne (hc.le_iff_le.mp (hm hij.le))
        ((p.injective.comp q.injective).ne hij.ne)
    rw [Function.comp_assoc,hs.eq_id,Function.comp_id]
  have hi : Function.Injective (fun p : Equiv.Perm (Fin n) => history N (cast ∘ p)) := by
    intro p q hp
    have eq := reversible N hp ((out p).trans (out q).symm)
    exact Equiv.ext fun i => hc.injective (congrFun eq i)
  have le := Fintype.card_le_of_injective _ hi
  simpa [Fintype.card_perm,Fintype.card_fun] using le

/-- Wires are numbered starting at zero. -/
def fiveGates : Net 4 :=
  [⟨0,1,by decide⟩,⟨2,3,by decide⟩,⟨0,2,by decide⟩,⟨1,3,by decide⟩,⟨1,2,by decide⟩]

theorem five :
    (∀ N : Net 4, N.length ≤ 4 → ¬ Sorts N ℝ) ∧ Sorts fiveGates ℝ := by
  constructor
  · intro N hlen h
    have a := (count_bound N h).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
    exact (by decide : ¬ (4:ℕ).factorial ≤ 2^4) a
  · apply zero_one
    change ∀ x : Fin 4 → Fin 2, ∀ i j : Fin 4, i ≤ j → run fiveGates x i ≤ run fiveGates x j
    decide +kernel

end Arche.Lessons.Astra.ClaimsSameEverywhere1.Sorting

namespace Arche.Lessons.Astra.ClaimsSameEverywhere1.Sorting
set_option autoImplicit false
noncomputable section

variable {m n : ℕ} {α : Type*} [LinearOrder α]

def sorted (x : Fin n → α) := x ∘ Tuple.sort x

/-- Sorting conserves the number of entries at or below any threshold. -/
lemma below (x : Fin n → α) (t : α) :
    (Finset.univ.filter (fun i => sorted x i ≤ t)).card =
    (Finset.univ.filter (fun i => x i ≤ t)).card := by
  have h := Equiv.sum_comp (Tuple.sort x) (fun i => if x i ≤ t then (1:ℕ) else 0)
  simpa only [sorted,Function.comp_apply,Finset.sum_boole,Nat.cast_id] using! h

lemma sorted_mono {x y : Fin m → α} (h : ∀ i, x i ≤ y i) (j : Fin m) :
    sorted x j ≤ sorted y j := by
  let t := sorted y j
  have hx : Monotone (sorted x) := Tuple.monotone_sort x
  have hy : Monotone (sorted y) := Tuple.monotone_sort y
  have hj : j.val < (Finset.univ.filter fun i => sorted y i ≤ t).card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone hy).mpr le_rfl
  change sorted x j ≤ t
  rw [← Tuple.lt_card_le_iff_apply_le_of_monotone hx,below]
  rw [below] at hj
  exact hj.trans_le (Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi =>
    (h i).trans hi))

def rows (x : Fin m → Fin n → α) (i : Fin m) := sorted (x i)
def cols (x : Fin m → Fin n → α) (i : Fin m) (j : Fin n) := sorted (fun k => x k j) i

theorem columns (x : Fin m → Fin n → α) :
    (∀ i, Monotone (rows x i)) ∧
    (∀ j, Monotone (fun i => cols (rows x) i j)) ∧
    ∀ i, Monotone (cols (rows x) i) := by
  have h : ∀ i, Monotone (rows x i) := fun i => Tuple.monotone_sort _
  refine ⟨h,fun j => Tuple.monotone_sort (fun k => rows x k j),?_⟩
  intro i j k hjk
  exact sorted_mono (x := fun r => rows x r j) (y := fun r => rows x r k)
    (fun r => h r hjk) i

end
end Arche.Lessons.Astra.ClaimsSameEverywhere1.Sorting
