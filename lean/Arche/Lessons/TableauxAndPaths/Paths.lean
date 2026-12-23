import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

namespace Arche.Lessons.TableauxAndPaths.Paths

open Finset Equiv

/-- A directed graph with the vertices `V` and the edges `E`; several edges may have the same ends. -/
structure Graph (V E : Type*) where
  src : E → V
  tgt : E → V

variable {V E : Type*} (G : Graph V E)

/-- The list of edges `es` is a path from `a` to `b`. The empty list is a path from `a` to `a`. -/
def IsPath : V → V → List E → Prop
  | a, b, [] => a = b
  | a, b, e :: es => G.src e = a ∧ IsPath (G.tgt e) b es

/-- The vertices of the path with the edges `es` that begins at `a`. -/
def verts : V → List E → List V
  | a, [] => [a]
  | a, e :: es => a :: verts (G.tgt e) es

/-- There are no directed cycles. -/
def Acyclic : Prop := ∀ v es, IsPath G v v es → es = []

variable {G}

lemma isPath_append {a b : V} {x y : List E} :
    IsPath G a b (x ++ y) ↔ ∃ v, IsPath G a v x ∧ IsPath G v b y := by
  induction x generalizing a with
  | nil => simp [IsPath]
  | cons e x ih => simp [IsPath, ih, and_assoc]

lemma isPath_end {a b c : V} {x : List E} (h : IsPath G a b x) (h' : IsPath G a c x) :
    b = c := by
  induction x generalizing a with
  | nil => exact h.symm.trans h'
  | cons e x ih => exact ih h.2 h'.2

lemma tail {a b v : V} {x y : List E} (h : IsPath G a b (x ++ y)) (hx : IsPath G a v x) :
    IsPath G v b y := by
  obtain ⟨u, h1, h2⟩ := isPath_append.mp h
  rwa [isPath_end hx h1]

lemma mem_verts_append {a v u : V} {x y : List E} (hx : IsPath G a v x) :
    u ∈ verts G a (x ++ y) ↔ u ∈ verts G a x ∨ u ∈ verts G v y := by
  induction x generalizing a with
  | nil =>
    obtain rfl : a = v := hx
    cases y <;> simp [verts]
  | cons e x ih => simp [verts, ih hx.2, or_assoc]

lemma end_mem {a b : V} {x : List E} (h : IsPath G a b x) : b ∈ verts G a x := by
  induction x generalizing a with
  | nil => simp [verts, show a = b from h]
  | cons e x ih => exact List.mem_cons_of_mem _ (ih h.2)

lemma start_mem (a : V) (x : List E) : a ∈ verts G a x := by
  cases x <;> simp [verts]

/-- A path can be cut at each of its vertices. -/
lemma cut {a b u : V} {es : List E} (h : IsPath G a b es) (hu : u ∈ verts G a es) :
    ∃ x y, es = x ++ y ∧ IsPath G a u x ∧ IsPath G u b y := by
  induction es generalizing a with
  | nil =>
    obtain rfl : u = a := by simpa [verts] using hu
    exact ⟨[], [], rfl, rfl, h⟩
  | cons e es ih =>
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨[], e :: es, rfl, rfl, h⟩
    · obtain ⟨x, y, rfl, hx, hy⟩ := ih h.2 hu
      exact ⟨e :: x, y, rfl, ⟨h.1, hx⟩, hy⟩

/-! ### Step 1: all families -/

lemma verts_length (a : V) (es : List E) : (verts G a es).length = es.length + 1 := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => simp [verts, ih]

/-- Without directed cycles a path visits no vertex twice. -/
lemma nodup (ac : Acyclic G) {a b : V} {es : List E} (h : IsPath G a b es) :
    (verts G a es).Nodup := by
  induction es generalizing a with
  | nil => simp [verts]
  | cons e es ih =>
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih h.2⟩
    obtain ⟨x, y, -, hx, -⟩ := cut h.2 ha
    exact List.cons_ne_nil e x (ac a (e :: x) ⟨h.1, hx⟩)

/-- So there are only finitely many paths from `a` to `b`. -/
lemma finite_paths [Fintype V] [Finite E] (ac : Acyclic G) (a b : V) :
    {es | IsPath G a b es}.Finite := by
  refine (List.finite_length_lt E (Fintype.card V)).subset fun es h => ?_
  have := (nodup ac h).length_le_card
  rw [verts_length] at this
  exact this

section Sum
variable [Fintype V] [Finite E] (ac : Acyclic G)

/-- The finite set of the paths from `a` to `b`. -/
noncomputable def paths (a b : V) : Finset (List E) := (finite_paths ac a b).toFinset

lemma mem_paths {a b : V} {es : List E} : es ∈ paths ac a b ↔ IsPath G a b es := by
  simp [paths]
end Sum

variable {R : Type*} [CommRing R] (w : E → R)

/-- The weight of a path is the product of the weights of its edges. -/
def weight (es : List E) : R := (es.map w).prod

lemma weight_append (x y : List E) : weight w (x ++ y) = weight w x * weight w y := by
  simp [weight]

variable {k : ℕ} (a b : Fin k → V)

/-- The determinant is the signed sum over all families, also those with common vertices. -/
lemma expand [Fintype V] [Finite E] (ac : Acyclic G) :
    (Matrix.of fun i j => ∑ p ∈ paths ac (a i) (b j), weight w p).det =
      ∑ σ : Perm (Fin k), (Perm.sign σ : ℤ) *
        ∑ p ∈ Fintype.piFinset fun i => paths ac (a i) (b (σ i)), ∏ i, weight w (p i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, prod_univ_sum]

/-! ### Step 2: families that meet cancel -/

variable (G) in
/-- No two paths of the family have a common vertex. -/
def Apart (p : Fin k → List E) : Prop :=
  ∀ i j, i ≠ j → List.Disjoint (verts G (a i) (p i)) (verts G (a j) (p j))

variable (G) in
/-- `i` is the smallest index such that `p i` meets another path, `v` is the first vertex on
`p i` that lies on another path, `j` is the smallest index different from `i` such that `p j`
contains `v`; the paths are `p i = x ++ y` and `p j = x' ++ y'`, cut at `v`. -/
structure Choice (p : Fin k → List E) (i j : Fin k) (v : V) (x y x' y' : List E) : Prop where
  ne : i ≠ j
  pi : p i = x ++ y
  pj : p j = x' ++ y'
  hx : IsPath G (a i) v x
  hx' : IsPath G (a j) v x'
  least : ∀ l < i, ∀ l', l' ≠ l → List.Disjoint (verts G (a l) (p l)) (verts G (a l') (p l'))
  first : ∀ u ∈ verts G (a i) x, u ≠ v → ∀ l ≠ i, u ∉ verts G (a l) (p l)
  leastj : ∀ l < j, l ≠ i → v ∉ verts G (a l) (p l)

/-- The family after the exchange of the parts after `v`. -/
def exchanged (p : Fin k → List E) (i j : Fin k) (x y x' y' : List E) : Fin k → List E :=
  Function.update (Function.update p i (x ++ y')) j (x' ++ y)

section Exchange
variable {a b} {p : Fin k → List E} {i j : Fin k} {v : V} {x y x' y' : List E}

lemma exchanged_i (h : i ≠ j) : exchanged p i j x y x' y' i = x ++ y' := by
  simp [exchanged, h]
lemma exchanged_j : exchanged p i j x y x' y' j = x' ++ y := by simp [exchanged]
lemma exchanged_of_ne {l : Fin k} (hi : l ≠ i) (hj : l ≠ j) :
    exchanged p i j x y x' y' l = p l := by simp [exchanged, hi, hj]

/-- Such `i`, `v`, `j` exist if some paths meet. -/
lemma exists_choice {σ : Perm (Fin k)} (hp : ∀ i, IsPath G (a i) (b (σ i)) (p i))
    (bad : ¬ Apart G a p) : ∃ i j v x y x' y', Choice G a p i j v x y x' y' := by
  classical
  -- the smallest index
  have ex : ∃ i, ∃ j, j ≠ i ∧ ¬ List.Disjoint (verts G (a i) (p i)) (verts G (a j) (p j)) := by
    simp only [Apart, not_forall] at bad
    obtain ⟨i, j, h, h'⟩ := bad
    exact ⟨i, j, h.symm, h'⟩
  obtain ⟨i, ⟨j₀, hj₀, meet⟩, least⟩ :
      ∃ i, (∃ j, j ≠ i ∧ ¬ List.Disjoint (verts G (a i) (p i)) (verts G (a j) (p j))) ∧
        ∀ l < i, ¬ ∃ j, j ≠ l ∧
          ¬ List.Disjoint (verts G (a l) (p l)) (verts G (a j) (p j)) :=
    WellFounded.has_min wellFounded_lt {i | _} ex |>.imp fun i h =>
      ⟨h.1, fun l hl h' => h.2 l h' hl⟩
  -- the first vertex, by the length of the part before it
  have ex2 : ∃ n, ∃ x y v, x.length = n ∧ p i = x ++ y ∧ IsPath G (a i) v x ∧
      ∃ l ≠ i, v ∈ verts G (a l) (p l) := by
    simp only [List.Disjoint, not_forall] at meet
    obtain ⟨v, hv, hv', -⟩ := meet
    obtain ⟨x, y, e, hx, -⟩ := cut (hp i) hv
    exact ⟨_, x, y, v, rfl, e, hx, j₀, hj₀, hv'⟩
  obtain ⟨x, y, v, len, e, hx, on⟩ := Nat.find_spec ex2
  have small := fun n (hn : n < Nat.find ex2) => Nat.find_min ex2 hn
  -- the smallest other index
  obtain ⟨j, ⟨hji, hj⟩, leastj⟩ : ∃ j, (j ≠ i ∧ v ∈ verts G (a j) (p j)) ∧
      ∀ l < j, ¬ (l ≠ i ∧ v ∈ verts G (a l) (p l)) :=
    WellFounded.has_min wellFounded_lt {j | _} on |>.imp fun i h =>
      ⟨h.1, fun l hl h' => h.2 l h' hl⟩
  obtain ⟨x', y', e', hx', -⟩ := cut (hp j) hj
  refine ⟨i, j, v, x, y, x', y', hji.symm, e, e', hx, hx', ?_, ?_, ?_⟩
  · intro l hl l' h
    by_contra h'
    exact least l hl ⟨l', h, h'⟩
  · intro u hu huv l hl hu'
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := cut hx hu
    have : x₂ ≠ [] := by rintro rfl; exact huv h₂
    have : 0 < x₂.length := List.length_pos_iff.mpr this
    refine small x₁.length ?_ ⟨x₁, x₂ ++ y, u, rfl, by simp [e], h₁, l, hl, hu'⟩
    rw [← len, List.length_append]; omega
  · exact fun l hl h h' => leastj l hl ⟨h, h'⟩

/-- For a path the cut at a vertex is unique, since there are no cycles. -/
lemma cut_unique (ac : Acyclic G) {c : V} {x₁ y₁ x₂ y₂ : List E} (e : x₁ ++ y₁ = x₂ ++ y₂)
    (h₁ : IsPath G c v x₁) (h₂ : IsPath G c v x₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  suffices x₁ = x₂ by subst this; exact ⟨rfl, List.append_cancel_left e⟩
  rcases List.append_eq_append_iff.mp e with ⟨z, rfl, -⟩ | ⟨z, rfl, -⟩
  · simp [ac v z (tail h₂ h₁)]
  · simp [ac v z (tail h₁ h₂)]

/-- The choice of `i`, `v`, `j` is unique. -/
lemma choice_unique (ac : Acyclic G) {i₂ j₂ : Fin k} {v₂ : V} {x₂ y₂ x₂' y₂' : List E}
    (h : Choice G a p i j v x y x' y') (h₂ : Choice G a p i₂ j₂ v₂ x₂ y₂ x₂' y₂') :
    i = i₂ ∧ j = j₂ ∧ x = x₂ ∧ y = y₂ ∧ x' = x₂' ∧ y' = y₂' := by
  have on : ∀ {i j v x y x' y'}, Choice G a p i j v x y x' y' →
      v ∈ verts G (a i) (p i) ∧ v ∈ verts G (a j) (p j) := fun h =>
    ⟨by rw [h.pi, mem_verts_append h.hx]; exact .inl (end_mem h.hx),
     by rw [h.pj, mem_verts_append h.hx']; exact .inl (end_mem h.hx')⟩
  obtain rfl : i = i₂ := by
    rcases lt_trichotomy i i₂ with l | l | l
    · exact (h₂.least i l j h.ne.symm (on h).1 (on h).2).elim
    · exact l
    · exact (h.least i₂ l j₂ h₂.ne.symm (on h₂).1 (on h₂).2).elim
  obtain rfl : v = v₂ := by
    by_contra ne
    rcases List.append_eq_append_iff.mp (h.pi.symm.trans h₂.pi) with ⟨z, e, -⟩ | ⟨z, e, -⟩
    · refine h₂.first v ?_ ne j h.ne.symm (on h).2
      rw [e, mem_verts_append h.hx]; exact .inl (end_mem h.hx)
    · refine h.first v₂ ?_ (Ne.symm ne) j₂ h₂.ne.symm (on h₂).2
      rw [e, mem_verts_append h₂.hx]; exact .inl (end_mem h₂.hx)
  obtain rfl : j = j₂ := by
    rcases lt_trichotomy j j₂ with l | l | l
    · exact (h₂.leastj j l h.ne.symm (on h).2).elim
    · exact l
    · exact (h.leastj j₂ l h₂.ne.symm (on h₂).2).elim
  obtain ⟨rfl, rfl⟩ := cut_unique ac (h.pi.symm.trans h₂.pi) h.hx h₂.hx
  obtain ⟨rfl, rfl⟩ := cut_unique ac (h.pj.symm.trans h₂.pj) h.hx' h₂.hx'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- For the new family one finds the same `i`, `v`, `j`. -/
lemma choice_exchanged (ac : Acyclic G) {c : V} (hc : IsPath G (a i) c (p i))
    (h : Choice G a p i j v x y x' y') :
    Choice G a (exchanged p i j x y x' y') i j v x y' x' y := by
  have vi : ∀ u, u ∈ verts G (a i) (p i) ↔ u ∈ verts G (a i) x ∨ u ∈ verts G v y := fun u => by
    rw [h.pi, mem_verts_append h.hx]
  have vj : ∀ u, u ∈ verts G (a j) (p j) ↔ u ∈ verts G (a j) x' ∨ u ∈ verts G v y' := fun u => by
    rw [h.pj, mem_verts_append h.hx']
  have ij : i < j := by
    refine lt_of_le_of_ne (not_lt.mp fun l => ?_) h.ne
    exact h.least j l i h.ne ((vj v).mpr (.inl (end_mem h.hx')))
      ((vi v).mpr (.inl (end_mem h.hx)))
  refine ⟨h.ne, exchanged_i h.ne, exchanged_j, h.hx, h.hx', ?_, ?_, ?_⟩
  · intro l hl l' hl' u hu hu'
    rw [exchanged_of_ne hl.ne (hl.trans ij).ne] at hu
    by_cases e : l' = i
    · subst e
      rw [exchanged_i h.ne, mem_verts_append h.hx] at hu'
      rcases hu' with hu' | hu'
      · exact h.least l hl _ hl' hu ((vi u).mpr (.inl hu'))
      · exact h.least l hl j (hl.trans ij).ne' hu ((vj u).mpr (.inr hu'))
    by_cases e' : l' = j
    · subst e'
      rw [exchanged_j, mem_verts_append h.hx'] at hu'
      rcases hu' with hu' | hu'
      · exact h.least l hl _ hl' hu ((vj u).mpr (.inl hu'))
      · exact h.least l hl i hl.ne' hu ((vi u).mpr (.inr hu'))
    rw [exchanged_of_ne e e'] at hu'
    exact h.least l hl l' hl' hu hu'
  · intro u hu huv l hl hu'
    by_cases e : l = j
    · subst e
      rw [exchanged_j, mem_verts_append h.hx'] at hu'
      rcases hu' with hu' | hu'
      · exact h.first u hu huv l hl ((vj u).mpr (.inl hu'))
      -- the old tail of `p i` does not return to vertices before `v`
      · obtain ⟨x₁, x₂, -, h₁, h₂⟩ := cut h.hx hu
        obtain ⟨y₁, y₂, -, h₃, h₄⟩ := cut (tail (h.pi ▸ hc) h.hx) hu'
        have := ac u (x₂ ++ y₁) (isPath_append.mpr ⟨v, h₂, h₃⟩)
        rw [List.append_eq_nil_iff] at this
        rw [this.1] at h₂
        exact huv h₂
    · rw [exchanged_of_ne hl e] at hu'
      exact h.first u hu huv l hl hu'
  · intro l hl hli
    rw [exchanged_of_ne hli hl.ne]
    exact h.leastj l hl hli

lemma exchanged_twice (h : Choice G a p i j v x y x' y') :
    exchanged (exchanged p i j x y x' y') i j x y' x' y = p := by
  funext l
  by_cases e : l = j
  · subst e; rw [exchanged_j, h.pj]
  by_cases e' : l = i
  · subst e'; rw [exchanged_i h.ne, h.pi]
  rw [exchanged_of_ne e' e, exchanged_of_ne e' e]

lemma exchanged_isPath {σ : Perm (Fin k)} (hp : ∀ i, IsPath G (a i) (b (σ i)) (p i))
    (h : Choice G a p i j v x y x' y') (l : Fin k) :
    IsPath G (a l) (b ((σ * swap i j) l)) (exchanged p i j x y x' y' l) := by
  have ti := tail (h.pi ▸ hp i) h.hx
  have tj := tail (h.pj ▸ hp j) h.hx'
  by_cases e : l = j
  · subst e
    rw [exchanged_j, Perm.mul_apply, swap_apply_right]
    exact isPath_append.mpr ⟨v, h.hx', ti⟩
  by_cases e' : l = i
  · subst e'
    rw [exchanged_i h.ne, Perm.mul_apply, swap_apply_left]
    exact isPath_append.mpr ⟨v, h.hx, tj⟩
  rw [exchanged_of_ne e' e, Perm.mul_apply, swap_apply_of_ne_of_ne e' e]
  exact hp l

/-- The product of the weights does not change. -/
lemma exchanged_weight (h : Choice G a p i j v x y x' y') :
    ∏ l, weight w (exchanged p i j x y x' y' l) = ∏ l, weight w (p l) := by
  have split : ∀ f : Fin k → R, ∏ l, f l = f i * f j * ∏ l ∈ (univ.erase i).erase j, f l := by
    intro f
    rw [mul_assoc, mul_prod_erase _ _ (by simp [h.ne.symm]), mul_prod_erase _ _ (mem_univ i)]
  rw [split, split fun l => weight w (p l), exchanged_i h.ne, exchanged_j, h.pi, h.pj]
  simp only [weight_append]
  congr 1
  · ring
  · refine prod_congr rfl fun l hl => ?_
    simp only [mem_erase, mem_univ, and_true] at hl
    rw [exchanged_of_ne hl.2 hl.1]

lemma not_apart (h : Choice G a p i j v x y x' y') : ¬ Apart G a p := fun ap =>
  ap i j h.ne (by rw [h.pi, mem_verts_append h.hx]; exact .inl (end_mem h.hx))
    (by rw [h.pj, mem_verts_append h.hx']; exact .inl (end_mem h.hx'))

end Exchange

open scoped Classical in
/-- comb.tableaux.paths.proof. The lemma of Lindström, Gessel and Viennot. -/
theorem det_eq_sum_apart [Fintype V] [Finite E] (ac : Acyclic G) :
    (Matrix.of fun i j => ∑ p ∈ paths ac (a i) (b j), weight w p).det =
      ∑ σ : Perm (Fin k), (Perm.sign σ : ℤ) *
        ∑ p ∈ Fintype.piFinset (fun i => paths ac (a i) (b (σ i))) with Apart G a p,
          ∏ i, weight w (p i) := by
  rw [expand]
  simp only [← sum_filter_add_sum_filter_not (Fintype.piFinset _) (Apart G a), mul_add,
    sum_add_distrib]
  rw [add_eq_left]
  simp only [mul_sum]
  rw [sum_sigma' univ (fun σ => {p ∈ Fintype.piFinset fun i => paths ac (a i) (b (σ i)) |
    ¬ Apart G a p}) (fun σ p => ((Perm.sign σ : ℤ) : R) * ∏ i, weight w (p i))]
  have mem : ∀ s : (_ : Perm (Fin k)) × (Fin k → List E),
      s ∈ univ.sigma (fun σ => {p ∈ Fintype.piFinset fun i => paths ac (a i) (b (σ i)) |
        ¬ Apart G a p}) ↔ (∀ i, IsPath G (a i) (b (s.1 i)) (s.2 i)) ∧ ¬ Apart G a s.2 := by
    simp [mem_paths]
  have ch : ∀ s : (_ : Perm (Fin k)) × (Fin k → List E),
      ∃ t : (_ : Perm (Fin k)) × (Fin k → List E),
      (∀ i, IsPath G (a i) (b (s.1 i)) (s.2 i)) ∧ ¬ Apart G a s.2 →
      ∃ i j v x y x' y', Choice G a s.2 i j v x y x' y' ∧
        t = ⟨s.1 * swap i j, exchanged s.2 i j x y x' y'⟩ := by
    intro s
    by_cases h : (∀ i, IsPath G (a i) (b (s.1 i)) (s.2 i)) ∧ ¬ Apart G a s.2
    · obtain ⟨i, j, v, x, y, x', y', c⟩ := exists_choice h.1 h.2
      exact ⟨_, fun _ => ⟨i, j, v, x, y, x', y', c, rfl⟩⟩
    · exact ⟨s, fun h' => (h h').elim⟩
  choose f hf using ch
  have hmem : ∀ s, (∀ i, IsPath G (a i) (b (s.1 i)) (s.2 i)) ∧ ¬ Apart G a s.2 →
      (∀ i, IsPath G (a i) (b ((f s).1 i)) ((f s).2 i)) ∧ ¬ Apart G a (f s).2 := by
    intro s hs
    obtain ⟨i, j, v, x, y, x', y', c, e⟩ := hf s hs
    rw [e]
    exact ⟨exchanged_isPath hs.1 c, not_apart (choice_exchanged ac (hs.1 i) c)⟩
  refine sum_involution (fun s _ => f s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨i, j, v, x, y, x', y', c, e⟩ := hf s ((mem s).mp hs)
    simp only [e, exchanged_weight w c, map_mul, Perm.sign_swap c.ne]
    simp
  · intro s hs _ eq
    obtain ⟨i, j, v, x, y, x', y', c, e⟩ := hf s ((mem s).mp hs)
    rw [eq] at e
    have := congrArg (fun t : (_ : Perm (Fin k)) × (Fin k → List E) => t.1 i) e
    simp only [Perm.mul_apply, swap_apply_left] at this
    exact c.ne (s.1.injective this)
  · intro s hs
    exact (mem _).mpr (hmem s ((mem s).mp hs))
  · intro s hs
    have hs := (mem s).mp hs
    obtain ⟨i, j, v, x, y, x', y', c, e⟩ := hf s hs
    obtain ⟨i₂, j₂, v₂, x₂, y₂, x₂', y₂', c₂, e₂⟩ := hf (f s) (hmem s hs)
    rw [e₂]
    rw [e] at c₂ ⊢
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := choice_unique ac (choice_exchanged ac (hs.1 i) c) c₂
    simp only [exchanged_twice c, mul_assoc, swap_mul_self, mul_one]

end Arche.Lessons.TableauxAndPaths.Paths
