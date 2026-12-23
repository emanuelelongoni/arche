import Arche.Lessons.TableauxAndPaths.Paths
import Mathlib.Data.List.Sort
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! The grid of comb.tableaux.jacobi-trudi.proof: its paths, their vertices, and their weights.
The abscissas are `0, …, N` and the heights `0, …, n`, so there are `n+1` variables. -/

namespace Arche.Lessons.TableauxAndPaths.JacobiTrudiGrid

open Finset Paths

abbrev Point (N n : ℕ) := Fin (N+1) × Fin (n+1)

/-- An edge to the right on some height, or an edge upwards. -/
abbrev Edge (N n : ℕ) := (Fin N × Fin (n+1)) ⊕ (Fin (N+1) × Fin n)

/-- The grid. -/
def grid (N n : ℕ) : Graph (Point N n) (Edge N n) where
  src := Sum.elim (fun e => (e.1.castSucc, e.2)) (fun e => (e.1, e.2.castSucc))
  tgt := Sum.elim (fun e => (e.1.succ, e.2)) (fun e => (e.1, e.2.succ))

variable {N n : ℕ}

/-- The heights of the steps to the right. -/
def heights : List (Edge N n) → List (Fin (n+1))
  | [] => []
  | .inl e :: es => e.2 :: heights es
  | .inr _ :: es => heights es

lemma heights_append (x y : List (Edge N n)) : heights (x ++ y) = heights x ++ heights y := by
  induction x with
  | nil => rfl
  | cons e x ih => cases e <;> simp [heights, ih]

lemma path_measure {p q : Point N n} {es : List (Edge N n)} (h : IsPath (grid N n) p q es) :
    (p.1 : ℕ) + p.2 + es.length = q.1 + q.2 := by
  induction es generalizing p with
  | nil => obtain rfl : p = q := h; rfl
  | cons e es ih =>
    obtain ⟨rfl, h⟩ := h
    have := ih h
    rcases e with e | e <;> simp [grid] at this ⊢ <;> omega

lemma acyclic : Acyclic (grid N n) := fun v es h => by
  have := path_measure h
  exact List.length_eq_zero_iff.mp (by omega)

/-- A path makes as many steps to the right as the abscissas say, on heights that do not
decrease. -/
lemma path_heights {p q : Point N n} {es : List (Edge N n)} (h : IsPath (grid N n) p q es) :
    (q.1 : ℕ) = p.1 + (heights es).length ∧ p.2 ≤ q.2 ∧ (heights es).Pairwise (· ≤ ·) ∧
      ∀ t ∈ heights es, p.2 ≤ t ∧ t ≤ q.2 := by
  induction es generalizing p with
  | nil => obtain rfl : p = q := h; simp [heights]
  | cons e es ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := ih h
    rcases e with e | e
    · simp only [grid, Sum.elim_inl, Fin.val_succ, heights, List.length_cons, Fin.val_castSucc,
        List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h1 h2 h3 h4 ⊢
      exact ⟨by omega, h2, ⟨fun t ht => (h4 t ht).1, h3⟩, ⟨le_rfl, h2⟩, h4⟩
    · simp only [grid, Sum.elim_inr, heights] at h1 h2 h3 h4 ⊢
      have := (Fin.castSucc_lt_succ (i := e.2)).le
      exact ⟨h1, this.trans h2, h3, fun t ht => ⟨this.trans (h4 t ht).1, (h4 t ht).2⟩⟩

lemma exists_up (d : ℕ) (p q : Point N n) (h1 : p.1 = q.1) (h2 : (q.2 : ℕ) = p.2 + d) :
    ∃ es, IsPath (grid N n) p q es ∧ heights es = [] := by
  induction d generalizing p with
  | zero => exact ⟨[], Prod.ext h1 (Fin.ext (by omega)), rfl⟩
  | succ d ih =>
    have hp : (p.2 : ℕ) < n := by omega
    obtain ⟨es, h, e⟩ := ih (p.1, (⟨p.2, hp⟩ : Fin n).succ) h1 (by simp; omega)
    exact ⟨.inr (p.1, ⟨p.2, hp⟩) :: es, ⟨by ext <;> simp [grid], h⟩, e⟩

/-- Each list of heights that do not decrease gives a path. -/
lemma exists_path (t : List (Fin (n+1))) (sorted : t.Pairwise (· ≤ ·)) (p q : Point N n)
    (len : (q.1 : ℕ) = p.1 + t.length) (hpq : p.2 ≤ q.2) (ht : ∀ y ∈ t, p.2 ≤ y ∧ y ≤ q.2) :
    ∃ es, IsPath (grid N n) p q es ∧ heights es = t := by
  induction t generalizing p with
  | nil =>
    have : (p.2 : ℕ) ≤ q.2 := hpq
    exact exists_up (q.2 - p.2 : ℕ) p q (Fin.ext (by simpa using len.symm)) (by omega)
  | cons y t ih =>
    rw [List.pairwise_cons] at sorted
    obtain ⟨hy, ht⟩ := List.forall_mem_cons.mp ht
    rw [List.length_cons] at len
    have hx : (p.1 : ℕ) < N := by omega
    have hy' : (p.2 : ℕ) ≤ y := hy.1
    obtain ⟨e₁, h₁, e₁h⟩ := exists_up (y - p.2 : ℕ) p (p.1, y) rfl (by simp; omega)
    obtain ⟨e₂, h₂, e₂h⟩ := ih sorted.2 ((⟨p.1, hx⟩ : Fin N).succ, y) (by simp; omega) hy.2
      fun z hz => ⟨sorted.1 z hz, (ht z hz).2⟩
    refine ⟨e₁ ++ .inl (⟨p.1, hx⟩, y) :: e₂, isPath_append.mpr ⟨_, h₁, ?_, h₂⟩, ?_⟩
    · ext <;> simp [grid]
    · simp [heights_append, e₁h, heights, e₂h]

/-- Each list of heights gives only one path. -/
lemma path_unique {p q : Point N n} {es es' : List (Edge N n)} (h : IsPath (grid N n) p q es)
    (h' : IsPath (grid N n) p q es') (e : heights es = heights es') : es = es' := by
  induction es generalizing p es' with
  | nil => obtain rfl : p = q := h; exact (acyclic _ _ h').symm
  | cons a es ih =>
    cases es' with
    | nil => obtain rfl : p = q := h'; exact acyclic _ _ h
    | cons a' es' =>
      obtain ⟨s, h⟩ := h
      obtain ⟨s', h'⟩ := h'
      have key : a = a' := by
        rcases a with a | a <;> rcases a' with a' | a'
        · simp only [grid, Sum.elim_inl] at s s'
          rw [← s'] at s
          simp only [Prod.mk.injEq, Fin.castSucc_inj] at s
          exact congrArg _ (Prod.ext s.1 s.2)
        · exfalso
          have := ((path_heights h').2.2.2 a.2 (by
            have : a.2 :: heights es = heights es' := e
            simp [← this])).1
          simp only [grid, Sum.elim_inl, Sum.elim_inr] at s s' this
          rw [show a.2 = a'.2.castSucc from by rw [← s'] at s; exact congrArg Prod.snd s] at this
          exact this.not_gt Fin.castSucc_lt_succ
        · exfalso
          have := ((path_heights h).2.2.2 a'.2 (by
            have : heights es = a'.2 :: heights es' := e
            simp [this])).1
          simp only [grid, Sum.elim_inl, Sum.elim_inr] at s s' this
          rw [show a'.2 = a.2.castSucc from by rw [← s'] at s; exact congrArg Prod.snd s.symm]
            at this
          exact this.not_gt Fin.castSucc_lt_succ
        · simp only [grid, Sum.elim_inr] at s s'
          rw [← s'] at s
          simp only [Prod.mk.injEq, Fin.castSucc_inj] at s
          exact congrArg _ (Prod.ext s.1 s.2)
      subst key
      rw [ih h h' (by rcases a with a | a <;> simpa [heights] using e)]

/-- Over the abscissa reached after `c` steps to the right the path occupies the heights from
that of step `c` to that of step `c+1`; at the ends the heights of the end points take the place
of the missing steps. -/
lemma mem_verts {p q : Point N n} {es : List (Edge N n)} (h : IsPath (grid N n) p q es)
    (v : Point N n) : v ∈ verts (grid N n) p es ↔
      ∃ c ≤ (heights es).length, (v.1 : ℕ) = p.1 + c ∧ p.2 ≤ v.2 ∧ v.2 ≤ q.2 ∧
        (∀ y ∈ (heights es).take c, y ≤ v.2) ∧ ∀ y ∈ (heights es).drop c, v.2 ≤ y := by
  constructor
  · intro hv
    obtain ⟨x, y, rfl, hx, hy⟩ := cut h hv
    obtain ⟨l, b, -, t⟩ := path_heights hx
    obtain ⟨-, b', -, t'⟩ := path_heights hy
    rw [heights_append]
    refine ⟨(heights x).length, by simp, l, b, b', ?_, ?_⟩
    · simpa using fun y hy => (t y hy).2
    · simpa using fun z hz => (t' z hz).1
  · rintro ⟨c, hc, hx, b, b', lo, hi⟩
    obtain ⟨l, -, s, t⟩ := path_heights h
    obtain ⟨e₁, h₁, e₁h⟩ := exists_path ((heights es).take c) (s.sublist (List.take_sublist _ _))
      p v (by simp; omega) b fun y hy => ⟨(t y (List.mem_of_mem_take hy)).1, lo y hy⟩
    obtain ⟨e₂, h₂, e₂h⟩ := exists_path ((heights es).drop c) (s.sublist (List.drop_sublist _ _))
      v q (by simp; omega) b' fun y hy => ⟨hi y hy, (t y (List.mem_of_mem_drop hy)).2⟩
    obtain rfl := path_unique (isPath_append.mpr ⟨v, h₁, h₂⟩) h
      (by rw [heights_append, e₁h, e₂h, List.take_append_drop])
    exact (mem_verts_append h₁).mpr (.inl (end_mem h₁))

/-! ### Step 1: the sum of the weights -/
section Weight
open MvPolynomial
variable {R : Type*} [CommRing R]

/-- An edge to the right has the variable of its height as its weight, an edge upwards has the
weight `1`. -/
noncomputable def edgeWeight (R : Type*) [CommRing R] (N n : ℕ) :
    Edge N n → MvPolynomial (Fin (n+1)) R := Sum.elim (fun e => X e.2) (fun _ => 1)

lemma weight_eq (es : List (Edge N n)) :
    weight (edgeWeight R N n) es = ((heights es).map X).prod := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [weight, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    rcases e with e | e <;> simp [edgeWeight, heights]

/-- `h_j` for an integer `j`: the sum of all monomials of the degree `j`, and `0` for `j < 0`. -/
noncomputable def complete (R : Type*) [CommRing R] (m : ℕ) (j : ℤ) : MvPolynomial (Fin m) R :=
  if j < 0 then 0 else hsymm (Fin m) R j.toNat

lemma complete_zero (m : ℕ) : complete R m 0 = 1 := by simp [complete]

/-- The sum of the weights of the paths from the lowest to the highest line. -/
lemma sum_paths (p q : Point N n) (hp : p.2 = 0) (hq : q.2 = Fin.last n) :
    ∑ es ∈ paths acyclic p q, weight (edgeWeight R N n) es =
      complete R (n+1) ((q.1 : ℤ) - (p.1 : ℤ)) := by
  rw [complete]
  split_ifs with neg
  · refine sum_eq_zero fun es h => ?_
    have := (path_heights ((mem_paths _).mp h)).1
    omega
  have len : ∀ es ∈ paths acyclic p q,
      Multiset.card (heights es : Multiset (Fin (n+1))) = ((q.1 : ℤ) - (p.1 : ℤ)).toNat := by
    intro es h
    have := (path_heights ((mem_paths _).mp h)).1
    rw [Multiset.coe_card]
    omega
  rw [hsymm]
  refine sum_bij (fun es h => (⟨heights es, len es h⟩ : Sym (Fin (n+1)) _)) ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · intro es h es' h' e
    have h := (mem_paths _).mp h
    have h' := (mem_paths _).mp h'
    refine path_unique h h' ?_
    exact (Multiset.coe_eq_coe.mp (congrArg Subtype.val e)).eq_of_pairwise
      (fun _ _ _ _ => le_antisymm) (path_heights h).2.2.1 (path_heights h').2.2.1
  · intro s _
    have card : (s.val.sort (· ≤ ·)).length = ((q.1 : ℤ) - (p.1 : ℤ)).toNat := by
      rw [Multiset.length_sort]; exact s.2
    obtain ⟨es, h, e⟩ := exists_path (s.val.sort (· ≤ ·)) (Multiset.pairwise_sort _ _) p q
      (by omega) (by rw [hp]; exact Fin.zero_le _)
      fun y _ => ⟨by rw [hp]; exact Fin.zero_le _, by rw [hq]; exact Fin.le_last _⟩
    exact ⟨es, (mem_paths _).mpr h, Subtype.ext (by simp [e])⟩
  · intro es h
    rw [weight_eq]
    simp
end Weight

/-! ### Step 2: paths that change their order meet -/

/-- On the height `y` the path occupies an interval. It ends where the first step above the
height `y` begins, and begins where the interval of the height `y-1` ends. -/
lemma mem_verts_of_count {p q : Point N n} {es : List (Edge N n)}
    (h : IsPath (grid N n) p q es) (hp : p.2 = 0) (hq : q.2 = Fin.last n) (v : Point N n)
    (lo : (p.1 : ℕ) + (heights es).countP (· < v.2) ≤ v.1)
    (hi : (v.1 : ℕ) ≤ p.1 + (heights es).countP (· ≤ v.2)) : v ∈ verts (grid N n) p es := by
  have key : ∀ (l : List (Fin (n+1))) (c : ℕ) (y : Fin (n+1)), l.Pairwise (· ≤ ·) →
      l.countP (· < y) ≤ c → c ≤ l.countP (· ≤ y) →
      (∀ z ∈ l.take c, z ≤ y) ∧ ∀ z ∈ l.drop c, y ≤ z := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      intro c y s lo hi
      rw [List.pairwise_cons] at s
      cases c with
      | zero => simpa [List.countP_eq_zero] using lo
      | succ c =>
        have hz : z ≤ y := by
          by_contra hz
          have : (z :: l).countP (· ≤ y) = 0 := by
            rw [List.countP_eq_zero]
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · simpa using hz
            · simpa using (not_le.mp hz).trans_le (s.1 u hu)
          omega
        have := ih c y s.2 ?_ ?_
        · simpa [hz] using this
        · rcases hz.lt_or_eq with hz | rfl
          · simpa [List.countP_cons, hz] using lo
          · rw [List.countP_eq_zero.mpr]
            · exact Nat.zero_le _
            · simpa using s.1
        · simpa [List.countP_cons, hz] using hi
  have := List.countP_le_length (p := (· ≤ v.2)) (l := heights es)
  obtain ⟨h1, h2⟩ := key (heights es) (v.1 - p.1) v.2 (path_heights h).2.2.1 (by omega) (by omega)
  exact (mem_verts h v).mpr ⟨v.1 - p.1, by omega, by omega, by rw [hp]; exact Fin.zero_le _,
    by rw [hq]; exact Fin.le_last _, h1, h2⟩

/-- On the height `y` the paths `A` and `B` occupy the intervals `[A y, A (y+1)]` and
`[B y, B (y+1)]`. On the smallest height on which `A` comes as far as the left end of `B`, the
left end of `A` is to the left of it. -/
lemma crossing (A B : ℕ → ℕ) (m : ℕ) (mono : Monotone B)
    (start : A 0 < B 0) (finish : B m < A m) :
    ∃ y < m, A y < B y ∧ B y ≤ A (y+1) := by
  by_contra! h
  have left : ∀ y ≤ m, A y < B y := by
    intro y
    induction y with
    | zero => exact fun _ => start
    | succ y ih =>
      intro hy
      exact lt_of_lt_of_le (h y hy (ih (by omega))) (mono (by omega))
  exact (left m le_rfl).asymm finish

/-- If `A` begins to the left of `B` and ends to the right of `B`, the paths meet. -/
lemma meet {p q p' q' : Point N n} {A B : List (Edge N n)}
    (hA : IsPath (grid N n) p q A) (hB : IsPath (grid N n) p' q' B)
    (hp : p.2 = 0) (hq : q.2 = Fin.last n) (hp' : p'.2 = 0) (hq' : q'.2 = Fin.last n)
    (start : p.1 < p'.1) (finish : q'.1 < q.1) :
    ¬ List.Disjoint (verts (grid N n) p A) (verts (grid N n) p' B) := by
  let f (p : Point N n) (es : List (Edge N n)) (y : ℕ) : ℕ :=
    p.1 + (heights es).countP (fun t : Fin (n+1) => (t : ℕ) < y)
  have total : ∀ {p q : Point N n} {es}, IsPath (grid N n) p q es → f p es (n+1) = q.1 := by
    intro p q es h
    rw [(path_heights h).1]
    simp only [f, Nat.add_left_cancel_iff, List.countP_eq_length, decide_eq_true_eq]
    exact fun a _ => a.isLt
  obtain ⟨y, hy, h1, h2⟩ := crossing (f p A) (f p' B) (n+1)
    (fun y z hyz => Nat.add_le_add_left (List.countP_mono_left fun t _ ht => by
      simp only [decide_eq_true_eq] at ht ⊢; omega) _)
    (by simpa [f] using start) (by rw [total hA, total hB]; exact finish)
  have small : f p' B y < N + 1 := by
    have : f p' B y ≤ q'.1 := by
      rw [(path_heights hB).1]; exact Nat.add_le_add_left List.countP_le_length _
    omega
  intro disj
  refine disj (a := (⟨f p' B y, small⟩, ⟨y, hy⟩)) ?_ ?_
  · refine mem_verts_of_count hA hp hq _ ?_ ?_
    · simpa [f, Fin.lt_def] using h1.le
    · simpa [f, Fin.le_def, Nat.lt_succ_iff] using h2
  · refine mem_verts_of_count hB hp' hq' _ ?_ ?_
    · simp [f, Fin.lt_def]
    · refine Nat.add_le_add_left (List.countP_mono_left fun t _ ht => ?_) _
      simp only [decide_eq_true_eq, Fin.le_def] at ht ⊢; omega

end Arche.Lessons.TableauxAndPaths.JacobiTrudiGrid
