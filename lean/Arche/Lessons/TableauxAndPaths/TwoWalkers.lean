import Arche.Lessons.TableauxAndPaths.JacobiTrudiGrid

/-! Two walks through a square city. The grid, its paths and their vertices are those of
`JacobiTrudiGrid.lean` and `Paths.lean`; the determinant is `Paths.det_eq_sum_apart`. -/

namespace Arche.Lessons.TableauxAndPaths.TwoWalkers

open Finset Paths JacobiTrudiGrid Equiv

/-- The walk `p` from `a` runs above the walk `q` from `b`: whenever a vertex of `p` and a vertex
of `q` lie on the same diagonal `x + y = s`, the one of `p` is at least as high. -/
def Above {N n : ℕ} (a b : Point N n) (p q : List (Edge N n)) : Prop :=
  ∀ u ∈ verts (grid N n) a p, ∀ v ∈ verts (grid N n) b q,
    (u.1 : ℕ) + u.2 = v.1 + v.2 → v.2 ≤ u.2

/-- The corner `(0,0)`. -/
abbrev corner (n : ℕ) : Point n n := (0, 0)
/-- The corner `(n,n)`. -/
abbrev opposite (n : ℕ) : Point n n := (Fin.last n, Fin.last n)

open scoped Classical in
/-- The pairs `(p, q)` of walks from `(0,0)` to `(n,n)` that have exactly the first and the last
point in common, where `p` is the upper walk. -/
noncomputable def pairs (n : ℕ) : Finset (List (Edge n n) × List (Edge n n)) :=
  {pq ∈ paths acyclic (corner n) (opposite n) ×ˢ paths acyclic (corner n) (opposite n) |
    (∀ v, v ∈ verts (grid n n) (corner n) pq.1 ∧ v ∈ verts (grid n n) (corner n) pq.2 ↔
      v = corner n ∨ v = opposite n) ∧ Above (corner n) (corner n) pq.1 pq.2}

variable {N n : ℕ}

/-- The vertices of a path lie on the diagonals between those of its ends. -/
lemma diagonal {a b v : Point N n} {p : List (Edge N n)} (h : IsPath (grid N n) a b p)
    (hv : v ∈ verts (grid N n) a p) :
    (a.1 : ℕ) + a.2 ≤ v.1 + v.2 ∧ (v.1 : ℕ) + v.2 ≤ b.1 + b.2 := by
  obtain ⟨x, y, -, hx, hy⟩ := cut h hv
  have := path_measure hx
  have := path_measure hy
  omega

/-- A path meets the diagonal of its first vertex only there. -/
lemma eq_start {a b v : Point N n} {p : List (Edge N n)} (h : IsPath (grid N n) a b p)
    (hv : v ∈ verts (grid N n) a p) (e : (a.1 : ℕ) + a.2 = v.1 + v.2) : v = a := by
  obtain ⟨x, y, -, hx, -⟩ := cut h hv
  have := path_measure hx
  obtain rfl : x = [] := List.length_eq_zero_iff.mp (by omega)
  exact Eq.symm hx

lemma step (e : Edge N n) :
    (((grid N n).tgt e).1 : ℕ) + ((grid N n).tgt e).2 =
      ((grid N n).src e).1 + ((grid N n).src e).2 + 1 ∧
    (((grid N n).src e).2 : ℕ) ≤ ((grid N n).tgt e).2 ∧
    (((grid N n).tgt e).2 : ℕ) ≤ ((grid N n).src e).2 + 1 := by
  rcases e with e | e <;> simp [grid] <;> omega

/-! ### Step 1 -/

/-- With each step the distance on the diagonal changes by `0` or `±1`. So if `A` begins above `B`
and has no common vertex with `B`, it stays strictly above. -/
lemma stays_above {a b a' b' : Point N n} {A B : List (Edge N n)}
    (hA : IsPath (grid N n) a a' A) (hB : IsPath (grid N n) b b' B)
    (diag : (a.1 : ℕ) + a.2 = b.1 + b.2) (start : (b.2 : ℕ) < a.2)
    (disj : List.Disjoint (verts (grid N n) a A) (verts (grid N n) b B)) :
    ∀ u ∈ verts (grid N n) a A, ∀ v ∈ verts (grid N n) b B,
      (u.1 : ℕ) + u.2 = v.1 + v.2 → (v.2 : ℕ) < u.2 := by
  induction A generalizing a b B with
  | nil =>
    intro u hu v hv e
    obtain rfl : u = a := by simpa [verts] using hu
    rwa [eq_start hB hv (by omega)]
  | cons e A ih =>
    intro u hu v hv huv
    rcases List.mem_cons.mp hu with rfl | hu'
    · rwa [eq_start hB hv (by omega)]
    have du := (diagonal hA.2 hu').1
    have se := step e
    rw [hA.1] at se
    cases B with
    | nil =>
      obtain rfl : v = b := by simpa [verts] using hv
      omega
    | cons f B =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · omega
      have sf := step f
      rw [hB.1] at sf
      have ne : (grid N n).tgt e ≠ (grid N n).tgt f := fun h =>
        disj (List.mem_cons_of_mem _ (start_mem _ A))
          (h ▸ List.mem_cons_of_mem _ (start_mem _ B))
      have ne' : (((grid N n).tgt e).2 : ℕ) ≠ ((grid N n).tgt f).2 := fun h =>
        ne (Prod.ext (Fin.ext (by omega)) (Fin.ext h))
      exact ih hA.2 hB.2 (by omega) (by omega)
        (fun w hw hw' => disj (List.mem_cons_of_mem _ hw) (List.mem_cons_of_mem _ hw'))
        u hu' v hv' huv

variable (m : ℕ)

/-- The first step of the upper walk, from `(0,0)` to `(0,1)`. -/
def firstUp : Edge (m+1) (m+1) := .inr (0, 0)
/-- The first step of the lower walk, from `(0,0)` to `(1,0)`. -/
def firstRight : Edge (m+1) (m+1) := .inl (0, 0)
/-- The last step of the upper walk, from `(n-1,n)` to `(n,n)`, where `n = m+1`. -/
def lastRight : Edge (m+1) (m+1) := .inl (Fin.last m, Fin.last (m+1))
/-- The last step of the lower walk, from `(n,n-1)` to `(n,n)`. -/
def lastUp : Edge (m+1) (m+1) := .inr (Fin.last (m+1), Fin.last m)

/-- `a₁ = (0,1)` and `a₂ = (1,0)`. -/
def starts : Fin 2 → Point (m+1) (m+1) := ![(0, 1), (1, 0)]
/-- `b₁ = (n-1,n)` and `b₂ = (n,n-1)`. -/
def ends : Fin 2 → Point (m+1) (m+1) :=
  ![((Fin.last m).castSucc, Fin.last (m+1)), (Fin.last (m+1), (Fin.last m).castSucc)]

/-- Put the first and the last steps back. -/
def extend (f : Fin 2 → List (Edge (m+1) (m+1))) :
    List (Edge (m+1) (m+1)) × List (Edge (m+1) (m+1)) :=
  (firstUp m :: (f 0 ++ [lastRight m]), firstRight m :: (f 1 ++ [lastUp m]))

lemma extend_injective : Function.Injective (extend m) := by
  intro f g h
  simp only [extend, Prod.mk.injEq, List.cons.injEq, true_and, List.append_cancel_right_eq] at h
  funext i
  fin_cases i
  exacts [h.1, h.2]

variable {m}

/-- A walk with its first and its last step taken off. -/
lemma isPath_ends {a b : Point N n} {e l : Edge N n} {x : List (Edge N n)} :
    IsPath (grid N n) a b (e :: (x ++ [l])) ↔ (grid N n).src e = a ∧ (grid N n).tgt l = b ∧
      IsPath (grid N n) ((grid N n).tgt e) ((grid N n).src l) x := by
  simp only [IsPath, isPath_append]
  constructor
  · rintro ⟨h, v, hx, rfl, h'⟩; exact ⟨h, h', hx⟩
  · rintro ⟨h, h', hx⟩; exact ⟨h, _, hx, rfl, h'⟩

lemma mem_ends {a v : Point N n} {e l : Edge N n} {x : List (Edge N n)}
    (hx : IsPath (grid N n) ((grid N n).tgt e) ((grid N n).src l) x) :
    v ∈ verts (grid N n) a (e :: (x ++ [l])) ↔
      v = a ∨ v ∈ verts (grid N n) ((grid N n).tgt e) x ∨ v = (grid N n).tgt l := by
  have := end_mem hx
  simp only [verts, List.mem_cons, mem_verts_append hx, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | rfl | h) <;> tauto
  · tauto

lemma exists_ends {p : List (Edge (m+1) (m+1))}
    (h : IsPath (grid (m+1) (m+1)) (corner _) (opposite _) p) : ∃ e x l, p = e :: (x ++ [l]) := by
  have len := path_measure h
  simp at len
  rcases p with _ | ⟨e, p⟩
  · simp at len
  rcases List.eq_nil_or_concat p with rfl | ⟨x, l, rfl⟩
  · simp at len; omega
  · exact ⟨e, x, l, by simp⟩

/-- A step from `(0,0)` that ends higher than
another one goes upwards and the other one to the right. -/
lemma first_steps {e f : Edge (m+1) (m+1)} (he : (grid _ _).src e = corner (m+1))
    (hf : (grid _ _).src f = corner (m+1))
    (h : (((grid _ _).tgt f).2 : ℕ) < ((grid _ _).tgt e).2) : e = firstUp m ∧ f = firstRight m := by
  rcases e with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases f with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
    simp only [grid, firstUp, firstRight, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      false_and, and_false] at he hf h ⊢ <;> omega

/-- The same for the last steps, by the heights at which they begin. -/
lemma last_steps {e f : Edge (m+1) (m+1)} (he : (grid _ _).tgt e = opposite (m+1))
    (hf : (grid _ _).tgt f = opposite (m+1))
    (h : (((grid _ _).src f).2 : ℕ) < ((grid _ _).src e).2) : e = lastRight m ∧ f = lastUp m := by
  rcases e with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases f with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
    simp [grid, lastUp, lastRight, Prod.ext_iff, Fin.ext_iff] at he hf h ⊢ <;> omega

open scoped Classical in
/-- The pairs of paths `a₁ → b₁`, `a₂ → b₂` without a common vertex. -/
noncomputable def inner (m : ℕ) : Finset (Fin 2 → List (Edge (m+1) (m+1))) :=
  {f ∈ Fintype.piFinset fun i => paths acyclic (starts m i) (ends m i) |
    Apart (grid _ _) (starts m) f}

lemma mem_inner {f : Fin 2 → List (Edge (m+1) (m+1))} : f ∈ inner m ↔
    (IsPath (grid _ _) ((grid _ _).tgt (firstUp m)) ((grid _ _).src (lastRight m)) (f 0) ∧
      IsPath (grid _ _) ((grid _ _).tgt (firstRight m)) ((grid _ _).src (lastUp m)) (f 1)) ∧
    List.Disjoint (verts (grid _ _) ((grid _ _).tgt (firstUp m)) (f 0))
      (verts (grid _ _) ((grid _ _).tgt (firstRight m)) (f 1)) := by
  classical
  rw [inner, mem_filter]
  simp only [Fintype.mem_piFinset, mem_paths, Fin.forall_fin_two, Apart]
  refine and_congr Iff.rfl ⟨fun h => h.1.2 (by decide), fun h => ⟨⟨?_, fun _ => h⟩, fun _ => ?_, ?_⟩⟩
  · exact fun h => (h rfl).elim
  · exact h.symm
  · exact fun h => (h rfl).elim

/-- The first and the last steps are determined, and what is left are two paths that do not
meet. -/
lemma pairs_eq : pairs (m+1) = (inner m).image (extend m) := by
  classical
  ext ⟨p, q⟩
  simp only [pairs, mem_filter, mem_product, mem_paths, mem_image, mem_inner]
  constructor
  · rintro ⟨⟨hp, hq⟩, common, above⟩
    obtain ⟨e, x, l, rfl⟩ := exists_ends hp
    obtain ⟨f, y, k, rfl⟩ := exists_ends hq
    obtain ⟨e0, l0, hx⟩ := isPath_ends.mp hp
    obtain ⟨f0, k0, hy⟩ := isPath_ends.mp hq
    have se := step e
    have sf := step f
    have sl := step l
    have sk := step k
    rw [e0] at se; rw [f0] at sf; rw [l0] at sl; rw [k0] at sk
    simp only [Fin.val_zero, Fin.val_last] at se sf sl sk
    -- a common vertex of the inner parts would be a corner, but it lies on a diagonal between
    have disj : List.Disjoint (verts (grid _ _) ((grid _ _).tgt e) x)
        (verts (grid _ _) ((grid _ _).tgt f) y) := by
      intro v hv hv'
      have d := diagonal hx hv
      rcases (common v).mp ⟨(mem_ends hx).mpr (.inr (.inl hv)),
        (mem_ends hy).mpr (.inr (.inl hv'))⟩ with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_last] at d <;> omega
    have strict : ∀ u ∈ verts (grid _ _) ((grid _ _).tgt e) x,
        ∀ v ∈ verts (grid _ _) ((grid _ _).tgt f) y,
        (u.1 : ℕ) + u.2 = v.1 + v.2 → (v.2 : ℕ) < u.2 := by
      intro u hu v hv huv
      have le : (v.2 : ℕ) ≤ u.2 := above u ((mem_ends hx).mpr (.inr (.inl hu))) v
        ((mem_ends hy).mpr (.inr (.inl hv))) huv
      refine lt_of_le_of_ne le fun h => disj hu ?_
      rwa [show u = v from Prod.ext (Fin.ext (by omega)) (Fin.ext h.symm)]
    obtain ⟨rfl, rfl⟩ := first_steps e0 f0
      (strict _ (start_mem _ _) _ (start_mem _ _) (by omega))
    obtain ⟨rfl, rfl⟩ := last_steps l0 k0 (strict _ (end_mem hx) _ (end_mem hy) (by omega))
    exact ⟨![x, y], ⟨⟨hx, hy⟩, disj⟩, rfl⟩
  · rintro ⟨f, ⟨⟨h0, h1⟩, disj⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have t1 : (grid _ _).tgt (lastRight m) = opposite (m+1) := by simp [grid, lastRight]
    have t2 : (grid _ _).tgt (lastUp m) = opposite (m+1) := by simp [grid, lastUp]
    refine ⟨⟨isPath_ends.mpr ⟨rfl, t1, h0⟩, isPath_ends.mpr ⟨rfl, t2, h1⟩⟩, fun v => ?_, ?_⟩
    · rw [mem_ends h0, mem_ends h1, t1, t2]
      have := @disj v
      tauto
    · intro u hu v hv huv
      rw [mem_ends h0, t1] at hu
      rw [mem_ends h1, t2] at hv
      have := u.1.isLt
      have := v.1.isLt
      have := v.2.isLt
      rw [Fin.le_def]
      rcases hu with rfl | hu | rfl
      · simp only [Fin.val_zero] at huv ⊢; omega
      · rcases hv with rfl | hv | rfl
        · simp
        · exact (stays_above h0 h1 (by simp [grid, firstUp, firstRight])
            (by simp [grid, firstUp, firstRight]) disj u hu v hv huv).le
        · simp at huv ⊢; omega
      · simp; omega

/-- A path from `a₁` to `b₂` always meets a path from `a₂` to `b₁`. -/
lemma crossed {A B : List (Edge (m+1) (m+1))}
    (hA : IsPath (grid _ _) (starts m 0) (ends m 1) A)
    (hB : IsPath (grid _ _) (starts m 1) (ends m 0) B) :
    ¬ List.Disjoint (verts (grid _ _) (starts m 0) A) (verts (grid _ _) (starts m 1) B) := by
  intro disj
  have := stays_above hA hB (by simp [starts]) (by simp [starts]) disj _ (end_mem hA) _ (end_mem hB)
    (by simp [ends]; omega)
  simp [ends] at this

/-! ### Step 2 -/

/-- There are `(r+s).choose r` paths with `r` steps to the right and `s` steps upwards. The count
goes by the first step. -/
lemma card_paths (r s : ℕ) (p q : Point N n) (h1 : (q.1 : ℕ) = p.1 + r)
    (h2 : (q.2 : ℕ) = p.2 + s) : (paths acyclic p q).card = (r + s).choose r := by
  classical
  induction hk : r + s generalizing r s p with
  | zero =>
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
    obtain rfl : p = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [show paths acyclic p p = {[]} from ?_]; · simp
    ext es
    rw [mem_paths, mem_singleton]
    exact ⟨acyclic p es, fun h => h ▸ rfl⟩
  | succ k ih =>
    -- the paths that begin with a given edge
    have first : ∀ (e : Edge N n) (es), (grid N n).src e = p →
        (e :: es ∈ paths acyclic p q ↔ es ∈ paths acyclic ((grid N n).tgt e) q) := by
      intro e es h; simp [mem_paths, IsPath, h]
    have e0 : [] ∉ paths acyclic p q := fun h => by
      have := path_measure ((mem_paths _).mp h)
      simp only [List.length_nil] at this
      omega
    -- the paths that begin with a step to the right, and the others
    let P : List (Edge N n) → Prop := fun es => ∃ e es', es = .inl e :: es'
    rw [← card_filter_add_card_filter_not P]
    have right : ({es ∈ paths acyclic p q | P es}).card = if r = 0 then 0 else k.choose (r-1) := by
      split_ifs with hr
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro _ h ⟨e, es, rfl⟩
        obtain ⟨rfl, h₂⟩ := (mem_paths _).mp h
        have := (path_heights h₂).1
        simp only [grid, Sum.elim_inl, Fin.val_succ, Fin.val_castSucc] at this h1
        omega
      · let e : Edge N n := .inl (⟨p.1, by omega⟩, p.2)
        rw [← ih (r-1) s ((grid N n).tgt e) (by simp [grid, e]; omega) (by simpa [grid, e] using h2)
          (by omega), ← card_image_of_injective (paths acyclic ((grid N n).tgt e) q)
          (List.cons_injective (a := e))]
        congr 1
        ext es
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨h, d, es, rfl⟩
          obtain rfl : d = (⟨p.1, by omega⟩, p.2) := by
            have := ((mem_paths _).mp h).1
            simp [grid, Prod.ext_iff, Fin.ext_iff] at this ⊢
            exact this
          exact ⟨es, (first e es rfl).mp h, rfl⟩
        · rintro ⟨es, h, rfl⟩
          exact ⟨(first e es rfl).mpr h, _, es, rfl⟩
    have up : ({es ∈ paths acyclic p q | ¬ P es}).card = if s = 0 then 0 else k.choose r := by
      split_ifs with hs
      · rw [card_eq_zero, filter_eq_empty_iff]
        rintro (_ | ⟨e | e, es⟩) h
        · exact (e0 h).elim
        · exact fun h' => h' ⟨e, es, rfl⟩
        · obtain ⟨rfl, h₂⟩ := (mem_paths _).mp h
          have : ((grid N n).tgt (.inr e)).2 ≤ q.2 := (path_heights h₂).2.1
          simp only [grid, Sum.elim_inr, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at this h2
          omega
      · let e : Edge N n := .inr (p.1, ⟨p.2, by omega⟩)
        rw [← ih r (s-1) ((grid N n).tgt e) (by simpa [grid, e] using h1) (by simp [grid, e]; omega)
          (by omega), ← card_image_of_injective (paths acyclic ((grid N n).tgt e) q)
          (List.cons_injective (a := e))]
        congr 1
        ext es
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨h, h'⟩
          rcases es with _ | ⟨d | d, es⟩
          · exact (e0 h).elim
          · exact (h' ⟨d, es, rfl⟩).elim
          obtain rfl : d = (p.1, ⟨p.2, by omega⟩) := by
            have := ((mem_paths _).mp h).1
            simp [grid, Prod.ext_iff, Fin.ext_iff] at this ⊢
            exact this
          exact ⟨es, (first e es rfl).mp h, rfl⟩
        · rintro ⟨es, h, rfl⟩
          exact ⟨(first e es rfl).mpr h, by rintro ⟨_, _, h⟩; simp [e] at h⟩
    rw [right, up]
    rcases r with _ | r
    · simp [show s ≠ 0 by omega]
    rcases s with _ | s
    · obtain rfl : r = k := by omega
      simp
    · simp [Nat.choose_succ_succ]

/-- x.comb.tableaux.two-walkers.solution. The number of pairs of walks from `(0,0)` to `(n,n)` with
only the first and the last point in common, where the first walk is the upper one. -/
theorem certificate (n : ℕ) (hn : 2 ≤ n) :
    ((pairs n).card : ℤ) = ((2*n-2).choose (n-1) : ℤ)^2 - ((2*n-2).choose n : ℤ)^2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pairs_eq, card_image_of_injective _ (extend_injective m)]
  have lgv := det_eq_sum_apart (fun _ => (1 : ℤ)) (starts m) (ends m)
    (acyclic (N := m+1) (n := m+1))
  have perms : (univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  rw [perms, sum_pair (by decide)] at lgv
  have none : (Fintype.piFinset fun i => paths acyclic (starts m i)
      (ends m ((swap 0 1 : Perm (Fin 2)) i))).filter (Apart (grid _ _) (starts m)) = ∅ := by
    refine filter_eq_empty_iff.mpr fun f hf ap => ?_
    simp only [Fintype.mem_piFinset, mem_paths, Fin.forall_fin_two, swap_apply_left,
      swap_apply_right] at hf
    exact crossed hf.1 hf.2 (ap 0 1 (by decide))
  rw [none, Matrix.det_fin_two] at lgv
  simp only [Matrix.of_apply, weight, List.map_const', List.prod_replicate, one_pow, prod_const_one,
    sum_const, nsmul_eq_mul, mul_one, Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
    Perm.one_apply, card_empty, Nat.cast_zero, mul_zero, add_zero] at lgv
  rw [card_paths m m _ _ (by simp [starts, ends]) (by simp [starts, ends]; omega),
    card_paths m m _ _ (by simp [starts, ends]; omega) (by simp [starts, ends]),
    card_paths (m+1) (m-1) _ _ (by simp [starts, ends]) (by simp [starts, ends]; omega),
    card_paths (m-1) (m+1) _ _ (by simp [starts, ends]; omega) (by simp [starts, ends])] at lgv
  have symm : (m - 1 + (m + 1)).choose (m - 1) = (m + 1 + (m - 1)).choose (m + 1) := by
    rw [Nat.choose_symm_add, add_comm]
  rw [symm, show m + 1 + (m - 1) = 2 * (m+1) - 2 by omega, show m + m = 2 * (m+1) - 2 by omega]
    at lgv
  rw [show m + 1 - 1 = m from rfl, sq, sq, lgv]
  rfl

end Arche.Lessons.TableauxAndPaths.TwoWalkers
