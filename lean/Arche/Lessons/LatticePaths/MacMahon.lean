import Arche.Lessons.TableauxAndPaths.JacobiTrudiGrid
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

namespace Arche.Lessons.LatticePaths.MacMahon
open Finset TableauxAndPaths.Paths TableauxAndPaths.JacobiTrudiGrid

/-! ### Step 1: plane partitions and disjoint paths -/

variable {a b c : ℕ}

/-- The plane partitions in the `a × b × c` box. The indices of the array begin with `0`. -/
def PlanePartition (a b c : ℕ) := {π : Fin a → Fin b → ℕ // (∀ i j, π i j ≤ c) ∧
  (∀ i i' j, i ≤ i' → π i' j ≤ π i j) ∧ ∀ i j j', j ≤ j' → π i j' ≤ π i j}

/-- The outlines of the layers. `h t j` is the height of the step number `j` to the right in the
outline of the diagram `{(i, j) | π i j ≥ t+1}`, which hangs from the top of the rectangle: below
this step are the places of the column `j` that do not belong to the diagram. The outlines go up,
and the outline of a higher layer is never below that of a lower layer. -/
def Outlines (a b c : ℕ) := {h : Fin c → Fin b → ℕ // (∀ t j, h t j ≤ a) ∧
  (∀ t j j', j ≤ j' → h t j ≤ h t j') ∧ ∀ t t' j, t ≤ t' → h t j ≤ h t' j}

/-- An initial segment of `0, …, n-1` is described by its size. -/
lemma initial {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (h : ∀ i i', i ≤ i' → P i' → P i)
    (i : Fin n) : (i : ℕ) < #{i | P i} ↔ P i := by
  constructor
  · intro lt
    by_contra no
    have : ({i | P i} : Finset (Fin n)) ⊆ Iio i := fun k hk => by
      rw [mem_filter] at hk
      exact mem_Iio.mpr (not_le.mp fun le => no (h _ _ le hk.2))
    have := card_le_card this
    rw [Fin.card_Iio] at this
    omega
  · intro yes
    have : Iic i ⊆ ({i | P i} : Finset (Fin n)) := fun k hk =>
      mem_filter.mpr ⟨mem_univ _, h _ _ (mem_Iic.mp hk) yes⟩
    have := card_le_card this
    rw [Fin.card_Iic] at this
    omega

lemma card_below {n m : ℕ} (h : m ≤ n) : #{i : Fin n | (i : ℕ) < m} = m := by
  rw [Fin.card_filter_val_lt, min_eq_right h]

/-- A plane partition is given by its layers, and nested diagrams by their outlines. -/
def layers (a b c : ℕ) : PlanePartition a b c ≃ Outlines a b c where
  toFun π := ⟨fun t j => a - #{i | (t : ℕ) < π.1 i j}, fun _ _ => Nat.sub_le _ _,
    fun t j j' le => Nat.sub_le_sub_left (card_le_card (monotone_filter_right _
      fun i _ h => lt_of_lt_of_le h (π.2.2.2 i j j' le))) _,
    fun t t' j le => Nat.sub_le_sub_left (card_le_card (monotone_filter_right _
      fun i _ h => lt_of_le_of_lt (Fin.le_def.mp le) h)) _⟩
  invFun h := ⟨fun i j => #{t | (i : ℕ) + h.1 t j < a},
    fun i j => (card_le_univ _).trans (Fintype.card_fin c).le,
    fun i i' j le => card_le_card (monotone_filter_right _
      fun t _ l => by have := Fin.le_def.mp le; omega),
    fun i j j' le => card_le_card (monotone_filter_right _
      fun t _ l => by have := h.2.2.1 t j j' le; omega)⟩
  left_inv π := by
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    have key : ∀ t : Fin c, (i : ℕ) + (a - #{i | (t : ℕ) < π.1 i j}) < a ↔ (t : ℕ) < π.1 i j :=
      fun t => by
        rw [← initial (fun i => (t : ℕ) < π.1 i j)
          (fun i i' le h => h.trans_le (π.2.2.1 i i' j le)) i]
        have := (card_le_univ ({i | (t : ℕ) < π.1 i j} : Finset (Fin a))).trans
          (Fintype.card_fin a).le
        have := i.2
        omega
    simp only [key]
    exact card_below (π.2.1 i j)
  right_inv h := by
    refine Subtype.ext (funext fun t => funext fun j => ?_)
    have key : ∀ i : Fin a, (t : ℕ) < #{t | (i : ℕ) + h.1 t j < a} ↔ (i : ℕ) < a - h.1 t j :=
      fun i => by
        rw [initial (fun t => (i : ℕ) + h.1 t j < a)
          (fun t t' le l => by have := h.2.2.2 t t' j le; omega) t]
        omega
    simp only [key]
    rw [card_below (Nat.sub_le _ _), Nat.sub_sub_self (h.2.1 t j)]

/-- `A_t = (-t, t)`, moved to the right by `c`. Here `t` runs over `0, …, c-1`. -/
def A (a b c : ℕ) (t : Fin c) : Point (c+b) (a+c) := (⟨c - t, by omega⟩, ⟨t, by omega⟩)
/-- `B_t = (b-t, a+t)`, moved to the right by `c`. -/
def B (a b c : ℕ) (t : Fin c) : Point (c+b) (a+c) := (⟨c - t + b, by omega⟩, ⟨a + t, by omega⟩)

/-- The families of disjoint paths `p_t` from `A_t` to `B_t` with steps to the right and up. -/
def Family (a b c : ℕ) := {p : Fin c → List (Edge (c+b) (a+c)) //
  (∀ t, IsPath (grid _ _) (A a b c t) (B a b c t) (p t)) ∧ Apart (grid _ _) (A a b c) p}

/-- The heights of the steps to the right of the moved path. -/
lemma heights_ofFn {t : Fin c} {es : List (Edge (c+b) (a+c))}
    (h : IsPath (grid _ _) (A a b c t) (B a b c t) es) :
    ∃ H : Fin b → Fin (a+c+1), heights es = List.ofFn H ∧
      (∀ j j', j ≤ j' → H j ≤ H j') ∧ ∀ j, (t : ℕ) ≤ H j ∧ (H j : ℕ) ≤ a+t := by
  obtain ⟨h1, -, h3, h4⟩ := path_heights h
  have len : (heights es).length = b := by simp only [A, B] at h1; omega
  refine ⟨fun j => (heights es)[j], List.ext_getElem (by simpa using len) (by simp),
    fun j j' le => ?_, fun j => ?_⟩
  · rcases le.eq_or_lt with rfl | lt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp h3 _ _ _ _ lt
  · exact h4 _ (List.getElem_mem _)

/-- Over the abscissa reached after `k` steps to the right the path occupies the heights from that
of the step before to that of the step after. -/
lemma mem_path {t : Fin c} {es : List (Edge (c+b) (a+c))}
    (h : IsPath (grid _ _) (A a b c t) (B a b c t) es) {H : Fin b → Fin (a+c+1)}
    (hH : heights es = List.ofFn H) (v : Point (c+b) (a+c)) :
    v ∈ verts (grid _ _) (A a b c t) es ↔ ∃ k ≤ b, (v.1 : ℕ) = c - t + k ∧ (t : ℕ) ≤ v.2 ∧
      (v.2 : ℕ) ≤ a + t ∧ (∀ j : Fin b, (j : ℕ) < k → H j ≤ v.2) ∧
      ∀ j : Fin b, k ≤ j → v.2 ≤ H j := by
  rw [mem_verts h, hH, List.length_ofFn]
  refine exists_congr fun k => and_congr_right fun hk => and_congr Iff.rfl <|
    and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr ?_ ?_
  · simp only [List.mem_take_iff_getElem, List.getElem_ofFn, List.length_ofFn]
    exact ⟨fun h j hj => h _ ⟨j, by omega, rfl⟩, fun h y ⟨j, hj, e⟩ => e ▸ h _ (by simp; omega)⟩
  · simp only [List.mem_drop_iff_getElem, List.getElem_ofFn, List.length_ofFn]
    exact ⟨fun h j hj => h _ ⟨j - k, by omega, by congr 1; ext; simp; omega⟩,
      fun h y ⟨j, hj, e⟩ => e ▸ h _ (by simp)⟩

/-- Moved paths without a common point: the original ones do not cross. For `t` and `t+1` take the
first column in which the order is wrong; there the two moved paths have a common point. -/
lemma order_of_apart {p : Fin c → List (Edge (c+b) (a+c))}
    (hp : ∀ t, IsPath (grid _ _) (A a b c t) (B a b c t) (p t))
    (ap : Apart (grid _ _) (A a b c) p) {H : Fin c → Fin b → Fin (a+c+1)}
    (hH : ∀ t, heights (p t) = List.ofFn (H t)) (mono : ∀ t j j', j ≤ j' → H t j ≤ H t j')
    (bd : ∀ (t : Fin c) j, (t : ℕ) ≤ H t j ∧ (H t j : ℕ) ≤ a+t)
    (s t : Fin c) (st : (t : ℕ) = s+1) (j : Fin b) : H s j < H t j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_contra no
    rw [not_lt] at no
    have no' := Fin.le_def.mp no
    have := bd s j
    have := bd t j
    let v : Point (c+b) (a+c) := (⟨c - s + j, by omega⟩, H t j)
    refine ap s t (fun e => by rw [e] at st; omega) (a := v) ?_ ?_
    · refine (mem_path (hp s) (hH s) v).mpr ⟨j, j.2.le, rfl, by simp only [v]; omega,
        by simp only [v]; omega, fun j' lt => ?_, fun j' le => no.trans (mono s j j' le)⟩
      exact (ih j' lt).le.trans (mono t j' j (Fin.le_def.mpr (le_of_lt lt)))
    · exact (mem_path (hp t) (hH t) v).mpr ⟨j+1, j.2, by simp only [v]; omega,
        by simp only [v]; omega, by simp only [v]; omega,
        fun j' lt => mono t j' j (Fin.le_def.mpr (by omega)),
        fun j' le => mono t j j' (Fin.le_def.mpr (by omega))⟩

/-- Original paths that do not cross: the moved ones have no common point. -/
lemma apart_of_order {p : Fin c → List (Edge (c+b) (a+c))}
    (hp : ∀ t, IsPath (grid _ _) (A a b c t) (B a b c t) (p t))
    {H : Fin c → Fin b → Fin (a+c+1)} (hH : ∀ t, heights (p t) = List.ofFn (H t))
    (order : ∀ s t, s < t → ∀ j, H s j < H t j) : Apart (grid _ _) (A a b c) p := by
  have main : ∀ s t, s < t → ∀ v, v ∈ verts (grid _ _) (A a b c s) (p s) →
      v ∈ verts (grid _ _) (A a b c t) (p t) → False := by
    intro s t lt v hs ht
    have lt' := Fin.lt_def.mp lt
    obtain ⟨k, hk, e, -, -, -, hi⟩ := (mem_path (hp s) (hH s) v).mp hs
    obtain ⟨k', hk', e', -, -, lo, -⟩ := (mem_path (hp t) (hH t) v).mp ht
    have := t.2
    have kk : k < k' := by omega
    let j : Fin b := ⟨k, by omega⟩
    exact absurd (order s t lt j) (not_lt.mpr ((lo j kk).trans (hi j le_rfl)))
  intro s t ne v hs ht
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact main s t lt v hs ht
  · exact main t s lt v ht hs

/-- The bijection of the first step, second half: outlines and families of disjoint paths. -/
lemma move : Nat.card (Outlines a b c) = Nat.card (Family a b c) := by
  have ex : ∀ h : Outlines a b c, ∃ p : Family a b c, ∀ t, heights (p.1 t) =
      List.ofFn fun j => ⟨h.1 t j + t, by have := h.2.1 t j; omega⟩ := by
    intro h
    have one : ∀ t, ∃ es, IsPath (grid _ _) (A a b c t) (B a b c t) es ∧ heights es =
        List.ofFn fun j => ⟨h.1 t j + t, by have := h.2.1 t j; omega⟩ := by
      intro t
      refine exists_path _ ?_ _ _ (by simp [A, B]) (by simp [A, B]) ?_
      · rw [List.pairwise_ofFn]
        exact fun i j lt => Fin.le_def.mpr (by
          have := h.2.2.1 t i j lt.le
          simp only; omega)
      · intro y hy
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
        have := h.2.1 t j
        simp only [A, B, Fin.mk_le_mk]
        omega
    choose p hp hH using one
    refine ⟨⟨p, hp, apart_of_order hp hH fun s t lt j => Fin.lt_def.mpr ?_⟩, hH⟩
    have := h.2.2.2 s t j lt.le
    have := Fin.lt_def.mp lt
    simp only; omega
  choose f hf using ex
  refine Nat.card_eq_of_bijective f ⟨fun h h' e => ?_, fun p => ?_⟩
  · refine Subtype.ext (funext fun t => funext fun j => ?_)
    have := List.ofFn_injective ((hf h t).symm.trans ((congrArg (fun p : Family a b c =>
      heights (p.1 t)) e).trans (hf h' t)))
    have := congrArg Fin.val (congrFun this j)
    simpa using this
  · choose H hH mono bd using fun t => heights_ofFn (p.2.1 t)
    have near := order_of_apart p.2.1 p.2.2 hH mono bd
    have far : ∀ d : ℕ, ∀ s t : Fin c, (t : ℕ) = s + d → ∀ j, (H s j : ℕ) + d ≤ H t j := by
      intro d
      induction d with
      | zero => intro s t e j; rw [show t = s from Fin.ext e]; simp
      | succ d ih =>
        intro s t e j
        have h1 := ih s ⟨s+d, by omega⟩ rfl j
        have h2 := Fin.lt_def.mp (near ⟨s+d, by omega⟩ t (by simp only; omega) j)
        omega
    let h : Outlines a b c := ⟨fun t j => H t j - t, fun t j => by have := bd t j; simp only; omega,
      fun t j j' le => by have := Fin.le_def.mp (mono t j j' le); simp only; omega,
      fun t t' j le => by
        simp only
        have := Fin.le_def.mp le
        have := far (t' - t : ℕ) t t' (by omega) j
        omega⟩
    refine ⟨h, Subtype.ext (funext fun t => path_unique ((f h).2.1 t) (p.2.1 t) ?_)⟩
    rw [hf, hH]
    congr 1
    funext j
    have := bd t j
    exact Fin.ext (by simp only [h]; omega)

/-- Step 1: the plane partitions correspond to the families of disjoint paths. -/
theorem step1 : Nat.card (PlanePartition a b c) = Nat.card (Family a b c) :=
  (Nat.card_congr (layers a b c)).trans move

/-! ### Step 2: the determinant -/

/-- A path with `u` steps to the right and `v` steps up is given by the heights of the steps to the
right. -/
lemma card_paths {N n u v : ℕ} (p q : Point N n) (hu : (p.1 : ℕ) + u = q.1)
    (hv : (p.2 : ℕ) + v = q.2) : #(paths (acyclic (N := N) (n := n)) p q) = (u+v).choose v := by
  have := q.2.2
  let f : Fin (n+1) → Fin (v+1) := fun y => ⟨min (y - p.2) v, by omega⟩
  let g : Fin (v+1) → Fin (n+1) := fun y => ⟨p.2 + y, by omega⟩
  have gf : ∀ es, IsPath (grid N n) p q es → ((heights es).map f).map g = heights es := by
    intro es h
    rw [List.map_map]
    refine (List.map_congr_left fun y hy => ?_).trans (List.map_id _)
    have h1 := Fin.le_def.mp ((path_heights h).2.2.2 y hy).1
    have h2 := Fin.le_def.mp ((path_heights h).2.2.2 y hy).2
    exact Fin.ext (by simp only [Function.comp, f, g, id]; omega)
  have fg : ∀ y, f (g y) = y := fun y => Fin.ext (by simp only [f, g]; omega)
  have sorted : ∀ es, IsPath (grid N n) p q es → ((heights es).map f).Pairwise (· ≤ ·) :=
    fun es h => List.pairwise_map.mpr ((path_heights h).2.2.1.imp fun {x y} le => by
      have := Fin.le_def.mp le
      exact Fin.le_def.mpr (by simp only [f]; omega))
  rw [show u+v = Fintype.card (Fin (v+1)) + u - 1 by simp; omega, ← Nat.choose_symm_of_eq_add
    (show Fintype.card (Fin (v+1)) + u - 1 = u + v by simp; omega), ← Sym.card_sym_eq_choose,
    ← Nat.card_eq_finsetCard, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun es => (⟨((heights es.1).map f : List (Fin (v+1))), by
    have := (path_heights ((mem_paths _).mp es.2)).1
    simp; omega⟩ : Sym (Fin (v+1)) u)) ⟨fun es es' e => ?_, fun s => ?_⟩
  · have h := (mem_paths _).mp es.2
    have h' := (mem_paths _).mp es'.2
    refine Subtype.ext (path_unique h h' ?_)
    rw [← gf _ h, ← gf _ h', (Multiset.coe_eq_coe.mp (Subtype.mk.inj e)).eq_of_pairwise
      (fun _ _ _ _ => le_antisymm) (sorted _ h) (sorted _ h')]
  · have card : (s.val.sort (· ≤ ·)).length = u := by rw [Multiset.length_sort]; exact s.2
    obtain ⟨es, h, e⟩ := exists_path ((s.val.sort (· ≤ ·)).map g)
      (List.pairwise_map.mpr ((Multiset.pairwise_sort _ _).imp fun {x y} le => by
        have := Fin.le_def.mp le
        exact Fin.le_def.mpr (by simp only [g]; omega))) p q
      (by simp only [List.length_map]; omega) (Fin.le_def.mpr (by omega)) (fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
        exact ⟨Fin.le_def.mpr (by simp only [g]; omega), Fin.le_def.mpr (by simp only [g]; omega)⟩)
    refine ⟨⟨es, (mem_paths _).mpr h⟩, Subtype.ext ?_⟩
    have : (heights es).map f = s.val.sort (· ≤ ·) := by
      rw [e, List.map_map, show f ∘ g = id from funext fg, List.map_id]
    exact (congrArg _ this).trans (Multiset.sort_eq _ _)

/-- Two paths that begin on one line `x + y = const` and change their order have a common point. -/
lemma keep_order {N n : ℕ} {p q p' q' : Point N n} {es es' : List (Edge N n)}
    (h : IsPath (grid N n) p q es) (h' : IsPath (grid N n) p' q' es') (len : es.length = es'.length)
    (line : (p.1 : ℕ) + p.2 = p'.1 + p'.2) (lt : (p'.1 : ℕ) < p.1)
    (dis : List.Disjoint (verts (grid N n) p es) (verts (grid N n) p' es')) :
    (q'.1 : ℕ) < q.1 := by
  induction es generalizing p p' es' with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp len.symm
    obtain rfl : p = q := h
    obtain rfl : p' = q' := h'
    exact lt
  | cons e es ih =>
    cases es' with
    | nil => simp at len
    | cons e' es' =>
      obtain ⟨s, h⟩ := h
      obtain ⟨s', h'⟩ := h'
      have ne : (grid N n).tgt e ≠ (grid N n).tgt e' := fun eq =>
        dis (List.mem_cons_of_mem _ (start_mem _ _))
          (List.mem_cons_of_mem _ (eq ▸ start_mem _ _))
      have step : ∀ (e : Edge N n) (p : Point N n), (grid N n).src e = p →
          (((grid N n).tgt e).1 : ℕ) + ((grid N n).tgt e).2 = p.1 + p.2 + 1 ∧
          (p.1 : ℕ) ≤ ((grid N n).tgt e).1 ∧ (((grid N n).tgt e).1 : ℕ) ≤ p.1 + 1 := by
        rintro (e | e) p rfl <;> simp [grid] <;> omega
      have s1 := step e p s
      have s2 := step e' p' s'
      refine ih h h' (by simpa using len) (by omega) ?_ fun v hv hv' =>
        dis (List.mem_cons_of_mem _ hv) (List.mem_cons_of_mem _ hv')
      by_contra no
      exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- So only the identity occurs. -/
lemma only_one {σ : Equiv.Perm (Fin c)} {p : Fin c → List (Edge (c+b) (a+c))}
    (hp : ∀ t, IsPath (grid _ _) (A a b c t) (B a b c (σ t)) (p t))
    (ap : Apart (grid _ _) (A a b c) p) : σ = 1 := by
  have mono : StrictMono σ := fun s t lt => by
    have lt' := Fin.lt_def.mp lt
    have := keep_order (hp s) (hp t) (by
        have h1 := path_measure (hp s)
        have h2 := path_measure (hp t)
        simp only [A, B] at h1 h2; omega)
      (by simp only [A]; omega) (by simp only [A]; omega) (ap s t lt.ne)
    simp only [B] at this
    exact Fin.lt_def.mpr (by omega)
  exact Equiv.ext fun t => DFunLike.congr_fun (Subsingleton.elim
    (mono.orderIsoOfSurjective σ σ.surjective) (OrderIso.refl _)) t

/-- `binom(a+b, a+j-i)`, which is `0` for `i > a+j`. -/
def binomial (a b i j : ℕ) : ℚ := if i ≤ a+j then (a+b).choose (a+j-i) else 0

/-- Step 2: the number of plane partitions is a determinant. -/
theorem step2 (a b c : ℕ) : (Nat.card (PlanePartition a b c) : ℚ) =
    (Matrix.of fun i j : Fin c => binomial a b i j).det := by
  classical
  have entries : (Matrix.of fun i j : Fin c => binomial a b i j) = Matrix.of fun i j =>
      ∑ p ∈ paths (acyclic (N := c+b) (n := a+c)) (A a b c i) (B a b c j),
        weight (fun _ => (1 : ℚ)) p := by
    ext i j
    simp only [Matrix.of_apply, weight, List.map_const', List.prod_replicate, one_pow, sum_const,
      nsmul_eq_mul, mul_one, binomial]
    have none : ¬ ((i : ℕ) ≤ a+j ∧ (j : ℕ) ≤ b+i) →
        #(paths (acyclic (N := c+b) (n := a+c)) (A a b c i) (B a b c j)) = 0 := fun no => by
      refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun es h => no ?_)
      obtain ⟨h1, h2, -⟩ := path_heights ((mem_paths _).mp h)
      have h2 := Fin.le_def.mp h2
      simp only [A, B] at h1 h2
      omega
    split_ifs with h1
    · by_cases h2 : (j : ℕ) ≤ b+i
      · rw [card_paths (u := b+i-j) (v := a+j-i) _ _ (by simp only [A, B]; omega)
          (by simp only [A, B]; omega), show b+i-j+(a+j-i) = a+b by omega]
      · rw [none (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    · rw [none (by omega), Nat.cast_zero]
  rw [entries, det_eq_sum_apart, sum_eq_single 1, step1]
  · simp only [weight, List.map_const', List.prod_replicate, one_pow, prod_const_one, sum_const,
      nsmul_eq_mul, mul_one, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
      Equiv.Perm.one_apply]
    rw [← Nat.card_eq_finsetCard]
    refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_))
    simp [mem_paths]
  · intro σ _ ne
    rw [sum_eq_zero, mul_zero]
    intro q hq
    obtain ⟨hq, aq⟩ := mem_filter.mp hq
    exact (ne (only_one (fun i => (mem_paths _).mp (Fintype.mem_piFinset.mp hq i)) aq)).elim
  · simp

/-! ### Step 3: a general determinant

The variables `A_2, …, A_n`, `B_2, …, B_n` of the prose are `A 1, …, A (n-1)`, `B 1, …, B (n-1)`. -/
section General
open Polynomial Matrix
variable {R : Type*} [CommRing R] (n : ℕ) (A B : ℕ → R)

/-- The entries of the column `j`, as polynomials in `-X_i`. -/
noncomputable def column (j : ℕ) : R[X] :=
  (∏ t ∈ Ioo j n, (C (A t) - X)) * ∏ t ∈ Ioc 0 j, (C (B t) - X)

lemma eval_column (j : ℕ) (y : R) :
    (column n A B j).eval y = (∏ t ∈ Ioo j n, (A t - y)) * ∏ t ∈ Ioc 0 j, (B t - y) := by
  simp [column, eval_prod]

/-- The degree is at most `n-1`. -/
lemma degree_column (j : Fin n) : (column n A B j).natDegree < n := by
  have one : ∀ a : R, (C a - X).natDegree ≤ 1 := fun a =>
    (natDegree_sub_le _ _).trans (by simp [natDegree_X_le])
  have h1 := (natDegree_prod_le (Ioo (j : ℕ) n) fun t => C (A t) - X).trans
    (sum_le_card_nsmul _ _ 1 fun t _ => one _)
  have h2 := (natDegree_prod_le (Ioc 0 (j : ℕ)) fun t => C (B t) - X).trans
    (sum_le_card_nsmul _ _ 1 fun t _ => one _)
  have := natDegree_mul_le (p := ∏ t ∈ Ioo (j : ℕ) n, (C (A t) - X))
    (q := ∏ t ∈ Ioc 0 (j : ℕ), (C (B t) - X))
  simp only [Nat.card_Ioo, Nat.card_Ioc, smul_eq_mul] at h1 h2
  have := j.2
  rw [column]
  omega

/-- The polynomial `K`, which does not contain the variables `X_i`. -/
noncomputable def K : R := (of fun i j : Fin n => (column n A B j).coeff i).det

/-- As a function of `X_1, …, X_n` the determinant vanishes for `X_i = X_j` and has the degree at
most `n-1` in each variable. So it is the product of the differences times `K`. -/
lemma vandermonde_mul_K (y : Fin n → R) :
    (of fun i j : Fin n => (column n A B j).eval (y i)).det =
      (∏ i, ∏ j ∈ Ioi i, (y j - y i)) * K n A B := by
  rw [← det_vandermonde, K, ← det_mul]
  congr 1
  ext i j
  refine Eq.trans ?_ (Matrix.mul_apply (M := vandermonde y)
    (N := of fun i j : Fin n => (column n A B j).coeff i)).symm
  rw [of_apply, eval_eq_sum_range' (degree_column n A B j), ← Fin.sum_univ_eq_sum_range
    fun k => (column n A B j).coeff k * y i ^ k]
  exact sum_congr rfl fun k _ => by rw [of_apply, vandermonde_apply, mul_comm]

/-- To find `K` put `X_i = -A_i`. The matrix is then triangular. This needs that the differences
`A_j - A_i` can be cancelled. -/
lemma K_eq_of_ne [IsDomain R] (inj : Function.Injective A) :
    K n A B = ∏ i : Fin n, ∏ t ∈ Ioc 0 (i : ℕ), (B t - A i) := by
  have key := vandermonde_mul_K n A B fun i => A i
  rw [det_of_isUpperTriangular] at key
  · simp only [of_apply, eval_column, prod_mul_distrib] at key
    have e : ∀ i : Fin n, ∏ t ∈ Ioo (i : ℕ) n, (A t - A i) = ∏ j ∈ Ioi i, (A j - A i) := by
      intro i
      refine (prod_bij (fun (j : Fin n) _ => (j : ℕ)) ?_ ?_ ?_ ?_).symm
      · exact fun j hj => mem_Ioo.mpr ⟨Fin.lt_def.mp (mem_Ioi.mp hj), j.2⟩
      · exact fun j _ k _ h => Fin.ext h
      · exact fun t ht => ⟨⟨t, (mem_Ioo.mp ht).2⟩,
          mem_Ioi.mpr (Fin.lt_def.mpr (mem_Ioo.mp ht).1), rfl⟩
      · exact fun _ _ => rfl
    simp only [e] at key
    refine (mul_left_cancel₀ (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj h =>
      ?_) key).symm
    exact (mem_Ioi.mp hj).ne' (Fin.ext (inj (sub_eq_zero.mp h)))
  · intro i j (lt : j < i)
    rw [of_apply, eval_column, prod_eq_zero (mem_Ioo.mpr ⟨Fin.lt_def.mp lt, i.2⟩) (sub_self _),
      zero_mul]

/-- For variables the differences can be cancelled. The result for variables gives the result for
all values in all commutative rings. -/
lemma K_eq : K n A B = ∏ i : Fin n, ∏ t ∈ Ioc 0 (i : ℕ), (B t - A i) := by
  let A' : ℕ → MvPolynomial (ℕ ⊕ ℕ) ℤ := fun t => .X (.inl t)
  let B' : ℕ → MvPolynomial (ℕ ⊕ ℕ) ℤ := fun t => .X (.inr t)
  let φ : MvPolynomial (ℕ ⊕ ℕ) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim A B)
  have hA : ∀ t, φ (A' t) = A t := fun t => by simp [φ, A']
  have hB : ∀ t, φ (B' t) = B t := fun t => by simp [φ, B']
  have h := congrArg φ (K_eq_of_ne n A' B' fun s t e => by
    simpa using MvPolynomial.X_injective e)
  simp only [map_prod, map_sub, hA, hB] at h
  rw [← h, K, K, RingHom.map_det]
  congr 1
  ext i j
  simp only [of_apply, RingHom.mapMatrix_apply, map_apply]
  rw [← coeff_map]
  congr 1
  simp [column, Polynomial.map_prod, hA, hB]

/-- Step 3: the determinant for variables `X_i`, `A_t` and `B_t`, that is, for all elements of all
commutative rings. -/
theorem step3 (X : Fin n → R) :
    (of fun i j : Fin n => (∏ t ∈ Ioo (j : ℕ) n, (X i + A t)) *
      ∏ t ∈ Ioc 0 (j : ℕ), (X i + B t)).det =
    (∏ i, ∏ j ∈ Ioi i, (X i - X j)) * ∏ i : Fin n, ∏ t ∈ Ioc 0 (i : ℕ), (B t - A i) := by
  have h := vandermonde_mul_K n A B fun i => -X i
  simp only [eval_column, sub_neg_eq_add, neg_add_eq_sub] at h
  rw [← K_eq, ← h]
  congr 1
  ext i j
  simp only [of_apply, add_comm]
end General

/-! ### Step 4: evaluation -/

lemma upper {a i j n : ℕ} (h : i ≤ a+j) (hj : j < n) :
    ((a+j-i).factorial : ℚ) * ∏ t ∈ Ioo j n, ((a : ℚ)+t-i) = (a+n-1-i).factorial := by
  have e : ∀ n, Ioo j n = Ico (j+1) n := fun n => by ext; simp
  rw [e]
  induction n, hj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_Ico_succ_top hn, ← mul_assoc, ih, show a+(n+1)-1-i = (a+n-1-i)+1 by omega,
      Nat.factorial_succ, mul_comm]
    rw [show a+n-1-i+1 = a+n-i by omega, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; rfl

lemma lower {b i j : ℕ} (h : j ≤ b+i) :
    ((b+i-j).factorial : ℚ) * ∏ t ∈ Ioc 0 j, ((b : ℚ)+i+1-t) = (b+i).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih (by omega), prod_Ioc_succ_top (Nat.zero_le j), show b+i-j = (b+i-(j+1))+1 by omega,
      Nat.factorial_succ, show b+i-(j+1)+1 = b+i-j by omega, Nat.cast_mul,
      Nat.cast_sub (by omega : j ≤ b+i)]
    push_cast; ring

/-- The binomial coefficient as a factor of the row times the entry of step 3. -/
lemma binomial_eq {a b c i j : ℕ} (hi : i < c) (hj : j < c) : binomial a b i j =
    ((a+b).factorial / ((a+c-1-i).factorial * (b+i).factorial)) *
      ((∏ t ∈ Ioo j c, ((a : ℚ)+t-i)) * ∏ t ∈ Ioc 0 j, ((b : ℚ)+i+1-t)) := by
  rw [binomial]
  split_ifs with h
  · by_cases h' : j ≤ b+i
    · have u := upper h hj
      have l := lower h'
      have ch := Nat.choose_mul_factorial_mul_factorial (show a+j-i ≤ a+b by omega)
      rw [show a+b-(a+j-i) = b+i-j by omega] at ch
      have ch : ((a+b).choose (a+j-i) : ℚ) * (a+j-i).factorial * (b+i-j).factorial =
        (a+b).factorial := by exact_mod_cast ch
      rw [← u, ← l, ← ch]
      have p1 : ∏ t ∈ Ioo j c, ((a : ℚ)+t-i) ≠ 0 := fun z => by
        rw [z, mul_zero] at u; exact Nat.factorial_ne_zero _ (by exact_mod_cast u.symm)
      have p2 : ∏ t ∈ Ioc 0 j, ((b : ℚ)+i+1-t) ≠ 0 := fun z => by
        rw [z, mul_zero] at l; exact Nat.factorial_ne_zero _ (by exact_mod_cast l.symm)
      have f1 := Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero (a+j-i))
      have f2 := Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero (b+i-j))
      field_simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), prod_eq_zero (i := b+i+1) (s := Ioc 0 j)
        (mem_Ioc.mpr ⟨by omega, by omega⟩) (by push_cast; ring)]
      simp
  · rw [prod_eq_zero (i := i-a) (s := Ioo j c) (mem_Ioo.mpr ⟨by omega, by omega⟩)
      (by rw [Nat.cast_sub (by omega)]; ring)]
    simp

/-- The sign is the same on both sides of step 3. -/
lemma sign_eq (c : ℕ) : (∏ i : Fin c, (-1 : ℚ) ^ (c-1-(i : ℕ))) *
    ∏ i : Fin c, ∏ j ∈ Ioi i, ((i : ℚ) - (j : ℕ)) = ∏ i : Fin c, ((i : ℕ).factorial : ℚ) := by
  have h : ∀ i : Fin c, (-1 : ℚ) ^ (c-1-(i : ℕ)) * ∏ j ∈ Ioi i, ((i : ℚ) - (j : ℕ)) =
      ∏ j ∈ Ioi i, ((j : ℚ) - (i : ℕ)) := fun i => by
    rw [← Fin.card_Ioi, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  rw [← prod_mul_distrib, prod_congr rfl fun i _ => h i,
    prod_comm' (t' := univ) (s' := fun j => Iio j) (by simp)]
  refine prod_congr rfl fun j _ => ?_
  have : ∀ m : ℕ, ∏ i ∈ range m, ((m : ℚ) - i) = m.factorial := fun m => by
    rw [← Finset.prod_range_reflect, ← Finset.prod_range_add_one_eq_factorial]
    push_cast
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [← this]
  refine prod_bij (fun (i : Fin c) _ => (i : ℕ)) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ fun _ _ => rfl
  · exact fun i hi => mem_range.mpr (Fin.lt_def.mp (mem_Iio.mp hi))
  · exact fun t ht => ⟨⟨t, (mem_range.mp ht).trans j.2⟩,
      mem_Iio.mpr (Fin.lt_def.mpr (mem_range.mp ht)), rfl⟩

/-- Step 4: the value of the determinant of step 2. -/
theorem step4 (a b c : ℕ) : (Matrix.of fun i j : Fin c => binomial a b i j).det =
    ∏ k ∈ range c, ((a+b+k).factorial * k.factorial : ℚ) /
      ((a+k).factorial * (b+k).factorial) := by
  have entries : (Matrix.of fun i j : Fin c => binomial a b i j) = Matrix.of fun i j : Fin c =>
      ((a+b).factorial / ((a+c-1-i).factorial * (b+i).factorial) : ℚ) *
        Matrix.of (fun i j : Fin c => (-1 : ℚ)^(c-1-(j : ℕ)) * Matrix.of (fun i j : Fin c =>
          (∏ t ∈ Ioo (j : ℕ) c, ((i : ℚ) + (-a-t : ℚ))) *
            ∏ t ∈ Ioc 0 (j : ℕ), ((i : ℚ) + (b+1-t : ℚ))) i j) i j := by
    ext i j
    simp only [Matrix.of_apply]
    rw [binomial_eq i.2 j.2, ← mul_assoc ((-1 : ℚ)^_)]
    congr 2
    · rw [show c-1-(j : ℕ) = #(Ioo (j : ℕ) c) by rw [Nat.card_Ioo]; omega, ← prod_const,
        ← prod_mul_distrib]
      exact prod_congr rfl fun t _ => by ring
    · exact prod_congr rfl fun t _ => by ring
  rw [entries, Matrix.det_mul_column, Matrix.det_mul_row,
    step3 c (fun t => (-a-t : ℚ)) (fun t => (b+1-t : ℚ)) (fun i => (i : ℚ)),
    ← mul_assoc (∏ i : Fin c, (-1 : ℚ)^_), sign_eq, ← prod_mul_distrib]
  have third : ∀ i : ℕ, ∏ t ∈ Ioc 0 i, ((b+1-t : ℚ) - (-a-i)) =
      (a+b+i).factorial / (a+b).factorial := fun i => by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm]
    have := lower (b := a+b) (i := i) (j := i) (by omega)
    rw [Nat.add_sub_cancel] at this
    rw [← this]
    congr 1
    exact prod_congr rfl fun t _ => by push_cast; ring
  simp only [third]
  rw [← prod_mul_distrib, Fin.prod_univ_eq_prod_range (fun i =>
    ((a+b).factorial / ((a+c-1-i).factorial * (b+i).factorial) : ℚ) *
      (i.factorial * ((a+b+i).factorial / (a+b).factorial)))]
  have flip : ∏ i ∈ range c, ((a+c-1-i).factorial : ℚ) = ∏ i ∈ range c, ((a+i).factorial : ℚ) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show a+c-1-(c-1-i) = a+i by omega]
  simp only [prod_mul_distrib, prod_div_distrib, flip]
  have z : ∏ i ∈ range c, ((a+b).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The product of the theorem over `j` and then over `i`, for fixed `k`. -/
lemma product (a b k : ℕ) (hk : 1 ≤ k) :
    ∏ i ∈ Icc 1 a, ∏ j ∈ Icc 1 b, ((i+j+k-1 : ℚ) / (i+j+k-2)) =
      ((a+b+(k-1)).factorial * (k-1).factorial : ℚ) /
        ((a+(k-1)).factorial * (b+(k-1)).factorial) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have inner : ∀ i : ℕ, 1 ≤ i → ∀ b : ℕ, ∏ j ∈ Icc 1 b, ((i+j+(k+1 : ℕ)-1 : ℚ) / (i+j+(k+1 : ℕ)-2))
      = (i+b+k) / (i+k) := by
    intro i hi b
    have : (1 : ℚ) ≤ i := by exact_mod_cast hi
    have hik : (i+k : ℚ) ≠ 0 := by positivity
    induction b with
    | zero => simp [hik]
    | succ b ih =>
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), prod_insert (by simp), ih]
      have : (i+b+k : ℚ) ≠ 0 := by positivity
      rw [show (i+(b+1 : ℕ)+(k+1 : ℕ)-2 : ℚ) = i+b+k by push_cast; ring]
      field_simp
      push_cast; ring
  rw [prod_congr rfl fun i hi => inner i (mem_Icc.mp hi).1 b, Nat.add_sub_cancel]
  have fz := fun m => Nat.cast_ne_zero (R := ℚ).mpr (Nat.factorial_ne_zero m)
  induction a with
  | zero => have := fz k; have := fz (b+k); simp; field_simp
  | succ a ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega), prod_insert (by simp), ih,
      show a+1+b+k = (a+b+k)+1 by ring, show a+1+k = (a+k)+1 by ring, Nat.factorial_succ,
      Nat.factorial_succ (a+k)]
    have := fz (a+k)
    have := fz (b+k)
    have : (a+k+1 : ℚ) ≠ 0 := by positivity
    push_cast
    rw [show (a+1+k : ℚ) = a+k+1 by ring]
    field_simp
    ring

/-- comb.paths.macmahon.proof. The number of plane partitions in the `a × b × c` box; for
`a = b = c = 2` it is `20`. -/
theorem macMahon :
    (∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → (Nat.card (PlanePartition a b c) : ℚ) =
      ∏ i ∈ Icc 1 a, ∏ j ∈ Icc 1 b, ∏ k ∈ Icc 1 c, ((i+j+k-1 : ℚ) / (i+j+k-2))) ∧
    Nat.card (PlanePartition 2 2 2) = 20 := by
  have main : ∀ a b c : ℕ, (Nat.card (PlanePartition a b c) : ℚ) =
      ∏ i ∈ Icc 1 a, ∏ j ∈ Icc 1 b, ∏ k ∈ Icc 1 c, ((i+j+k-1 : ℚ) / (i+j+k-2)) := by
    intro a b c
    rw [step2, step4]
    simp only [prod_comm (s := Icc 1 b) (t := Icc 1 c)]
    rw [prod_comm, prod_congr rfl fun k hk => product a b k (mem_Icc.mp hk).1,
      ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    refine prod_congr (by simp) fun k _ => ?_
    simp only [Nat.add_sub_cancel_left]
  refine ⟨fun a b c _ _ _ => main a b c, ?_⟩
  have := main 2 2 2
  norm_num [show Icc 1 2 = {1, 2} by decide] at this
  exact_mod_cast this

end Arche.Lessons.LatticePaths.MacMahon
