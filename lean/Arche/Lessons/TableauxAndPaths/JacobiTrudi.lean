import Arche.Lessons.TableauxAndPaths.JacobiTrudiGrid
import Arche.Lessons.TableauxAndPaths.SchurDefinition

namespace Arche.Lessons.TableauxAndPaths.JacobiTrudi

open Finset Paths JacobiTrudiGrid SchurDefinition Equiv

variable (lam : YoungDiagram) (k n : ℕ)

/-- The beginning `a_i` on the lowest line. The grid has the abscissas `0, …, λ_1+k`. Rows are numbered from `0` and all abscissas are
moved by `k`, so that `a_i` has the abscissa `k-1-i`. -/
def start (i : Fin k) : Point (lam.rowLen 0 + k) n := (⟨k - 1 - i, by omega⟩, 0)

/-- The end `b_j` on the highest line, with the abscissa `λ_j+k-1-j`. -/
def finish (j : Fin k) : Point (lam.rowLen 0 + k) n :=
  (⟨lam.rowLen j + (k - 1 - j), by have := lam.rowLen_anti 0 j (Nat.zero_le _); omega⟩,
    Fin.last n)

variable {lam k n}

/-! ### Step 2: no other permutation -/

lemma perm_eq_one {σ : Perm (Fin k)} {p : Fin k → List (Edge (lam.rowLen 0 + k) n)}
    (hp : ∀ i, IsPath (grid _ n) (start lam k n i) (finish lam k n (σ i)) (p i))
    (ap : Apart (grid _ n) (start lam k n) p) : σ = 1 := by
  by_contra ne
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i < j ∧ σ j < σ i := by
    by_contra! none
    have mono : StrictMono σ := fun i j hij =>
      lt_of_le_of_ne (none i j hij) (σ.injective.ne hij.ne)
    exact ne (Equiv.ext fun i => congrFun ((StrictMono.range_inj_of_wellFoundedLT (g := id) mono strictMono_id).mp
      (by simp)) i)
  -- the path from `a_j` begins to the left and ends to the right
  refine meet (hp j) (hp i) rfl rfl rfl rfl ?_ ?_ (ap j i hij.ne')
  · simp only [start, Fin.mk_lt_mk]; omega
  · have := lam.rowLen_anti (σ j) (σ i) h.le
    simp only [finish, Fin.mk_lt_mk]; omega

/-! ### Step 3: strict columns -/

/-- The entries of row `i`. -/
def row (T : Tableau lam (n+1)) (i : ℕ) : List (Fin (n+1)) :=
  List.ofFn fun c : Fin (lam.rowLen i) =>
    T.entry ⟨(i, c), (lam.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt)⟩

/-- The columns of the array with the rows `r i` increase strictly. -/
def Strict (r : Fin k → List (Fin (n+1))) : Prop :=
  ∀ (i i' : Fin k) (c : ℕ) (h : c < (r i).length) (h' : c < (r i').length), i < i' →
    (r i)[c] < (r i')[c]

lemma mem_take_iff {α : Type*} {l : List α} {c : ℕ} {y : α} :
    y ∈ l.take c ↔ ∃ (d : ℕ) (h : d < l.length), d < c ∧ l[d] = y := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨d, h, e⟩; exact ⟨d, by omega, by omega, e⟩
  · rintro ⟨d, h, h', e⟩; exact ⟨d, by omega, e⟩

lemma mem_drop_iff {α : Type*} {l : List α} {c : ℕ} {y : α} :
    y ∈ l.drop c ↔ ∃ (d : ℕ) (h : d < l.length), c ≤ d ∧ l[d] = y := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨d, h, e⟩; exact ⟨c + d, by omega, by omega, e⟩
  · rintro ⟨d, h, h', e⟩; exact ⟨d - c, by omega, by simpa [Nat.add_sub_cancel' h'] using e⟩

section Family
variable {p : Fin k → List (Edge (lam.rowLen 0 + k) n)}
  (hp : ∀ i, IsPath (grid _ n) (start lam k n i) (finish lam k n i) (p i))
include hp

lemma length_heights (i : Fin k) : (heights (p i)).length = lam.rowLen i := by
  have := (path_heights (hp i)).1
  simp only [start, finish] at this
  omega

lemma weak {i : Fin k} {c d : ℕ} (hd : d < (heights (p i)).length) (h : c ≤ d) :
    (heights (p i))[c] ≤ (heights (p i))[d] := by
  rcases h.lt_or_eq with h | rfl
  · exact List.pairwise_iff_getElem.mp (path_heights (hp i)).2.2.1 c d _ hd h
  · exact le_rfl

/-- If the columns increase strictly, the paths do not meet. -/
lemma apart_of_strict (st : Strict fun i => heights (p i)) :
    Apart (grid _ n) (start lam k n) p := by
  have main : ∀ i i' : Fin k, i < i' → List.Disjoint
      (verts (grid _ n) (start lam k n i) (p i)) (verts (grid _ n) (start lam k n i') (p i')) := by
    intro i i' hi v hv hv'
    obtain ⟨c, hc, hx, -, -, -, up⟩ := (mem_verts (hp i) v).mp hv
    obtain ⟨c', hc', hx', -, -, low, -⟩ := (mem_verts (hp i') v).mp hv'
    have len := length_heights hp i
    have len' := length_heights hp i'
    have anti := lam.rowLen_anti i i' hi.le
    simp only [start] at hx hx'
    -- the lower path arrives here by a later step
    have shift : c < c' := by omega
    have hcl : c < (heights (p i)).length := by omega
    have h1 : v.2 ≤ (heights (p i))[c] := up _ (mem_drop_iff.mpr ⟨c, hcl, le_rfl, rfl⟩)
    have h2 : (heights (p i'))[c'-1] ≤ v.2 :=
      low _ (mem_take_iff.mpr ⟨c'-1, by omega, by omega, rfl⟩)
    have h3 : (heights (p i'))[c] ≤ (heights (p i'))[c'-1] := weak hp _ (by omega)
    exact (st i i' c hcl (show c < (heights (p i')).length by omega) hi).not_ge (h3.trans (h2.trans h1))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact main i j h
  · exact (main j i h).symm

/-- If the paths do not meet, the columns increase strictly. -/
lemma strict_of_apart (ap : Apart (grid _ n) (start lam k n) p) :
    Strict fun i => heights (p i) := by
  -- two rows that follow each other
  have next : ∀ (i i' : Fin k), (i' : ℕ) = i + 1 → ∀ (c : ℕ) (h : c < (heights (p i)).length)
      (h' : c < (heights (p i')).length), (heights (p i))[c] < (heights (p i'))[c] := by
    intro i i' hi c
    induction c with
    | zero =>
      intro h h'
      by_contra! bad
      have x0 : ((start lam k n i).1 : ℕ) = k - 1 - i := rfl
      have x1 : ((start lam k n i').1 : ℕ) = k - 1 - i' := rfl
      refine ap i i' (by rintro rfl; omega) (a := ((start lam k n i).1, (heights (p i'))[0]))
        ((mem_verts (hp i) _).mpr ⟨0, by omega, rfl, Fin.zero_le _, Fin.le_last _, by simp, ?_⟩)
        ((mem_verts (hp i') _).mpr
          ⟨1, by omega, by simp only; omega, Fin.zero_le _, Fin.le_last _, ?_, ?_⟩)
      · intro y hy
        obtain ⟨d, hd, -, rfl⟩ := mem_drop_iff.mp hy
        exact bad.trans (weak hp hd (Nat.zero_le _))
      · intro y hy
        obtain ⟨d, hd, hd', rfl⟩ := mem_take_iff.mp hy
        exact weak hp h' (by omega)
      · intro y hy
        obtain ⟨d, hd, hd', rfl⟩ := mem_drop_iff.mp hy
        exact weak hp hd (Nat.zero_le _)
    | succ c ih =>
      intro h h'
      by_contra! bad
      have before := ih (by omega) (by omega)
      have x0 : ((start lam k n i).1 : ℕ) = k - 1 - i := rfl
      have x1 : ((start lam k n i').1 : ℕ) = k - 1 - i' := rfl
      have x2 := (path_heights (hp i)).1
      have x3 := (finish lam k n i).1.isLt
      refine ap i i' (by rintro rfl; omega)
        (a := (⟨(start lam k n i).1 + (c+1), by omega⟩, (heights (p i'))[c+1]))
        ((mem_verts (hp i) _).mpr
          ⟨c+1, by omega, rfl, Fin.zero_le _, Fin.le_last _, ?_, ?_⟩)
        ((mem_verts (hp i') _).mpr
          ⟨c+2, by omega, by simp only; omega, Fin.zero_le _, Fin.le_last _, ?_, ?_⟩)
      · intro y hy
        obtain ⟨d, hd, hd', rfl⟩ := mem_take_iff.mp hy
        exact (weak hp (by omega) (by omega : d ≤ c)).trans
          (before.le.trans (weak hp h' (by omega)))
      · intro y hy
        obtain ⟨d, hd, hd', rfl⟩ := mem_drop_iff.mp hy
        exact bad.trans (weak hp hd hd')
      · intro y hy
        obtain ⟨d, hd, hd', rfl⟩ := mem_take_iff.mp hy
        exact weak hp h' (by omega)
      · intro y hy
        obtain ⟨d, hd, hd', rfl⟩ := mem_drop_iff.mp hy
        exact weak hp hd (by omega)
  -- and rows further apart
  have far : ∀ (s : ℕ) (i i' : Fin k), (i' : ℕ) = i + 1 + s → ∀ (c : ℕ)
      (h : c < (heights (p i)).length) (h' : c < (heights (p i')).length),
      (heights (p i))[c] < (heights (p i'))[c] := by
    intro s
    induction s with
    | zero => exact fun i i' hi => next i i' hi
    | succ s ih =>
      intro i i' hi c h h'
      let j : Fin k := ⟨i + 1 + s, by omega⟩
      have hj : c < (heights (p j)).length := by
        rw [length_heights hp] at h' ⊢
        exact h'.trans_le (lam.rowLen_anti j i' (by simp only [j]; omega))
      exact (ih i j rfl c h hj).trans (next j i' (by simp only [j]; omega) c hj h')
  exact fun i i' c h h' hi => far (i' - i - 1) i i' (by omega) c h h'

end Family

/-- The rows of a tableau are the heights of a family of paths. -/
lemma exists_family (T : Tableau lam (n+1)) (i : Fin k) :
    ∃ es, IsPath (grid _ n) (start lam k n i) (finish lam k n i) es ∧ heights es = row T i := by
  refine exists_path (row T i) ?_ _ _ ?_ (Fin.zero_le _)
    fun y _ => ⟨Fin.zero_le _, Fin.le_last _⟩
  · rw [row, List.pairwise_ofFn]
    intro c d h
    rw [Fin.le_def, Tableau.entry_val, Tableau.entry_val]
    exact T.val.row_weak h (YoungDiagram.mem_iff_lt_rowLen.mpr d.isLt)
  · simp [row, start, finish, Nat.add_comm]

lemma strict_row (T : Tableau lam (n+1)) : Strict fun i : Fin k => row T i := by
  intro i i' c h h' hi
  simp only [row, List.getElem_ofFn, Fin.lt_def, Tableau.entry_val]
  exact T.val.col_strict hi (YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa [row] using h'))

/-- If there are at most `k` parts, every box lies in one of the first `k` rows. -/
lemma row_lt (hk : lam.rowLens.length ≤ k) {b : ℕ × ℕ} (h : b ∈ lam) : b.1 < k := by
  rw [YoungDiagram.length_rowLens] at hk
  exact (YoungDiagram.mem_iff_lt_colLen.mp
    (lam.up_left_mem le_rfl (Nat.zero_le b.2) h)).trans_le hk

/-- A tableau is determined by its rows. -/
lemma row_injective (hk : lam.rowLens.length ≤ k) {T S : Tableau lam (n+1)}
    (h : ∀ i : Fin k, row T i = row S i) : T = S := by
  refine Tableau.entry_injective (funext fun ⟨⟨i, c⟩, hb⟩ => ?_)
  have hb' := (lam.mem_cells _).mp hb
  exact congrFun (List.ofFn_injective (h ⟨i, row_lt hk hb'⟩))
    ⟨c, YoungDiagram.mem_iff_lt_rowLen.mp hb'⟩

/-- A family of paths that do not meet comes from a tableau. -/
lemma exists_tableau (hk : lam.rowLens.length ≤ k) {p : Fin k → List (Edge (lam.rowLen 0 + k) n)}
    (hp : ∀ i, IsPath (grid _ n) (start lam k n i) (finish lam k n i) (p i))
    (ap : Apart (grid _ n) (start lam k n) p) :
    ∃ T : Tableau lam (n+1), ∀ i : Fin k, row T i = heights (p i) := by
  have st := strict_of_apart hp ap
  have lt : ∀ {b}, b ∈ lam.cells → b.1 < k := fun h => row_lt hk ((lam.mem_cells _).mp h)
  have len : ∀ {b} (h : b ∈ lam.cells), b.2 < (heights (p ⟨b.1, lt h⟩)).length := fun h => by
    rw [length_heights hp]
    exact YoungDiagram.mem_iff_lt_rowLen.mp ((lam.mem_cells _).mp h)
  refine ⟨Tableau.ofEntries (fun b => (heights (p ⟨b.val.1, lt b.2⟩))[b.val.2]'(len b.2))
    (fun i c d hc hd h => weak hp (len hd) h.le)
    (fun i j c hi hj h => st ⟨i, lt hi⟩ ⟨j, lt hj⟩ c (len hi) (len hj) h), fun i => ?_⟩
  refine List.ext_getElem ?_ fun c h h' => ?_
  · rw [length_heights hp]; simp [row]
  · simp [row]

section Weight
open MvPolynomial
variable {R : Type*} [CommRing R]

/-- The product of the weights of the paths is `x^T`. -/
lemma prod_row (hk : lam.rowLens.length ≤ k) (T : Tableau lam (n+1)) :
    ∏ i : Fin k, ((row T i).map (X (R := R))).prod = monomialOf R T := by
  simp only [row, List.map_ofFn, List.prod_ofFn, Function.comp, monomialOf]
  rw [Finset.prod_sigma']
  refine prod_bij (fun s _ => (⟨(s.1, s.2), (lam.mem_cells _).mpr
    (YoungDiagram.mem_iff_lt_rowLen.mpr s.2.isLt)⟩ : lam.cells)) ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · rintro ⟨i, c⟩ _ ⟨j, d⟩ _ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain rfl := Fin.ext h.1
    obtain rfl := Fin.ext h.2
    rfl
  · rintro ⟨⟨i, c⟩, h⟩ _
    have h' := (lam.mem_cells _).mp h
    exact ⟨⟨⟨i, row_lt hk h'⟩, ⟨c, YoungDiagram.mem_iff_lt_rowLen.mp h'⟩⟩, by simp, rfl⟩
  · exact fun _ _ => rfl

variable (R) in
/-- comb.tableaux.jacobi-trudi.proof. For a partition `lam` with at most `k` parts and `m ≥ 1`
variables `s_λ = det (h_{λ_j-j+i})`. -/
theorem jacobi_trudi (lam : YoungDiagram) (k m : ℕ) (hm : 1 ≤ m)
    (hk : lam.rowLens.length ≤ k) :
    schur R lam m =
      (Matrix.of fun i j : Fin k => complete R m ((lam.rowLen j : ℤ) - j + i)).det := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  -- step 1
  have entries : ∀ i j : Fin k, complete R (n+1) ((lam.rowLen j : ℤ) - j + i) =
      ∑ es ∈ paths acyclic (start lam k n i) (finish lam k n j),
        weight (edgeWeight R (lam.rowLen 0 + k) n) es := by
    intro i j
    rw [sum_paths _ _ rfl rfl]
    congr 1
    simp only [start, finish]
    omega
  simp only [entries]
  rw [det_eq_sum_apart]
  -- step 2
  rw [sum_eq_single (1 : Perm (Fin k)) (fun σ _ hσ => ?_) (by simp)]
  swap
  · rw [filter_eq_empty_iff.mpr, sum_empty, mul_zero]
    intro p hp ap
    exact hσ (perm_eq_one (fun i => (mem_paths _).mp (Fintype.mem_piFinset.mp hp i)) ap)
  -- step 3
  simp only [Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Perm.one_apply]
  choose f hf hrow using fun T : Tableau lam (n+1) => fun i : Fin k => exists_family T i
  refine sum_bij (fun T _ => f T) ?_ ?_ ?_ ?_
  · intro T _
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (mem_paths _).mpr (hf T i), ?_⟩
    refine apart_of_strict (hf T) ?_
    simpa only [hrow] using strict_row T
  · intro T _ S _ h
    exact row_injective hk fun i => by rw [← hrow, ← hrow, h]
  · intro p hp
    obtain ⟨hp, ap⟩ := mem_filter.mp hp
    have hp : ∀ i, IsPath _ _ _ _ := fun i => (mem_paths _).mp (Fintype.mem_piFinset.mp hp i)
    obtain ⟨T, hT⟩ := exists_tableau hk hp ap
    exact ⟨T, mem_univ _, funext fun i => path_unique (hf T i) (hp i) (by rw [hrow, hT])⟩
  · intro T _
    simp only [weight_eq, hrow, prod_row hk]
end Weight

end Arche.Lessons.TableauxAndPaths.JacobiTrudi
