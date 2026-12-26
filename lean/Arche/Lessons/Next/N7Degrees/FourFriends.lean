import Arche.Lessons.CharPoly.Minimal
import Arche.Lessons.Next.N7Degrees.Fifty

/-!
# Four neighbours each, no triangles and no squares: at least nineteen vertices

The spaces `W` and `U` of the prose are given by bases, and the adjacency matrix acts on them by the
matrices `onW` and `onU`.
-/

open SimpleGraph Finset Matrix Polynomial
namespace Arche.Lessons.Next.N7Degrees.FourFriends

open Arche.Lessons.Graphs.Moore (ShortFree)
open Arche.Lessons.Graphs.Friendship (entry rows)
open Fifty (NoShortCycle shortFree)

/-! ### Matrices with an irreducible quadratic equation -/

section Power

lemma no_square_13 : ¬ IsSquare (1 + 4 * 3 : ℚ) := by
  rw [show (1 + 4 * 3 : ℚ) = (13 : ℕ) by norm_num, Rat.isSquare_natCast_iff]
  decide +kernel

lemma no_square_17 : ¬ IsSquare (1 + 4 * 4 : ℚ) := by
  rw [show (1 + 4 * 4 : ℚ) = (17 : ℕ) by norm_num, Rat.isSquare_natCast_iff]
  decide +kernel

/-- The polynomial `λ² + λ - c`. -/
noncomputable def quad (c : ℚ) : ℚ[X] := X ^ 2 + X - C c

lemma quad_monic (c : ℚ) : (quad c).Monic := by unfold quad; monicity!

lemma quad_natDegree (c : ℚ) : (quad c).natDegree = 2 := by unfold quad; compute_degree!

/-- If the discriminant `1 + 4c` is no rational square, there is no rational zero, and the
polynomial is irreducible. -/
lemma quad_irreducible {c : ℚ} (h : ¬ IsSquare (1 + 4 * c)) : Irreducible (quad c) := by
  refine ((quad_monic c).irreducible_iff_roots_eq_zero_of_degree_le_three
    (quad_natDegree c).ge (by rw [quad_natDegree]; norm_num)).mpr ?_
  refine Multiset.eq_zero_of_forall_notMem fun x hx => h ⟨2 * x + 1, ?_⟩
  have := (mem_roots'.mp hx).2
  simp only [quad, IsRoot.def, eval_sub, eval_add, eval_pow, eval_X, eval_C] at this
  linear_combination -4 * this

/-- If `M² + M - c = 0` and `λ² + λ - c` is irreducible, then the characteristic polynomial of `M` is
a power of it. So `M` has an even size `2k`, and its trace is `-k`. -/
lemma power {n : Type*} [Fintype n] [DecidableEq n] {c : ℚ} (h : ¬ IsSquare (1 + 4 * c))
    (M : Matrix n n ℚ) (eq : M * M + M = c • 1) :
    ∃ k : ℕ, M.charpoly = quad c ^ k ∧ Fintype.card n = 2 * k ∧ M.trace = -k := by
  have irr := quad_irreducible h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, M.charpoly = quad c ^ k := by
    let N := reindexAlgEquiv ℚ ℚ (Fintype.equivFin n) M
    have zero : aeval N (quad c) = 0 := by
      have : aeval M (quad c) = 0 := by
        simp [quad, sq, eq, Algebra.algebraMap_eq_smul_one]
      rw [show aeval N (quad c) = reindexAlgEquiv ℚ ℚ (Fintype.equivFin n) (aeval M (quad c)) from
        aeval_algHom_apply (reindexAlgEquiv ℚ ℚ (Fintype.equivFin n)).toAlgHom M _, this, map_zero]
    have same : N.charpoly = M.charpoly := charpoly_reindex _ _
    have dvd := (CharPoly.Minimal.minimal N).2.1.trans (pow_dvd_pow_of_dvd (minpoly.dvd ℚ N zero) _)
    obtain ⟨k, -, hk⟩ := (dvd_prime_pow irr.prime _).mp dvd
    exact ⟨k, same ▸ eq_of_monic_of_associated N.charpoly_monic ((quad_monic c).pow k) hk⟩
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← M.charpoly_natDegree_eq_dim, hk, natDegree_pow, quad_natDegree, mul_comm]
  · have next : (quad c).nextCoeff = 1 := by
      rw [nextCoeff_of_natDegree_pos (by rw [quad_natDegree]; norm_num), quad_natDegree]
      simp [quad, coeff_X]
    rw [trace_eq_neg_charpoly_nextCoeff, hk, (quad_monic c).nextCoeff_pow, next]
    simp

end Power

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Step 1 -/

/-- `y` is a stranger of `x`: a different vertex, no neighbour, and without a common neighbour. -/
def Stranger (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G.Adj x y ∧ ∀ u, ¬ (G.Adj x u ∧ G.Adj y u)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Stranger.symm {x y : V} (h : Stranger G x y) : Stranger G y x :=
  ⟨h.1.symm, fun a => h.2.1 a.symm, fun u a => h.2.2 u a.symm⟩

/-- The number of common neighbours, and one more for two neighbours. -/
def near (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ :=
  #{u ∈ G.neighborFinset x | G.Adj y u} + if G.Adj x y then 1 else 0

omit [DecidableEq V] in
/-- Because there is no cycle of length `3` or `4`, a vertex `y ≠ x` is reached from `x` in at most
one way with one or two edges. -/
lemma near_le (free : ShortFree G) {x y : V} (ne : x ≠ y) : near G x y ≤ 1 := by
  unfold near
  split_ifs with e
  · rw [filter_eq_empty_iff.mpr fun u hu yu => free.1 x y u e (by simpa using hu) yu]
    simp
  · rw [add_zero, card_le_one]
    intro u hu v hv
    simp only [mem_filter, mem_neighborFinset] at hu hv
    exact free.2 x y u v ne hu.1 hu.2 hv.1 hv.2

omit [DecidableEq V] in
lemma near_eq_zero {x y : V} (ne : x ≠ y) : near G x y = 0 ↔ Stranger G x y := by
  simp [near, Stranger, ne, filter_eq_empty_iff, and_comm]

/-- The `4` neighbours and the `4 · 3` vertices behind them. -/
lemma sum_near (r : G.IsRegularOfDegree 4) (x : V) : ∑ y ∈ univ.erase x, near G x y = 4 + 4 * 3 := by
  have all : ∑ y, near G x y = 20 := by
    have a := rows G ℕ r 2 x
    have b := rows G ℕ r 1 x
    simp only [sq, entry, Nat.cast_id] at a
    simp only [pow_one, adjMatrix_apply, Nat.cast_id] at b
    simp only [near, sum_add_distrib, a, b]
    norm_num
  have self : near G x x = 4 := by
    have := r x
    rw [← card_neighborFinset_eq_degree] at this
    simp only [near, G.irrefl, ite_false, add_zero]
    rwa [filter_true_of_mem fun u hu => by simpa using hu]
  have := add_sum_erase univ (near G x) (mem_univ x)
  omega

open scoped Classical in
/-- Step 1. There are at least `17` vertices, and `x` has exactly `n - 17` strangers. -/
lemma strangers (r : G.IsRegularOfDegree 4) (free : ShortFree G) (x : V) :
    #{y | Stranger G x y} + 17 = Fintype.card V := by
  have split := card_filter_add_card_filter_not (s := univ.erase x) (Stranger G x)
  have one : #{y ∈ univ.erase x | ¬ Stranger G x y} = 16 := by
    rw [show 16 = 4 + 4 * 3 from rfl, ← sum_near r x, card_filter]
    refine sum_congr rfl fun y hy => ?_
    have ne := (ne_of_mem_erase hy).symm
    have le := near_le free ne
    have zero := near_eq_zero (G := G) ne
    split_ifs with h
    · exact (zero.mpr h).symm
    · have := mt zero.mp h
      omega
  have same : filter (Stranger G x) (univ.erase x) = filter (Stranger G x) univ := by
    ext y
    simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
    exact fun h => h.1.symm
  rw [same, one, card_erase_of_mem (mem_univ x), card_univ] at split
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have fin : #{y | Stranger G x y} = #(filter (Stranger G x) univ) := by congr!
  omega

open scoped Classical in
/-- `A² + A - 3I` has the entry `0` at the strangers and `1` everywhere else. -/
lemma equation (r : G.IsRegularOfDegree 4) (free : ShortFree G) (x y : V) :
    (G.adjMatrix ℚ * G.adjMatrix ℚ) x y + G.adjMatrix ℚ x y - (if x = y then 3 else 0) =
      1 - if Stranger G x y then 1 else 0 := by
  by_cases e : x = y
  · subst e
    rw [adjMatrix_mul_self_apply_self, r x]
    simp [Stranger]
    norm_num
  · have a : (G.adjMatrix ℚ * G.adjMatrix ℚ) x y + G.adjMatrix ℚ x y = near G x y := by
      rw [entry, adjMatrix_apply, near]
      push_cast
      rfl
    have le := near_le free e
    have zero := near_eq_zero (G := G) e
    rw [a, ite_eq_right e]
    split_ifs with s
    · simp [zero.mpr s]
    · have : near G x y = 1 := by have := mt zero.mp s; omega
      simp [this]

omit [DecidableEq V] in
lemma row (r : G.IsRegularOfDegree 4) (x : V) : ∑ y, G.adjMatrix ℚ x y = 4 := by
  classical simpa using rows G ℚ r 1 x

/-! ### Step 2 -/

/-- The matrix of `A` on the space `W` of the vectors with the sum `0`, in the basis of the vectors
`e_y - e_o` with `y ≠ o`: the entry at `x` of `A (e_y - e_o)`. -/
def onW (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) : Matrix {x // x ≠ o} {x // x ≠ o} ℚ :=
  .of fun x y => G.adjMatrix ℚ x y - G.adjMatrix ℚ x o

omit [DecidableEq V] in
/-- Step 2. There are not `17` vertices. -/
lemma not_seventeen (r : G.IsRegularOfDegree 4) (free : ShortFree G) (n : Fintype.card V = 17) :
    False := by
  classical
  obtain ⟨o⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have none (x y : V) : ¬ Stranger G x y := by
    have := strangers r free x
    have : #{y | Stranger G x y} = 0 := by omega
    exact fun h => (filter_eq_empty_iff.mp (card_eq_zero.mp this)) (mem_univ y) h
  have total (f : V → ℚ) : ∑ x : {x // x ≠ o}, f x = ∑ x, f x - f o := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ o) f]
    have : ∑ x : {x // ¬ x ≠ o}, f x = f o := by
      rw [Fintype.sum_eq_single ⟨o, by simp⟩]
      exact fun x hx => (hx (Subtype.ext (not_not.mp x.2))).elim
    rw [this]; ring
  have dim : Fintype.card {x // x ≠ o} = 16 := by
    have := total fun _ => 1
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, n] at this
    have : (Fintype.card {x // x ≠ o} : ℚ) = 16 := by rw [this]; norm_num
    exact_mod_cast this
  have eq : onW G o * onW G o + onW G o = (3 : ℚ) • 1 := by
    ext x y
    have sq : (onW G o * onW G o) x y = (G.adjMatrix ℚ * G.adjMatrix ℚ) x y -
        (G.adjMatrix ℚ * G.adjMatrix ℚ) x o := by
      simp only [Matrix.mul_apply, onW, of_apply]
      rw [total fun z => (G.adjMatrix ℚ x z - G.adjMatrix ℚ x o) *
        (G.adjMatrix ℚ z y - G.adjMatrix ℚ z o), sub_self, zero_mul, sub_zero]
      have col (y : V) : ∑ z, G.adjMatrix ℚ z y = 4 := by
        rw [← row r y]
        exact sum_congr rfl fun z _ => by simp [G.adj_comm]
      simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, col]
      ring
    have a := equation r free x.1 y
    have b := equation r free x.1 o
    rw [ite_eq_right (none _ _)] at a b
    rw [ite_eq_right x.2] at b
    rw [Matrix.add_apply, sq, Matrix.smul_apply, Matrix.one_apply]
    simp only [onW, of_apply, Subtype.ext_iff, smul_eq_mul]
    split_ifs at a ⊢ <;> linarith
  obtain ⟨k, -, hk, tr⟩ := power no_square_13 _ eq
  -- the trace of `A` is `0`, and it is `4` more than the trace on `W`
  have tr' : (onW G o).trace = -4 := by
    simp only [Matrix.trace, diag_apply, onW, of_apply]
    rw [total fun x => G.adjMatrix ℚ x x - G.adjMatrix ℚ x o, sum_sub_distrib]
    have := row r o
    simp only [adjMatrix_apply, G.adj_comm o] at this
    simp [this]
  rw [tr'] at tr
  have : k = 8 := by omega
  subst this
  norm_num at tr

/-! ### Step 3 -/

/-- The matrix of `A` on the space `U` of the vectors with opposite entries at `x` and `s x`, in the
basis of the vectors `e_y - e_{s y}`, where `y` runs through one vertex of each pair. -/
def onU (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → V) (R : V → Prop) :
    Matrix {x // R x} {x // R x} ℚ :=
  .of fun x y => G.adjMatrix ℚ x y - G.adjMatrix ℚ x (s y)

omit [DecidableEq V] in
/-- Step 3. There are not `18` vertices. -/
lemma not_eighteen (r : G.IsRegularOfDegree 4) (free : ShortFree G) (n : Fintype.card V = 18) :
    False := by
  classical
  have ex (x : V) : ∃ x', ∀ y, Stranger G x y ↔ y = x' := by
    have := strangers r free x
    obtain ⟨x', h⟩ := card_eq_one.mp (show #{y | Stranger G x y} = 1 by omega)
    exact ⟨x', fun y => by simpa using Finset.ext_iff.mp h y⟩
  choose s hs using ex
  have inv (x : V) : s (s x) = x := ((hs _ _).mp ((hs x _).mpr rfl).symm).symm
  have ne (x : V) : x ≠ s x := ((hs x _).mpr rfl).1
  -- `P` exchanges `x` and `s x`; `A² + A - 3I = J - P`
  let A := G.adjMatrix ℚ
  let J : Matrix V V ℚ := .of fun _ _ => 1
  let P : Matrix V V ℚ := .of fun x y => if y = s x then 1 else 0
  have main : A * A + A - (3 : ℚ) • 1 = J - P := by
    ext x y
    have := equation r free x y
    simp only [hs] at this
    simpa [A, J, P, Matrix.one_apply] using this
  have AJ : A * J = J * A := by
    ext x y
    have := row r y
    simp only [adjMatrix_apply, G.adj_comm y] at this
    have := row r x
    simp_all [A, J, Matrix.mul_apply]
  have AP : A * P = P * A := by
    have : P = J - (A * A + A - (3 : ℚ) • 1) := by rw [main]; abel
    rw [this]
    simp only [mul_sub, sub_mul, mul_add, add_mul, AJ, mul_assoc, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul]
  have swap (x y : V) : A (s x) y = A x (s y) := by
    have := congrFun (congrFun AP x) y
    have e (z : V) : y = s z ↔ z = s y := ⟨fun h => by rw [h, inv], fun h => by rw [h, inv]⟩
    simpa [P, Matrix.mul_apply, e] using this.symm
  -- one vertex of each of the nine pairs
  let e := Fintype.equivFin V
  let R (x : V) : Prop := e x < e (s x)
  have other (x : V) : ¬ R x ↔ R (s x) := by
    have := e.injective.ne (ne x)
    simp only [R, inv]
    omega
  have total (f : V → ℚ) : ∑ x, f x = ∑ x : {x // R x}, (f x + f (s x)) := by
    rw [← Fintype.sum_subtype_add_sum_subtype R f, sum_add_distrib]
    congr 1
    exact Fintype.sum_equiv ⟨fun x => ⟨s x, (other _).mp x.2⟩,
      fun x => ⟨s x, (other _).mpr (by rw [inv]; exact x.2)⟩,
      fun x => Subtype.ext (inv _), fun x => Subtype.ext (inv _)⟩ _ _ fun x => by simp [inv]
  have dim : Fintype.card {x // R x} = 9 := by
    have := total fun _ => 1
    simp only [sum_const, card_univ, nsmul_eq_mul, n] at this
    have : (Fintype.card {x // R x} : ℚ) = 9 := by push_cast at this; linarith
    exact_mod_cast this
  have eq : onU G s R * onU G s R + onU G s R = (4 : ℚ) • 1 := by
    ext x y
    have sq : (onU G s R * onU G s R) x y = (A * A) x y - (A * A) x (s y) := by
      simp only [Matrix.mul_apply, onU, of_apply]
      rw [total, total, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      change (A x z - A x (s z)) * (A z y - A z (s y)) = _
      rw [swap z y, swap z (s y), inv]
      ring
    have a := congrFun (congrFun main x) y
    have b := congrFun (congrFun main x) (s y)
    have xy : x.1 ≠ s y := fun h => (other y).mpr (h ▸ x.2) y.2
    have yx : y.1 ≠ s x := fun h => (other x).mpr (h ▸ y.2) x.2
    have c : s y = s x ↔ x = y :=
      ⟨fun h => Subtype.ext (by rw [← inv x, ← h, inv]), fun h => by rw [h]⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J, P,
      of_apply, smul_eq_mul, ite_eq_right xy, ite_eq_right yx, c, ← Subtype.ext_iff] at a b
    rw [Matrix.add_apply, sq, Matrix.smul_apply, Matrix.one_apply]
    change _ + (A x y - A x (s y)) = _
    simp only [smul_eq_mul]
    split_ifs at a b ⊢ <;> linarith
  obtain ⟨k, -, hk, -⟩ := power no_square_17 _ eq
  omega

end Graph

/-- x.comb.degrees.four-friends.solution: a finite graph with at least one vertex, in which every
vertex has the degree `4` and which has no cycles of length `3` or `4`, has at least `19` vertices. -/
theorem fourFriends {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : G.IsRegularOfDegree 4)
    (free : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4) :
    19 ≤ Fintype.card V := by
  classical
  have short := shortFree (show NoShortCycle G from free)
  have := strangers r short (Classical.arbitrary V)
  by_contra less
  rcases (by omega : Fintype.card V = 17 ∨ Fintype.card V = 18) with n | n
  · exact not_seventeen r short n
  · exact not_eighteen r short n

end Arche.Lessons.Next.N7Degrees.FourFriends
