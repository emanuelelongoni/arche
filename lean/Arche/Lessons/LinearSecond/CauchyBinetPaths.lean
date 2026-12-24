import Arche.Lessons.TableauxAndPaths.Paths

/-! The Cauchy–Binet formula: the lemma of Lindström, Gessel and Viennot for a graph with a
middle layer. -/

namespace Arche.Lessons.LinearSecond.CauchyBinetPaths
open Finset Equiv Matrix Arche.Lessons.TableauxAndPaths

/-- The vertices `r₁,…,r_m`, `c₁,…,c_n`, `s₁,…,s_m`. -/
inductive Vertex (m n : ℕ) : Type
  | r (i : Fin m)
  | c (l : Fin n)
  | s (j : Fin m)
  deriving Fintype

open Vertex
open scoped Classical
variable {m n : ℕ}

/-- One edge `(i, l)` from each `r i` to each `c l`, one edge `(l, j)` from each `c l` to each
`s j`, and no other. -/
abbrev Edge (m n : ℕ) : Type := Fin m × Fin n ⊕ Fin n × Fin m

/-- The graph with these vertices and edges. -/
def graph (m n : ℕ) : Paths.Graph (Vertex m n) (Edge m n) where
  src := Sum.elim (fun e => r e.1) (fun e => c e.1)
  tgt := Sum.elim (fun e => c e.2) (fun e => s e.2)

/-- The number of the layer, which grows along each edge. -/
def layer : Vertex m n → ℕ
  | r _ => 0
  | c _ => 1
  | s _ => 2

lemma layer_edge (e : Edge m n) : layer ((graph m n).tgt e) = layer ((graph m n).src e) + 1 := by
  rcases e with e | e <;> rfl

/-- There are no directed cycles. -/
lemma acyclic : Paths.Acyclic (graph m n) := by
  have grow (es : List (Edge m n)) : ∀ {x y}, Paths.IsPath (graph m n) x y es →
      layer y = layer x + es.length := by
    induction es with
    | nil => rintro x y rfl; rfl
    | cons e es ih =>
      rintro x y ⟨rfl, h⟩
      rw [ih h, layer_edge, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
  intro v es h
  exact List.eq_nil_of_length_eq_zero (Nat.left_eq_add.mp (grow es h))

/-- The path from `r i` through `c l` to `s j`. -/
def through (i j : Fin m) (l : Fin n) : List (Edge m n) := [.inl (i, l), .inr (l, j)]

lemma through_injective (i j : Fin m) :
    Function.Injective (through i j : Fin n → List (Edge m n)) := fun l l' h => by
  simpa [through] using h

/-- Every path from `r i` to `s j` goes through exactly one middle point. -/
lemma isPath_iff {i j : Fin m} {es : List (Edge m n)} :
    Paths.IsPath (graph m n) (r i) (s j) es ↔ ∃ l, through i j l = es := by
  constructor
  · intro h
    rcases es with _ | ⟨⟨i', l⟩ | e, _ | ⟨e' | ⟨l', j'⟩, _ | ⟨e'' | e'', es⟩⟩⟩ <;>
      simp_all [Paths.IsPath, graph, through]
  · rintro ⟨l, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

/-- The paths from `r i` to `s j` are given by their middle points. -/
lemma paths_eq (i j : Fin m) :
    Paths.paths (acyclic (m := m) (n := n)) (r i) (s j) = univ.image (through i j) := by
  ext es
  simp [Paths.mem_paths, isPath_iff]

lemma verts_through (i j : Fin m) (l : Fin n) :
    Paths.verts (graph m n) (r i) (through i j l) = [r i, c l, s j] := rfl

/-- The family is disjoint exactly if the middle points are different. -/
lemma apart_iff (σ : Perm (Fin m)) (l : Fin m → Fin n) :
    Paths.Apart (graph m n) r (fun i => through i (σ i) (l i)) ↔ Function.Injective l := by
  simp only [Paths.Apart, verts_through]
  constructor
  · intro h i j e
    by_contra ne
    exact h i j ne (a := c (l i)) (by simp) (by simp [e])
  · intro inj i j ne x hi hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl <;> simp_all [inj.eq_iff]

section weights
variable {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)

/-- The weight of an edge. -/
def edge : Edge m n → R := Sum.elim (fun e => A e.1 e.2) (fun e => B e.1 e.2)

lemma weight_through (i j : Fin m) (l : Fin n) :
    Paths.weight (edge A B) (through i j l) = A i l * B l j := by
  simp [Paths.weight, through, edge]

/-- Step 1. The entries of `AB` are the sums of the weights of the paths. -/
lemma product : A * B =
    Matrix.of fun i j => ∑ p ∈ Paths.paths acyclic (r i) (s j), Paths.weight (edge A B) p := by
  ext i j
  rw [Matrix.mul_apply, of_apply, paths_eq, sum_image (through_injective i j).injOn]
  exact sum_congr rfl fun l _ => (weight_through A B i j l).symm

/-- Step 1. The determinant of `AB` as a sum over the families without common vertices, by the
lemma of Lindström, Gessel and Viennot. -/
lemma disjointFamilies : (A * B).det =
    ∑ σ : Perm (Fin m), (Perm.sign σ : ℤ) *
      ∑ p ∈ Fintype.piFinset (fun i => Paths.paths acyclic (r i) (s (σ i)))
        with Paths.Apart (graph m n) r p, ∏ i, Paths.weight (edge A B) (p i) := by
  rw [product A B]
  exact Paths.det_eq_sum_apart (edge A B) r s acyclic

/-- Step 2. The disjoint families for `σ` are given by their different middle points `l_i`. -/
lemma middlePoints (σ : Perm (Fin m)) :
    (∑ p ∈ Fintype.piFinset (fun i => Paths.paths acyclic (r i) (s (σ i)))
        with Paths.Apart (graph m n) r p, ∏ i, Paths.weight (edge A B) (p i)) =
      ∑ l : Fin m → Fin n with Function.Injective l, ∏ i, A i (l i) * B (l i) (σ i) := by
  symm
  refine sum_bij (fun l _ i => through i (σ i) (l i)) ?_ ?_ ?_ ?_
  · intro l hl
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
      (apart_iff σ l).mpr (mem_filter.mp hl).2⟩
    exact (Paths.mem_paths _).mpr (isPath_iff.mpr ⟨_, rfl⟩)
  · exact fun l _ l' _ e => funext fun i => through_injective _ _ (congrFun e i)
  · intro p hp
    obtain ⟨hp, ap⟩ := mem_filter.mp hp
    choose l hl using fun i =>
      isPath_iff.mp ((Paths.mem_paths _).mp (Fintype.mem_piFinset.mp hp i))
    obtain rfl := funext hl
    exact ⟨l, mem_filter.mpr ⟨mem_univ _, (apart_iff σ l).mp ap⟩, rfl⟩
  · exact fun l _ => prod_congr rfl fun i _ => (weight_through A B _ _ _).symm

end weights

/-- The sets `S` of `m` elements of `{1,…,n}`. -/
abbrev Sets (m n : ℕ) := {S : Finset (Fin n) // S.card = m}

/-- The elements of `S` in increasing order. -/
def nth (S : Sets m n) : Fin m ↪o Fin n := S.val.orderEmbOfFin S.property

/-- `m` different middle points are a set `S` together with an order `τ` of its elements. -/
lemma splitMiddle (l : Fin m → Fin n) (inj : Function.Injective l) :
    ∃ (S : Sets m n) (τ : Perm (Fin m)), ∀ i, l i = nth S (τ i) := by
  let S : Sets m n := ⟨univ.image l, by simp [card_image_of_injective _ inj]⟩
  have mem (i) : ∃ k, nth S k = l i := by
    have : l i ∈ Set.range (nth S) := by
      rw [nth, range_orderEmbOfFin]
      exact mem_coe.mpr (mem_image_of_mem l (mem_univ i))
    exact this
  choose f hf using mem
  have hi : Function.Injective f := fun i j e => inj (by rw [← hf, ← hf, e])
  exact ⟨S, .ofBijective f (Finite.injective_iff_bijective.mp hi), fun i => (hf i).symm⟩

lemma set_eq {S T : Sets m n} {τ τ' : Perm (Fin m)} (h : ∀ i, nth S (τ i) = nth T (τ' i)) :
    S = T := by
  have range (S : Sets m n) (τ : Perm (Fin m)) :
      Set.range (fun i => nth S (τ i)) = (S.val : Set (Fin n)) := by
    rw [show (fun i => nth S (τ i)) = nth S ∘ τ from rfl, τ.surjective.range_comp, nth,
      range_orderEmbOfFin]
  apply Subtype.ext
  rw [← coe_inj, ← range S τ, ← range T τ', funext h]

/-- Step 2. The disjoint families give the products of the minors. -/
lemma minors {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) :
    (∑ σ : Perm (Fin m), ((Perm.sign σ : ℤ) : R) *
      ∑ l : Fin m → Fin n with Function.Injective l, ∏ i, A i (l i) * B (l i) (σ i)) =
      ∑ S : Sets m n, (A.submatrix id (nth S)).det * (B.submatrix (nth S) id).det := by
  -- The product of the two determinants is the sum over all `τ` and `π`.
  have dets (S : Sets m n) :
      (A.submatrix id (nth S)).det * (B.submatrix (nth S) id).det =
        ∑ q : Perm (Fin m) × Perm (Fin m),
          (((Perm.sign q.1 : ℤ) : R) * ∏ i, A i (nth S (q.1 i))) *
          (((Perm.sign q.2 : ℤ) : R) * ∏ k, B (nth S k) (q.2 k)) := by
    rw [← det_transpose, ← det_transpose (B.submatrix _ _), det_apply', det_apply',
      sum_mul_sum, ← univ_product_univ, sum_product]
    rfl
  rw [sum_congr rfl fun S _ => dets S, ← Fintype.sum_prod_type']
  simp only [mul_sum]
  rw [← sum_product']
  symm
  -- To `S`, `τ`, `π` belong `σ = πτ` and the `τ(i)`-th element `l_i` of `S`.
  refine sum_bij (fun x _ => (x.2.2 * x.2.1, fun i => nth x.1 (x.2.1 i))) ?_ ?_ ?_ ?_
  · rintro ⟨S, τ, π⟩ _
    exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_univ _, (nth S).injective.comp τ.injective⟩⟩
  · rintro ⟨S, τ, π⟩ _ ⟨S', τ', π'⟩ _ e
    obtain ⟨p, l⟩ := Prod.mk.inj e
    obtain rfl := set_eq (congrFun l)
    obtain rfl : τ = τ' := Equiv.ext fun i => (nth S).injective (congrFun l i)
    obtain rfl : π = π' := mul_right_cancel p
    rfl
  · rintro ⟨σ, l⟩ hl
    obtain ⟨S, τ, h⟩ := splitMiddle l (by simpa using hl)
    exact ⟨(S, τ, σ * τ⁻¹), mem_univ _,
      Prod.ext (inv_mul_cancel_right σ τ) (funext fun i => (h i).symm)⟩
  · rintro ⟨S, τ, π⟩ _
    simp only [map_mul, Perm.mul_apply, prod_mul_distrib]
    rw [Equiv.prod_comp τ (fun k => B (nth S k) (π k))]
    push_cast
    ring

/-- lin.exterior.cauchy-binet.proof-by-paths. The Cauchy–Binet formula over a commutative ring. -/
theorem cauchyBinet {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) : (A * B).det =
      ∑ S : Sets m n, (A.submatrix id (nth S)).det * (B.submatrix (nth S) id).det := by
  rw [disjointFamilies, sum_congr rfl fun σ _ => by rw [middlePoints A B σ]]
  exact minors A B

/-- For `m = n` this is the product rule. -/
theorem square {R : Type*} [CommRing R] (A B : Matrix (Fin m) (Fin m) R) :
    (A * B).det = A.det * B.det := by
  let S₀ : Sets m m := ⟨univ, card_fin m⟩
  have only (S : Sets m m) : S = S₀ :=
    Subtype.ext ((card_eq_iff_eq_univ _).mp (S.property.trans (Fintype.card_fin m).symm))
  have id' : ⇑(nth S₀) = id :=
    (orderEmbOfFin_unique S₀.property (fun i => mem_univ i) strictMono_id).symm
  rw [cauchyBinet, Fintype.sum_eq_single S₀ fun S ne => (ne (only S)).elim, id',
    submatrix_id_id, submatrix_id_id]

/-- For `m > n` there is no `S`, and the determinant is `0`. -/
theorem tooFew {R : Type*} [CommRing R] (h : n < m) (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) : IsEmpty (Sets m n) ∧ (A * B).det = 0 := by
  have : IsEmpty (Sets m n) :=
    ⟨fun S => by have := card_le_univ S.val; simp [S.property] at this; omega⟩
  exact ⟨this, by rw [cauchyBinet, Fintype.sum_empty]⟩

end Arche.Lessons.LinearSecond.CauchyBinetPaths
