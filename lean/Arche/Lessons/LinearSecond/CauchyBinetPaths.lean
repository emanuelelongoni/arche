import Arche.Lessons.TableauxAndPaths.Paths

/-! The Cauchy–Binet formula: pairs of steps through a middle layer. -/

namespace Arche.Lessons.LinearSecond.CauchyBinetPaths
open Finset Equiv Matrix Arche.Lessons.TableauxAndPaths

/-- The vertices `r₁,…,r_m`, `c₁,…,c_n`, `s₁,…,s_m`. -/
inductive Vertex (m n : ℕ) : Type
  | r (i : Fin m)
  | c (l : Fin n)
  | s (j : Fin m)

open Vertex
open scoped Classical
variable {m n : ℕ}

/-- One edge from each `r i` to each `c l`, one from each `c l` to each `s j`, and no other. -/
instance : Quiver.{0} (Vertex m n) where
  Hom
    | r _, c _ => Unit
    | c _, s _ => Unit
    | _, _ => Empty

section graph
variable {R : Type} [CommRing R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)

/-- The weight of an edge. -/
def edge : ∀ {x y : Vertex m n}, (x ⟶ y) → R
  | r i, c l, _ => A i l
  | c l, s j, _ => B l j

/-- The number of the layer, which grows along each edge. -/
def layer : Vertex m n → ℕ
  | r _ => 0
  | c _ => 1
  | s _ => 2

lemma layer_edge : ∀ {x y : Vertex m n}, (x ⟶ y) → layer y = layer x + 1
  | r _, c _, _ => rfl
  | c _, s _, _ => rfl

/-- There are no directed cycles. -/
lemma acyclic {x : Vertex m n} (p : Quiver.Path x x) : p.length = 0 := by
  have grow {y : Vertex m n} (q : Quiver.Path x y) : layer y = layer x + q.length := by
    induction q with
    | nil => rfl
    | cons q e ih => rw [layer_edge e, ih, Quiver.Path.length_cons, Nat.add_assoc]
  have := grow p
  omega

/-- The path from `r i` through `c l` to `s j`. -/
def through (i j : Fin m) (l : Fin n) : Quiver.Path (r i : Vertex m n) (s j) :=
  (Quiver.Path.nil.cons (show (r i : Vertex m n) ⟶ c l from ())).cons
    (show (c l : Vertex m n) ⟶ s j from ())

/-- Every path from `r i` to `s j` goes through exactly one middle point. -/
lemma onlyThrough {i j : Fin m} : ∀ p : Quiver.Path (r i : Vertex m n) (s j),
    ∃ l, p = through i j l
  | .cons (b := c l) (.cons (b := r _) .nil _) _ => ⟨l, rfl⟩
  | .cons (b := c _) (.cons (b := r _) (.cons (b := r _) _ e) _) _ => e.elim
  | .cons (b := c _) (.cons (b := r _) (.cons (b := c _) _ e) _) _ => e.elim
  | .cons (b := c _) (.cons (b := r _) (.cons (b := s _) _ e) _) _ => e.elim
  | .cons (b := c _) (.cons (b := c _) _ e) _ => e.elim
  | .cons (b := c _) (.cons (b := s _) _ e) _ => e.elim
  | .cons (b := r _) _ e => e.elim
  | .cons (b := s _) _ e => e.elim

lemma vertices_through (i j : Fin m) (l : Fin n) :
    (through i j l).vertices = [r i, c l, s j] := rfl

/-- The paths from `r i` to `s j` are given by their middle points. -/
noncomputable def middle (i j : Fin m) : Quiver.Path (r i : Vertex m n) (s j) ≃ Fin n :=
  (Equiv.ofBijective (through i j)
    ⟨fun l l' h => by
      have := congrArg Quiver.Path.vertices h
      simpa [vertices_through] using this,
    fun p => (onlyThrough p).imp fun _ h => h.symm⟩).symm

lemma through_middle {i j : Fin m} (p : Quiver.Path (r i : Vertex m n) (s j)) :
    through i j (middle i j p) = p := (middle i j).symm_apply_apply p

noncomputable instance (i j : Fin m) : Fintype (Quiver.Path (r i : Vertex m n) (s j)) :=
  Fintype.ofEquiv _ (middle i j).symm

/-- The paths of the graph, and their weights as products over the edges. -/
abbrev P (m n : ℕ) (i j : Fin m) : Type := Quiver.Path (r i : Vertex m n) (s j)
def w (i j : Fin m) (p : P m n i j) : R := p.weight (edge A B)

lemma weight_eq {i j : Fin m} (p : P m n i j) :
    w A B i j p = A i (middle i j p) * B (middle i j p) j := by
  conv_lhs => rw [← through_middle p]
  simp [w, through, edge]

/-- Step 1. The entries of `AB` are the sums of the weights of the paths. -/
lemma product : A * B = Matrix.of fun i j => ∑ p : P m n i j, w A B i j p := by
  ext i j
  rw [Matrix.mul_apply, of_apply, ← (middle i j).sum_comp]
  exact sum_congr rfl fun p _ => (weight_eq A B p).symm

/-- Two of the paths have a common vertex. -/
def Meets (p : Paths.Family (P m n)) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ x, x ∈ (p.2 i).vertices ∧ x ∈ (p.2 j).vertices

/-- The middle points `l_i` of a family. -/
noncomputable def mids (p : Paths.Family (P m n)) (i : Fin m) : Fin n := middle _ _ (p.2 i)

/-- The family with the permutation `σ` and the middle points `l`. -/
def family (σ : Perm (Fin m)) (l : Fin m → Fin n) : Paths.Family (P m n) :=
  ⟨σ, fun i => through i (σ i) (l i)⟩

lemma family_mids (p : Paths.Family (P m n)) : family p.1 (mids p) = p :=
  Sigma.ext rfl (heq_of_eq (funext fun i => through_middle (p.2 i)))

lemma mids_family (σ : Perm (Fin m)) (l : Fin m → Fin n) : mids (family σ l) = l :=
  funext fun i => (middle i (σ i)).apply_symm_apply (l i)

/-- Two paths of a family can only meet in the middle layer. -/
lemma meets_iff (p : Paths.Family (P m n)) :
    Meets p ↔ ∃ i j, i ≠ j ∧ mids p i = mids p j := by
  have v (i) : (p.2 i).vertices = [r i, c (mids p i), s (p.1 i)] := by
    conv_lhs => rw [← through_middle (p.2 i)]
    rfl
  constructor
  · rintro ⟨i, j, ne, x, hi, hj⟩
    refine ⟨i, j, ne, ?_⟩
    rw [v] at hi hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl <;> simp_all
  · rintro ⟨i, j, ne, e⟩
    exact ⟨i, j, ne, c (mids p i), by simp [v], by simp [v, e]⟩

/-- The family is disjoint exactly if the middle points are different. -/
lemma disjoint_iff (p : Paths.Family (P m n)) : ¬ Meets p ↔ Function.Injective (mids p) := by
  rw [meets_iff]
  push Not
  exact ⟨fun h i j e => by_contra fun ne => h i j ne e, fun h i j ne e => ne (h e)⟩

lemma weight_family (p : Paths.Family (P m n)) :
    Paths.weight (P m n) (w A B) p = ∏ i, A i (mids p i) * B (mids p i) (p.1 i) :=
  prod_congr rfl fun i _ => weight_eq A B (p.2 i)

/-- Two indices whose paths meet, chosen from the middle points alone. -/
noncomputable def pick (l : Fin m → Fin n) (h : ∃ i j, i ≠ j ∧ l i = l j) :
    {q : Fin m × Fin m // q.1 ≠ q.2 ∧ l q.1 = l q.2} :=
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

/-- Two paths which meet exchange their second parts. -/
noncomputable def exchange (p : Paths.Family (P m n)) : Paths.Family (P m n) :=
  if h : ∃ i j, i ≠ j ∧ mids p i = mids p j then
    family (p.1 * Equiv.swap (pick _ h).1.1 (pick _ h).1.2) (mids p)
  else p

lemma mids_exchange (p : Paths.Family (P m n)) : mids (exchange p) = mids p := by
  unfold exchange
  split
  · exact mids_family _ _
  · rfl

/-- Step 1. The determinant of `AB` as a sum over the families without common vertices. -/
lemma disjointFamilies : (A * B).det =
    ∑ p : Paths.Family (P m n) with ¬ Meets p, Paths.term (P m n) (w A B) p := by
  rw [product A B]
  convert Paths.certificate (P m n) (w A B) Meets exchange ?_ ?_ ?_ ?_
  · intro p hp
    have h := (meets_iff p).mp hp
    exact ⟨_, _, (pick _ h).2.1, by simp [exchange, h, family]⟩
  · intro p hp
    have h := (meets_iff p).mp hp
    let q := pick _ h
    have fix (i) : mids p (Equiv.swap q.1.1 q.1.2 i) = mids p i := by
      by_cases a : i = q.1.1
      · rw [a, swap_apply_left]; exact q.2.2.symm
      by_cases b : i = q.1.2
      · rw [b, swap_apply_right]; exact q.2.2
      rw [swap_apply_of_ne_of_ne a b]
    have one : (exchange p).1 = p.1 * Equiv.swap q.1.1 q.1.2 := by simp [exchange, h, family, q]
    rw [weight_family, weight_family, mids_exchange, one, prod_mul_distrib, prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp (Equiv.swap q.1.1 q.1.2) (fun i => B (mids p i) (p.1 i))]
    exact prod_congr rfl fun i _ => by rw [fix, Perm.mul_apply]
  · intro p hp
    rw [meets_iff, mids_exchange]
    exact (meets_iff p).mp hp
  · intro p hp
    have h := (meets_iff p).mp hp
    have twice (l) (hl : l = mids p) (h' : ∃ i j, i ≠ j ∧ l i = l j) :
        (pick l h').1 = (pick _ h).1 := by subst hl; rfl
    have h' : ∃ i j, i ≠ j ∧ mids (exchange p) i = mids (exchange p) j := by
      rwa [mids_exchange]
    have one : (exchange p).1 = p.1 * Equiv.swap (pick _ h).1.1 (pick _ h).1.2 := by
      simp [exchange, h, family]
    have two : (exchange (exchange p)).1 = p.1 := by
      rw [show (exchange (exchange p)).1 =
        (exchange p).1 * Equiv.swap (pick _ h').1.1 (pick _ h').1.2 by
          rw [exchange, dite_eq_left h']; rfl, twice _ (mids_exchange p) h', one, mul_assoc,
        Equiv.swap_mul_self, mul_one]
    rw [← family_mids (exchange (exchange p)), two, mids_exchange, mids_exchange, family_mids]

end graph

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
lemma minors {R : Type} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) :
    (∑ p : Paths.Family (P m n) with ¬ Meets p, Paths.term (P m n) (w A B) p) =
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
  symm
  -- To `S`, `τ`, `π` belongs the family with `σ = πτ` and `l_i` the `τ(i)`-th element of `S`.
  refine sum_bij (fun x _ => family (x.2.2 * x.2.1) fun i => nth x.1 (x.2.1 i)) ?_ ?_ ?_ ?_
  · rintro ⟨S, τ, π⟩ _
    rw [mem_filter, disjoint_iff, mids_family]
    exact ⟨mem_univ _, (nth S).injective.comp τ.injective⟩
  · rintro ⟨S, τ, π⟩ _ ⟨S', τ', π'⟩ _ e
    have l := congrArg mids e
    rw [mids_family, mids_family] at l
    obtain rfl := set_eq (congrFun l)
    obtain rfl : τ = τ' := Equiv.ext fun i => (nth S).injective (congrFun l i)
    obtain rfl : π = π' := mul_right_cancel (congrArg Sigma.fst e)
    rfl
  · intro p hp
    obtain ⟨S, τ, h⟩ := splitMiddle _ ((disjoint_iff p).mp (mem_filter.mp hp).2)
    refine ⟨(S, τ, p.1 * τ⁻¹), mem_univ _, ?_⟩
    simp only [inv_mul_cancel_right, ← h]
    exact family_mids p
  · rintro ⟨S, τ, π⟩ _
    rw [Paths.term, weight_family, mids_family]
    simp only [family, map_mul, Perm.mul_apply, prod_mul_distrib]
    rw [Equiv.prod_comp τ (fun k => B (nth S k) (π k))]
    push_cast
    ring

/-- The formula for rings in the lowest universe, where the path determinant is certified. -/
lemma small {R : Type} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) : (A * B).det =
      ∑ S : Sets m n, (A.submatrix id (nth S)).det * (B.submatrix (nth S) id).det :=
  (disjointFamilies A B).trans (minors A B)

/-- lin.exterior.cauchy-binet.proof-by-paths. The Cauchy–Binet formula over a commutative ring. -/
theorem cauchyBinet {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) : (A * B).det =
      ∑ S : Sets m n, (A.submatrix id (nth S)).det * (B.submatrix (nth S) id).det := by
  -- Only the universe of `R` changes: substitute the entries for indeterminates.
  let X := MvPolynomial (Fin m × Fin n ⊕ Fin n × Fin m) ℤ
  let f : X →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun q => A q.1 q.2) (fun q => B q.1 q.2))
  let A' : Matrix (Fin m) (Fin n) X := of fun i j => MvPolynomial.X (.inl (i, j))
  let B' : Matrix (Fin n) (Fin m) X := of fun i j => MvPolynomial.X (.inr (i, j))
  have hA : A'.map f = A := by ext i j; exact MvPolynomial.eval₂_X ..
  have hB : B'.map f = B := by ext i j; exact MvPolynomial.eval₂_X ..
  have h := congrArg f (small A' B')
  simp only [map_sum, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul,
    ← submatrix_map, hA, hB] at h
  exact h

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
