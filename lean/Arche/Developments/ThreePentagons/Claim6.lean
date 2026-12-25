import Arche.Lessons.SurfaceWords.KleinMap

set_option autoImplicit false

open Equiv Equiv.Perm Finset
open Arche.Lessons.Graphs.Genus Arche.Lessons.SurfaceWords.Orbits
open Arche.Lessons.SurfaceWords.Symmetries
open Arche.Lessons.SurfaceWords

namespace Arche.Developments.ThreePentagons.Claim6

/-!
Certificate for the claim `m6` of `dev.geo.motions.solids.three-pentagons`, stated in the problem "Seven
triangles at a corner".

Maps are those of `comb.graphs.maps`: `IsMap σ α` says that `σ` and `α` are permutations of a non-empty
set of darts, that `α` has the square 1 and no fixed point, and that every dart can be reached from every
other one. The vertices, edges and faces are the cycles of `σ`, `α` and `σ * α`, and `z` is the number of
the cycles of a permutation, fixed points included. `symmetries σ α` is the group of the permutations of
the darts that commute with `σ` and `α`; these are the symmetries that do not reflect.
-/

section
variable {D : Type} [Fintype D] [DecidableEq D]

/-- The division is even: each face has `p` sides, and `q` edges leave each vertex. The length of the
cycle of a dart is its minimal period. -/
def IsEven (σ α : Perm D) (p q : ℕ) : Prop :=
  (∀ x, Function.minimalPeriod (σ * α) x = p) ∧ ∀ x, Function.minimalPeriod σ x = q

/-- The map belongs to a graph: no edge has both darts at the same vertex, and no two edges join the
same vertices. -/
def OfGraph (σ α : Perm D) : Prop :=
  (∀ x, ¬ σ.SameCycle x (α x)) ∧ ∀ x y, σ.SameCycle x y → σ.SameCycle (α x) (α y) → x = y

/-- If all cycles have the length `n`, their number times `n` is the number of all elements. -/
theorem count {p : Perm D} {n : ℕ} (h : ∀ x, Function.minimalPeriod p x = n) :
    z p * n = Fintype.card D := by
  rw [z_eq, ← Nat.card_eq_fintype_card]
  refine (uniform (cyc p) n fun b => ?_).symm
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  exact (len_mk p x).trans (h x)

/-- In an even map `p F = 2 E = q V`, and `2 E` is the number of darts. -/
theorem even_count {σ α : Perm D} {p q : ℕ} (m : IsMap σ α) (h : IsEven σ α p q) :
    p * z (σ * α) = 2 * z α ∧ 2 * z α = q * z σ ∧ 2 * z α = Fintype.card D := by
  have a := count h.1
  have b := count h.2
  have c := pairs α m.sq m.free
  refine ⟨?_, ?_, c.symm⟩ <;> rw [← c]
  · rw [← a, mul_comm]
  · rw [← b, mul_comm]

omit [Fintype D] [DecidableEq D] in
/-- The other map with the same edges, where vertices and faces change places. -/
theorem dual {σ α : Perm D} {p q : ℕ} (m : IsMap σ α) (h : IsEven σ α p q) :
    σ * α * α = σ ∧ IsMap (σ * α) α ∧ IsEven (σ * α) α q p := by
  have e : σ * α * α = σ := by rw [mul_assoc, ← pow_two, m.sq, mul_one]
  refine ⟨e, ⟨m.nonempty, m.sq, m.free, fun x y => ?_⟩, by rw [e]; exact h.2, h.1⟩
  have back (x : D) : α (α x) = x := by
    have := DFunLike.congr_fun m.sq x
    rwa [pow_two] at this
  induction m.conn x y with
  | refl => exact .refl
  | tail _ s ih =>
    rename_i u v _
    rcases s with rfl | rfl
    · -- a step with `σ` is one with `α` and then one with `σ α`
      refine (ih.tail (Or.inr rfl)).tail (Or.inl ?_)
      rw [Perm.mul_apply, back]
    · exact ih.tail (Or.inr rfl)

end

/-! ### Three divisions of a ring

The vertices are the elements of `ZMod n`. The dart `(v, d)` goes from `v` to `v + d`, for `d ≠ 0`; the
next dart at the same vertex is `(v, r d)`. For `n = 5`, `r = 2` one gets five squares, for `n = 7`,
`r = 3` fourteen triangles. The vertices `Z/5` and `Z/7` are the points of the floor of squares and of the
floor of triangles, up to the shifts of a lattice. -/

/-- The darts: a vertex and a direction. -/
abbrev Dart (n : ℕ) := ZMod n × {d : ZMod n // d ≠ 0}

/-- The next dart at the same vertex, for the square floor. -/
def σ4 : Perm (Dart 5) where
  toFun x := (x.1, ⟨2 * x.2.1, by have := x.2.2; revert this; generalize x.2.1 = d; revert d; decide⟩)
  invFun x := (x.1, ⟨3 * x.2.1, by have := x.2.2; revert this; generalize x.2.1 = d; revert d; decide⟩)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- The next dart at the same vertex, for the triangular floor. -/
def σ6 : Perm (Dart 7) where
  toFun x := (x.1, ⟨3 * x.2.1, by have := x.2.2; revert this; generalize x.2.1 = d; revert d; decide⟩)
  invFun x := (x.1, ⟨5 * x.2.1, by have := x.2.2; revert this; generalize x.2.1 = d; revert d; decide⟩)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

/-- The same edge in the other direction. -/
def turn (n : ℕ) : Perm (Dart n) where
  toFun x := (x.1 + x.2.1, ⟨-x.2.1, neg_ne_zero.2 x.2.2⟩)
  invFun x := (x.1 + x.2.1, ⟨-x.2.1, neg_ne_zero.2 x.2.2⟩)
  left_inv x := by simp
  right_inv x := by simp

/-- A cycle has the length `n` if its `n`-th step is the first one that returns. -/
theorem period {X : Type*} {f : X → X} {n : ℕ} (hn : 0 < n) {x : X} (h : f^[n] x = x)
    (first : ∀ i < n, 0 < i → f^[i] x ≠ x) : Function.minimalPeriod f x = n := by
  have a : Function.IsPeriodicPt f n x := h
  refine le_antisymm (a.minimalPeriod_le hn) (not_lt.1 fun lt => ?_)
  exact first _ lt (a.minimalPeriod_pos hn) (Function.isPeriodicPt_minimalPeriod f x)

/-- Steps with `σ`. -/
theorem steps {D : Type*} (σ α : Perm D) (x : D) (i : ℕ) :
    Relation.ReflTransGen (fun a b => σ a = b ∨ α a = b) x (σ^[i] x) := by
  induction i with
  | zero => exact .refl
  | succ i ih => exact ih.tail (Or.inl (by rw [Function.iterate_succ_apply']))

/-- If every vertex is joined to every other one by an edge, every dart can be reached. -/
theorem reach {D : Type*} {σ α : Perm D} {n : ℕ}
    (h : ∀ x y, (∃ i < n, σ^[i] x = y) ∨ ∃ i < n, ∃ j < n, σ^[j] (α (σ^[i] x)) = y) :
    TransitivePair σ α := by
  intro x y
  rcases h x y with ⟨i, -, rfl⟩ | ⟨i, -, j, -, rfl⟩
  · exact steps σ α x i
  · exact ((steps σ α x i).tail (Or.inr rfl)).trans (steps σ α _ j)

/-- Two darts are at the same vertex if they are in the same cycle. -/
theorem vertex4 {x y : Dart 5} (h : σ4.SameCycle x y) : x.1 = y.1 :=
  (Prod.ext_iff.1 (invariant (c := fun x : Dart 5 => (x.1, ⟨1, by decide⟩)) (fun _ => rfl) h)).1

theorem vertex6 {x y : Dart 7} (h : σ6.SameCycle x y) : x.1 = y.1 :=
  (Prod.ext_iff.1 (invariant (c := fun x : Dart 7 => (x.1, ⟨1, by decide⟩)) (fun _ => rfl) h)).1

theorem square_map : IsMap σ4 (turn 5) ∧ IsEven σ4 (turn 5) 4 4 ∧ OfGraph σ4 (turn 5) := by
  refine ⟨⟨⟨(0, ⟨1, by decide⟩)⟩, by ext x : 1; revert x; decide +kernel, by decide +kernel,
    reach (n := 4) (by decide +kernel)⟩, ⟨fun x => ?_, fun x => ?_⟩, fun x h => ?_, fun x y h k => ?_⟩
  · exact period (by norm_num) (by revert x; decide +kernel) (by revert x; decide +kernel)
  · exact period (by norm_num) (by revert x; decide +kernel) (by revert x; decide +kernel)
  · exact x.2.2 (by simpa [turn] using vertex4 h)
  · have a := vertex4 h
    have b := vertex4 k
    simp only [turn, Equiv.coe_fn_mk, a] at b
    exact Prod.ext a (Subtype.ext (add_left_cancel b))

theorem triangle_map : IsMap σ6 (turn 7) ∧ IsEven σ6 (turn 7) 3 6 ∧ OfGraph σ6 (turn 7) := by
  refine ⟨⟨⟨(0, ⟨1, by decide⟩)⟩, by ext x : 1; revert x; decide +kernel, by decide +kernel,
    reach (n := 6) (by decide +kernel)⟩, ⟨fun x => ?_, fun x => ?_⟩, fun x h => ?_, fun x y h k => ?_⟩
  · exact period (by norm_num) (by revert x; decide +kernel) (by revert x; decide +kernel)
  · exact period (by norm_num) (by revert x; decide +kernel) (by revert x; decide +kernel)
  · exact x.2.2 (by simpa [turn] using vertex6 h)
  · have a := vertex6 h
    have b := vertex6 k
    simp only [turn, Equiv.coe_fn_mk, a] at b
    exact Prod.ext a (Subtype.ext (add_left_cancel b))

/-- The powers of a permutation whose cycles have the length 3. -/
theorem three_steps {D : Type*} [Fintype D] {p : Perm D}
    (h : ∀ x, Function.minimalPeriod p x = 3) {x y : D} (s : p.SameCycle x y) :
    ∃ i < 3, p^[i] x = y := by
  classical
  obtain ⟨n, rfl⟩ := s.exists_nat_pow_eq
  refine ⟨n % 3, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [← Equiv.Perm.iterate_eq_pow]
  conv_lhs => rw [← h x]
  exact Function.iterate_mod_minimalPeriod_eq

theorem hexagon_map : IsMap (σ6 * turn 7) (turn 7) ∧ IsEven (σ6 * turn 7) (turn 7) 6 3 ∧
    OfGraph (σ6 * turn 7) (turn 7) := by
  obtain ⟨m, e, -⟩ := triangle_map
  obtain ⟨-, m', e'⟩ := dual m e
  refine ⟨m', e', fun x h => ?_, fun x y h k => ?_⟩
  · have : ∀ x, ¬ ∃ i < 3, (σ6 * turn 7)^[i] x = turn 7 x := by decide +kernel
    exact this x (three_steps e'.2 h)
  · have : ∀ x y, (∃ i < 3, (σ6 * turn 7)^[i] x = y) →
      (∃ i < 3, (σ6 * turn 7)^[i] (turn 7 x) = turn 7 y) → x = y := by decide +kernel
    exact this x y (three_steps e'.2 h) (three_steps e'.2 k)

/-! ### The arithmetic -/

/-- Seven triangles at every corner of a surface with `g` holes. -/
theorem seven {V E F g : ℤ} (hE : 1 ≤ E) (a : 3 * F = 2 * E) (b : 2 * E = 7 * V)
    (e : V - E + F = 2 - 2 * g) :
    ((V : ℚ) - E + F = -(E : ℚ) / 21) ∧ 2 ≤ g ∧ E = 42 * (g - 1) := by
  refine ⟨?_, by omega, by omega⟩
  have a' : (3 : ℚ) * F = 2 * E := by exact_mod_cast a
  have b' : (2 : ℚ) * E = 7 * V := by exact_mod_cast b
  linarith

/-- `V - E + F = 0` leaves only the three floors. -/
theorem one_hole {p q V E F : ℤ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hE : 1 ≤ E)
    (a : p * F = 2 * E) (b : 2 * E = q * V) (e : V - E + F = 0) :
    (p = 3 ∧ q = 6) ∨ (p = 4 ∧ q = 4) ∨ (p = 6 ∧ q = 3) := by
  have h : E * ((p - 2) * (q - 2) - 4) = 0 := by
    linear_combination (-p * q) * e + q * a - p * b
  have h : (p - 2) * (q - 2) = 4 := by
    rcases mul_eq_zero.1 h with h | h <;> omega
  have x : p ≤ 6 := by nlinarith
  have y : q ≤ 6 := by nlinarith
  interval_cases p <;> interval_cases q <;> simp_all

/-! ### The surface with 168 symmetries -/

section Klein
open KleinMap

/-- The next dart at a corner. The darts are the matrices over the field with 7 elements with
determinant 1, up to sign. This is the map of `x.top.surfaces.klein-map` with vertices and faces
exchanged. -/
noncomputable def ρ : Perm Γ := σ * α

theorem klein_even : IsMap ρ α ∧ IsEven ρ α 3 7 ∧ z ρ = 24 ∧ z α = 84 ∧ z (ρ * α) = 56 := by
  have oy : orderOf y = 3 := orderOf_eq_prime
    (by rw [y, ← map_pow, ← map_one KleinMap.mk, KleinMap.mk_eq]; right; decide)
    (by rw [y, ← map_one KleinMap.mk, Ne, KleinMap.mk_eq]; decide)
  have oxy : orderOf (x * y) = 7 := orderOf_eq_prime
    (by rw [x, y, ← map_mul, ← map_pow, ← map_one KleinMap.mk, KleinMap.mk_eq]; right; decide)
    (by rw [x, y, ← map_mul, ← map_one KleinMap.mk, Ne, KleinMap.mk_eq]; decide)
  have right (c d : Γ) : Function.minimalPeriod (Equiv.mulRight c) d = orderOf c := by
    apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
    intro n
    unfold Function.IsPeriodicPt Function.IsFixedPt
    have a : (⇑(Equiv.mulRight c))^[n] d = d * c ^ n := by
      rw [Equiv.Perm.iterate_eq_pow, Equiv.pow_mulRight]; rfl
    have b : (fun x => c * x)^[n] 1 = c ^ n := by rw [mul_left_iterate]; exact mul_one _
    rw [a, b, mul_eq_left]
  have φ : σ * α = Equiv.mulRight (x * y) := by ext d; exact mul_assoc d x y
  have even : IsEven σ α 7 3 :=
    ⟨fun d => by rw [φ, right, oxy], fun d => (right y d).trans oy⟩
  obtain ⟨e, m, ev⟩ := dual isMap even
  obtain ⟨n1, n2, n3⟩ := numbers
  exact ⟨m, ev, n3, n2, by rw [ρ, e, n1]⟩

theorem same_symmetries : symmetries ρ α = symmetries σ α := by
  have e : ρ * α = σ := by rw [ρ, mul_assoc, ← pow_two, isMap.sq, mul_one]
  ext c
  change (c * ρ = ρ * c ∧ c * α = α * c) ↔ (c * σ = σ * c ∧ c * α = α * c)
  refine and_congr_left fun h => ⟨fun k => ?_, fun k => ?_⟩
  · rw [← e, ← mul_assoc, k, mul_assoc, h, mul_assoc]
  · rw [ρ, ← mul_assoc, k, mul_assoc, h, mul_assoc]

/-- Multiplication from the left, as a homomorphism to the symmetries. -/
noncomputable def leftHom : Γ →* symmetries σ α where
  toFun := left
  map_one' := by ext d; exact one_mul d
  map_mul' a b := by ext d; exact mul_assoc a b d

theorem klein_symmetries : Nat.card (symmetries ρ α) = 168 ∧ Nonempty (Γ ≃* symmetries ρ α) ∧
    ∀ d e : Γ, ∃! c : symmetries ρ α, c.1 d = e := by
  rw [same_symmetries]
  have card : Nat.card (symmetries σ α) = 168 := klein_map.2.2.2.2.1
  have inj : Function.Injective leftHom := fun a b e => by
    have := DFunLike.congr_fun (congrArg Subtype.val e) (1 : Γ)
    simpa [leftHom, left] using this
  have bij : Function.Bijective leftHom :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨inj, card_Γ.trans card.symm⟩
  refine ⟨card, ⟨MulEquiv.ofBijective leftHom bij⟩, fun d e => ⟨left (e * d⁻¹), ?_, fun c hc => ?_⟩⟩
  · change e * d⁻¹ * d = e
    group
  · obtain ⟨a, rfl⟩ := bij.2 c
    have h : a * d = e := hc
    change left a = _
    rw [← h, mul_inv_cancel_right]

end Klein

/-- The claim `m6`. -/
theorem certificate :
    -- seven triangles at each corner, and `g` holes
    (∀ V E F g : ℤ, 1 ≤ V → 1 ≤ E → 1 ≤ F → 0 ≤ g → 3 * F = 2 * E → 2 * E = 7 * V →
      V - E + F = 2 - 2 * g →
      ((V : ℚ) - E + F = -(E : ℚ) / 21) ∧ 2 ≤ g ∧ E = 42 * (g - 1) ∧
      (g = 3 → E = 84 ∧ F = 56 ∧ V = 24 ∧ 2 * E = 168)) ∧
    -- `V - E + F = 0`: exactly three pairs
    (∀ p q : ℤ, 3 ≤ p → 3 ≤ q →
      ((∃ V E F : ℤ, 1 ≤ V ∧ 1 ≤ E ∧ 1 ≤ F ∧ p * F = 2 * E ∧ 2 * E = q * V ∧ V - E + F = 0) ↔
        (p = 3 ∧ q = 6) ∨ (p = 4 ∧ q = 4) ∨ (p = 6 ∧ q = 3))) ∧
    -- in an even map `p F = 2 E = q V`, and there is an even map with `V - E + F = 0` that belongs to a
    -- graph exactly for the same three pairs
    (∀ (D : Type) [Fintype D] [DecidableEq D] (σ α : Perm D) (p q : ℕ), IsMap σ α → IsEven σ α p q →
      p * z (σ * α) = 2 * z α ∧ 2 * z α = q * z σ ∧ 2 * z α = Fintype.card D) ∧
    (∀ p q : ℕ, 3 ≤ p → 3 ≤ q →
      ((∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (σ α : Perm D), IsMap σ α ∧
          IsEven σ α p q ∧ OfGraph σ α ∧ (z σ : ℤ) - z α + z (σ * α) = 0) ↔
        (p = 3 ∧ q = 6) ∨ (p = 4 ∧ q = 4) ∨ (p = 6 ∧ q = 3))) ∧
    -- a map with 168 darts, triangles, seven at each vertex, `V - E + F = -4`, so three holes; its group
    -- of symmetries has 168 elements, it is the group of the matrices over the field with 7 elements
    -- with determinant 1 up to sign, and exactly one symmetry sends a given dart to a given dart
    (∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (σ α : Perm D), Fintype.card D = 168 ∧
      IsMap σ α ∧ IsEven σ α 3 7 ∧ z σ = 24 ∧ z α = 84 ∧ z (σ * α) = 56 ∧
      (z σ : ℤ) - z α + z (σ * α) = -4 ∧ HasGenus σ α 3 ∧
      Nat.card (symmetries σ α) = 168 ∧
      Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7) ≃* symmetries σ α) ∧
      ∀ d e : D, ∃! c : symmetries σ α, c.1 d = e) := by
  refine ⟨fun V E F g _ hE _ _ a b e => ?_, fun p q hp hq => ⟨?_, ?_⟩,
    fun D _ _ σ α p q m h => even_count m h, fun p q hp hq => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, y, z⟩ := seven hE a b e
    exact ⟨x, y, z, fun hg => by subst hg; omega⟩
  · rintro ⟨V, E, F, -, hE, -, a, b, e⟩
    exact one_hole hp hq hE a b e
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨7, 21, 14, by norm_num⟩
    · exact ⟨5, 10, 5, by norm_num⟩
    · exact ⟨14, 21, 7, by norm_num⟩
  · rintro ⟨D, _, _, σ, α, m, h, -, e⟩
    obtain ⟨a, b, c⟩ := even_count m h
    have pos : 1 ≤ z α := by
      have := m.nonempty
      have : 0 < Fintype.card D := Fintype.card_pos
      omega
    have := one_hole (p := p) (q := q) (V := z σ) (E := z α) (F := z (σ * α)) (by exact_mod_cast hp)
      (by exact_mod_cast hq) (by exact_mod_cast pos) (by exact_mod_cast a) (by exact_mod_cast b) e
    exact_mod_cast this
  · have zero {D : Type} [Fintype D] [DecidableEq D] {σ α : Perm D} {p q : ℕ} (m : IsMap σ α)
        (h : IsEven σ α p q) (hp : 0 < p) (hq : 0 < q)
        (n : 2 * Fintype.card D * p + 2 * Fintype.card D * q = Fintype.card D * p * q) :
        (z σ : ℤ) - z α + z (σ * α) = 0 := by
      obtain ⟨a, b, c⟩ := even_count m h
      rw [← c] at n
      have k : 2 * ((p : ℤ) * q) * ((z σ : ℤ) - z α + z (σ * α)) = 0 := by
        zify at a b n
        linear_combination 2 * q * a - 2 * p * b + n
      have : 2 * ((p : ℤ) * q) ≠ 0 := by positivity
      exact (mul_eq_zero.1 k).resolve_left this
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · obtain ⟨m, h, o⟩ := triangle_map
      exact ⟨_, _, _, _, _, m, h, o, zero m h (by norm_num) (by norm_num) (by ring)⟩
    · obtain ⟨m, h, o⟩ := square_map
      exact ⟨_, _, _, _, _, m, h, o, zero m h (by norm_num) (by norm_num) (by ring)⟩
    · obtain ⟨m, h, o⟩ := hexagon_map
      exact ⟨_, _, _, _, _, m, h, o, zero m h (by norm_num) (by norm_num) (by ring)⟩
  · obtain ⟨m, h, n1, n2, n3⟩ := klein_even
    obtain ⟨s1, s2, s3⟩ := klein_symmetries
    refine ⟨KleinMap.Γ, inferInstance, inferInstance, ρ, KleinMap.α, ?_, m, h, n1, n2, n3, ?_, ?_,
      s1, s2, s3⟩
    · rw [← Nat.card_eq_fintype_card, KleinMap.card_Γ]
    · rw [n1, n2, n3]; norm_num
    · rw [HasGenus, n1, n2, n3]; norm_num

end Arche.Developments.ThreePentagons.Claim6
