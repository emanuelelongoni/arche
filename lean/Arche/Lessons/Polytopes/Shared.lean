import Mathlib

/-!
The model of a polytope used in this folder.

The ambient space `E` is a real vector space of finite dimension, for example `ℝⁿ`. A function
`x ↦ ⟨c, x⟩` is a linear map `E →ₗ[ℝ] ℝ`. All faces and plane sections stay subsets of `E`.

* `IsPolytope P`: `P` is the convex hull of finitely many points. The empty set is allowed.
* `poly a b`: the set given by the inequalities `a i x ≤ b i`; `wall a b I` is the set `P_I`;
  `tight a b x` is the set `I(x)` of the inequalities that are equalities at `x`.
* `IsPolyhedron P`: `P` is a set `poly a b` with finitely many inequalities.
* `IsFace P F`: `F` is not empty and is the set where some linear function is largest on `P`. The
  function `0` gives `P` itself. The empty set is never a face.
* `dim F`: the dimension of the smallest affine subspace that contains `F`. A point has dimension
  `0`. The empty set gets the value `0` too, so the theorems about dimensions assume `P.Nonempty`.
* `faceNumber P k`: the number of the faces of dimension `k`.
* `innerPart P F`: the points of `F` in no smaller face.
* `edgesAt`, `IsSimple`, `arriving`, `hNumber`: the words of geo.polytopes.dehn-sommerville.
* Vertices are the points of `P.extremePoints ℝ`; `Adj P v w` says that the segment is an edge,
  and `edgeGraph P` is the graph of the vertices and edges.
-/

open Set Module
namespace Arche.Lessons.Polytopes.Shared

section Model
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The convex hull of finitely many points. -/
def IsPolytope (P : Set E) : Prop := ∃ S : Set E, S.Finite ∧ P = convexHull ℝ S

/-- The set given by the inequalities `a i x ≤ b i`. -/
def poly {ι : Type*} (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) : Set E := {x | ∀ i, a i x ≤ b i}

/-- A finite intersection of closed half spaces. -/
def IsPolyhedron (P : Set E) : Prop :=
  ∃ (m : ℕ) (a : Fin m → E →ₗ[ℝ] ℝ) (b : Fin m → ℝ), P = poly a b

/-- The inequalities that are equalities at `x`. -/
def tight {ι : Type*} (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (x : E) : Set ι := {i | a i x = b i}

/-- The set `P_I`. -/
def wall {ι : Type*} (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) (I : Set ι) : Set E :=
  {x | x ∈ poly a b ∧ ∀ i ∈ I, a i x = b i}

/-- The directions on which all `a i` with `i ∈ I` vanish. -/
def dirs {ι : Type*} (a : ι → E →ₗ[ℝ] ℝ) (I : Set ι) : Submodule ℝ E where
  carrier := {v | ∀ i ∈ I, a i v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw i hi
    rw [map_add, hv i hi, hw i hi, add_zero]
  smul_mem' := by
    intro t v hv i hi
    rw [map_smul, hv i hi, smul_zero]

/-- A nonempty set on which a linear function is largest. With `c = 0` this is `P` itself. -/
def IsFace (P F : Set E) : Prop :=
  F.Nonempty ∧ ∃ c : E →ₗ[ℝ] ℝ, F = {x | x ∈ P ∧ ∀ y ∈ P, c y ≤ c x}

/-- The dimension of the smallest affine subspace that contains the set. -/
noncomputable def dim (F : Set E) : ℕ := finrank ℝ (vectorSpan ℝ F)

/-- The number of the faces of dimension `k`. -/
noncomputable def faceNumber (P : Set E) (k : ℕ) : ℕ := {F | IsFace P F ∧ dim F = k}.ncard

/-- The points of `F` that lie in no smaller face of `P`. -/
def innerPart (P F : Set E) : Set E :=
  {x | x ∈ F ∧ ∀ G, IsFace P G → G ⊆ F → x ∈ G → G = F}

/-- The segment from `v` to `w` is an edge. -/
def Adj (P : Set E) (v w : E) : Prop := v ≠ w ∧ IsFace P (segment ℝ v w)

/-- Any finite set may number the inequalities. -/
lemma isPolyhedron_poly {ι : Type*} [Finite ι] (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    IsPolyhedron (poly a b) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨m, a ∘ e.symm, b ∘ e.symm, ?_⟩
  ext x
  exact (e.symm.forall_congr_right (q := fun i => a i x ≤ b i)).symm

/-- The graph of the vertices and edges. -/
def edgeGraph (P : Set E) : SimpleGraph (P.extremePoints ℝ) where
  Adj v w := Adj P v w
  symm := ⟨fun v w h => ⟨h.1.symm, segment_symm ℝ (v : E) w ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The edges on which `v` lies. -/
def edgesAt (P : Set E) (v : E) : Set (Set E) := {K | IsFace P K ∧ dim K = 1 ∧ v ∈ K}

/-- Each vertex lies on exactly `dim P` edges, and each choice `A` of edges at `v` belongs to
exactly one face of dimension `|A|` that contains `v` and has exactly these edges at `v`. The text says "has these edges at it"; here this
means these and no others. -/
def IsSimple (P : Set E) : Prop := ∀ v ∈ P.extremePoints ℝ, (edgesAt P v).ncard = dim P ∧
  ∀ A ⊆ edgesAt P v, ∃! F, IsFace P F ∧ dim F = A.ncard ∧ v ∈ F ∧ edgesAt F v = A

/-- The edges that arrive at `v`, if each edge is directed to its end with the larger value of
`c`. -/
def arriving (P : Set E) (c : E →ₗ[ℝ] ℝ) (v : E) : Set (Set E) :=
  {K | K ∈ edgesAt P v ∧ ∀ y ∈ K, c y ≤ c v}

/-- The number `h_i` of the vertices at which exactly `i` edges arrive. -/
noncomputable def hNumber (P : Set E) (c : E →ₗ[ℝ] ℝ) (i : ℕ) : ℕ :=
  {v | v ∈ P.extremePoints ℝ ∧ (arriving P c v).ncard = i}.ncard

/-- For a nonempty set the definition agrees with "`P` itself or a nonempty set of the form ...". -/
lemma isFace_iff {P F : Set E} (hP : P.Nonempty) : IsFace P F ↔
    F = P ∨ (F.Nonempty ∧ ∃ c : E →ₗ[ℝ] ℝ, F = {x | x ∈ P ∧ ∀ y ∈ P, c y ≤ c x}) := by
  refine ⟨.inr, ?_⟩
  rintro (rfl | h)
  · exact ⟨hP, 0, by ext; simp⟩
  · exact h

lemma isFace_self {P : Set E} (hP : P.Nonempty) : IsFace P P := (isFace_iff hP).mpr (.inl rfl)

lemma IsFace.subset {P F : Set E} (h : IsFace P F) : F ⊆ P := by
  obtain ⟨-, c, rfl⟩ := h
  exact fun _ hx => hx.1

end Model

section Walls
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {ι : Type*} {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ}

lemma mem_dirs {I : Set ι} {v : E} : v ∈ dirs a I ↔ ∀ i ∈ I, a i v = 0 := Iff.rfl

lemma convex_poly : Convex ℝ (poly a b) := by
  intro x hx y hy s t hs ht hst i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc s * a i x + t * a i y ≤ s * b i + t * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) hs) (mul_le_mul_of_nonneg_left (hy i) ht)
    _ = b i := by rw [← add_mul, hst, one_mul]

lemma mem_wall_tight {x : E} (hx : x ∈ poly a b) : x ∈ wall a b (tight a b x) :=
  ⟨hx, fun _ h => h⟩

lemma mem_wall_iff {I : Set ι} {x : E} : x ∈ wall a b I ↔ x ∈ poly a b ∧ I ⊆ tight a b x :=
  Iff.rfl

/-- Near `x` the set `poly a b` contains the directions allowed by the inequalities in `I(x)`. -/
lemma step [Finite ι] {x v : E} (hx : x ∈ poly a b) (hv : ∀ i ∈ tight a b x, a i v ≤ 0) :
    ∃ ε > (0:ℝ), ∀ t, 0 ≤ t → t ≤ ε → x + t • v ∈ poly a b := by
  have each (i : ι) : ∀ᶠ ε in nhdsWithin (0:ℝ) (Ioi 0), ∀ t, 0 ≤ t → t ≤ ε → a i x + t * a i v ≤ b i := by
    by_cases h : a i x = b i
    · refine Filter.Eventually.of_forall fun ε t ht _ => ?_
      have := mul_nonpos_of_nonneg_of_nonpos ht (hv i h)
      linarith
    · have pos : 0 < b i - a i x := sub_pos.mpr (lt_of_le_of_ne (hx i) h)
      have den : 0 < |a i v| + 1 := by positivity
      filter_upwards [Ioo_mem_nhdsGT (div_pos pos den)] with ε hε t ht hte
      have h1 : t * (|a i v| + 1) ≤ b i - a i x :=
        (le_div_iff₀ den).mp (hte.trans hε.2.le)
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self (a i v)) ht
      linarith
  obtain ⟨ε, h, pos⟩ := ((Filter.eventually_all.mpr each).and self_mem_nhdsWithin).exists
  refine ⟨ε, pos, fun t ht hte i => ?_⟩
  rw [map_add, map_smul, smul_eq_mul]
  exact h i t ht hte

/-- Both directions at once, inside `P_{I(x)}`. -/
lemma step_dirs [Finite ι] {x v : E} (hx : x ∈ poly a b) (hv : v ∈ dirs a (tight a b x)) :
    ∃ ε > (0:ℝ), ∀ t, |t| ≤ ε → x + t • v ∈ wall a b (tight a b x) := by
  obtain ⟨ε, he, h⟩ := step hx fun i hi => (hv i hi).le
  obtain ⟨δ, hd, k⟩ := step (v := -v) hx fun i hi => by rw [map_neg, hv i hi, neg_zero]
  refine ⟨min ε δ, lt_min he hd, fun t ht => ⟨?_, fun i hi => ?_⟩⟩
  · rcases le_total 0 t with p | p
    · exact h t p (((le_abs_self t).trans ht).trans (min_le_left _ _))
    · have := k (-t) (neg_nonneg.mpr p) (((neg_le_abs t).trans ht).trans (min_le_right _ _))
      rwa [smul_neg, neg_smul, neg_neg] at this
  · rw [map_add, map_smul, hv i hi, smul_zero, add_zero]
    exact hi

lemma sub_mem_dirs {I : Set ι} {x y : E} (hx : x ∈ wall a b I) (hy : y ∈ wall a b I) :
    x - y ∈ dirs a I := fun i hi => by rw [map_sub, hx.2 i hi, hy.2 i hi, sub_self]

/-- The set `P_{I(x)}` spans exactly the common zeros of the `a i` with `i ∈ I(x)`. -/
lemma span_wall [Finite ι] {x : E} (hx : x ∈ poly a b) :
    vectorSpan ℝ (wall a b (tight a b x)) = dirs a (tight a b x) := by
  apply le_antisymm
  · rw [vectorSpan, Submodule.span_le]
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact sub_mem_dirs hy hz
  · intro v hv
    obtain ⟨ε, he, h⟩ := step_dirs hx hv
    have k := vsub_mem_vectorSpan ℝ (h ε (abs_of_pos he).le) (mem_wall_tight hx)
    rw [vsub_eq_sub, add_sub_cancel_left] at k
    simpa [smul_smul, inv_mul_cancel₀ he.ne'] using Submodule.smul_mem _ ε⁻¹ k

/-- On the way from `y ∈ P_{I(x)}` to `x` no further equality appears before `y`. -/
lemma tight_mix {x y : E} (hx : x ∈ poly a b) (hy : y ∈ wall a b (tight a b x)) {t : ℝ}
    (h0 : 0 < t) (h1 : t ≤ 1) : tight a b (y + t • (x - y)) = tight a b x := by
  ext i
  simp only [tight, mem_ofPred_eq, map_add, map_smul, map_sub, smul_eq_mul]
  constructor
  · intro h
    by_contra n
    have p : a i x < b i := lt_of_le_of_ne (hx i) n
    have q := hy.1 i
    nlinarith [mul_pos h0 (sub_pos.mpr p), mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr q)]
  · intro h
    rw [hy.2 i h, h, sub_self, mul_zero, add_zero]

/-- The set `P_I` is again given by finitely many inequalities. -/
lemma wall_eq_poly (I : Set ι) :
    wall a b I = poly (Sum.elim a fun i : I => -a i) (Sum.elim b fun i : I => -b i) := by
  ext x
  constructor
  · rintro ⟨h, k⟩ (i | i)
    · exact h i
    · exact (neg_le_neg_iff.mpr (k i i.2).ge)
  · intro h
    exact ⟨fun i => h (.inl i), fun i hi =>
      le_antisymm (h (.inl i)) (neg_le_neg_iff.mp (h (.inr ⟨i, hi⟩)))⟩

/-- The inequalities of a plane section `P ∩ {u = r}`: two more. -/
def cutA (a : ι → E →ₗ[ℝ] ℝ) (u : E →ₗ[ℝ] ℝ) : ι ⊕ Fin 2 → E →ₗ[ℝ] ℝ := Sum.elim a ![u, -u]

/-- The bounds of a plane section. -/
def cutB (b : ι → ℝ) (r : ℝ) : ι ⊕ Fin 2 → ℝ := Sum.elim b ![r, -r]

lemma poly_cut (u : E →ₗ[ℝ] ℝ) (r : ℝ) :
    poly (cutA a u) (cutB b r) = poly a b ∩ {x | u x = r} := by
  ext x
  constructor
  · intro h
    exact ⟨fun i => h (.inl i),
      le_antisymm (h (.inr 0)) (neg_le_neg_iff.mp (h (.inr 1)))⟩
  · rintro ⟨h, k⟩ (i | i)
    · exact h i
    · change u x = r at k
      fin_cases i
      · exact k.le
      · exact neg_le_neg k.ge

/-- In a section one plane is added to the walls through `x`. -/
lemma dirs_cut {u : E →ₗ[ℝ] ℝ} {r : ℝ} {x : E} (hx : u x = r) :
    dirs (cutA a u) (tight (cutA a u) (cutB b r) x) = dirs a (tight a b x) ⊓ LinearMap.ker u := by
  ext v
  constructor
  · exact fun h => ⟨fun i hi => h (.inl i) hi, h (.inr 0) hx⟩
  · rintro ⟨h, k⟩ (i | i) hi
    · exact h i hi
    · have k : u v = 0 := k
      fin_cases i
      · exact k
      · exact neg_eq_zero.mpr k

lemma wall_cut {u : E →ₗ[ℝ] ℝ} {r : ℝ} {x : E} (_ : u x = r) :
    wall (cutA a u) (cutB b r) (tight (cutA a u) (cutB b r) x) =
      wall a b (tight a b x) ∩ {y | u y = r} := by
  ext y
  constructor
  · rintro ⟨h, k⟩
    rw [poly_cut] at h
    exact ⟨⟨h.1, fun i hi => k (.inl i) hi⟩, h.2⟩
  · rintro ⟨⟨h, k⟩, l⟩
    refine ⟨by rw [poly_cut]; exact ⟨h, l⟩, ?_⟩
    rintro (i | i) hi
    · exact k i hi
    · have l : u y = r := l
      fin_cases i
      · exact l
      · exact congrArg Neg.neg l

end Walls

end Arche.Lessons.Polytopes.Shared
