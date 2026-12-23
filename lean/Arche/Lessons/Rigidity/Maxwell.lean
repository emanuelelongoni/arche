import Arche.Lessons.Rigidity.Shared

open Matrix Module
open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.Maxwell
open Shared

variable {V : Type*} {d : ℕ}

section
variable [Fintype V]

/-! Step 1: motions and stresses are the kernels of a matrix and of its transpose. -/

/-- The kernel of `R` is the space of the infinitesimal motions. -/
lemma mem_ker_iff (G : SimpleGraph V) (p u : V → Fin d → ℝ) :
    (fun c : V × Fin d => u c.1 c.2) ∈ LinearMap.ker (rigidityMatrix G p).mulVecLin ↔
      u ∈ motions G p := by
  rw [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h x y hxy
    rw [← rigidityMatrix_mulVec G p u hxy, h]; rfl
  · intro h
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y => exact (rigidityMatrix_mulVec G p u (G.mem_edgeSet.1 he)).trans (h x y he)

/-- `∑ ω_xy (R u)_xy = ∑ₓ ⟨force at x, u(x)⟩`: each edge gives one term for each end. -/
lemma pairing (G : SimpleGraph V) (p u : V → Fin d → ℝ) (ω : G.edgeSet → ℝ) :
    ω ⬝ᵥ (rigidityMatrix G p *ᵥ fun c => u c.1 c.2) = ∑ x, force G p ω x ⬝ᵥ u x := by
  rw [dotProduct_mulVec]
  simp only [dotProduct, Fintype.sum_prod_type, vecMul_rigidityMatrix]

/-- The kernel of the transpose is the space of the stresses. -/
lemma ker_transpose (G : SimpleGraph V) (p : V → Fin d → ℝ) :
    LinearMap.ker (rigidityMatrix G p)ᵀ.mulVecLin = stresses G p := by
  ext ω
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
  constructor
  · intro h x
    funext i
    rw [← vecMul_rigidityMatrix, h]; rfl
  · intro h
    funext ⟨x, i⟩
    rw [vecMul_rigidityMatrix, h x]; rfl

/-- `dim M = dn - r`. -/
lemma finrank_motions (G : SimpleGraph V) (p : V → Fin d → ℝ) :
    (rigidityMatrix G p).rank + finrank ℝ (motions G p) = d * Fintype.card V := by
  have e : motions G p ≃ₗ[ℝ] LinearMap.ker (rigidityMatrix G p).mulVecLin :=
    LinearEquiv.ofSubmodules (LinearEquiv.curry ℝ ℝ V (Fin d)).symm _ _ (by
      ext w
      rw [Submodule.mem_map_equiv]
      exact (mem_ker_iff G p (Function.curry w)).symm)
  have h := (rigidityMatrix G p).mulVecLin.finrank_range_add_finrank_ker
  rw [← e.finrank_eq, finrank_range_mulVecLin, finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, mul_comm] at h
  exact h

/-- `dim S = m - r`, as a matrix and its transpose have the same rank. -/
lemma finrank_stresses (G : SimpleGraph V) (p : V → Fin d → ℝ) :
    (rigidityMatrix G p).rank + finrank ℝ (stresses G p) = G.edgeSet.ncard := by
  have h := (rigidityMatrix G p)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [ker_transpose, finrank_range_mulVecLin, rank_transpose, finrank_fintype_fun_eq_card] at h
  rw [h, Set.ncard_eq_toFinset_card', Set.toFinset_card]

end

/-! Step 2: the trivial motions. -/

lemma skew_apply {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (i j : Fin d) :
    A j i = - A i j := congrFun (congrFun hA i) j

/-- A skew matrix sends each vector to an orthogonal one. -/
lemma skew_dot {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) (z : Fin d → ℝ) :
    z ⬝ᵥ (A *ᵥ z) = 0 := by
  have h : z ⬝ᵥ (A *ᵥ z) = - (z ⬝ᵥ (A *ᵥ z)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  linarith

/-- The space of the pairs `(A,b)` with `A` skew, given by the entries `a_ij` for `i<j`. -/
abbrev Pairs (d : ℕ) := ({q : Fin d × Fin d // q.1 < q.2} → ℝ) × (Fin d → ℝ)

/-- The skew matrix with the given entries over the diagonal. -/
def skew (a : {q : Fin d × Fin d // q.1 < q.2} → ℝ) : Matrix (Fin d) (Fin d) ℝ := fun i j =>
  if h : i < j then a ⟨(i, j), h⟩ else if h : j < i then - a ⟨(j, i), h⟩ else 0

lemma skew_transpose (a : {q : Fin d × Fin d // q.1 < q.2} → ℝ) : (skew a)ᵀ = - skew a := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [skew, h, h.not_gt]
  · simp [skew]
  · simp [skew, h, h.not_gt]

lemma skew_surj {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A) :
    skew (fun q => A q.1.1 q.1.2) = A := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [skew, h]
  · have := skew_apply hA i i
    simp only [skew, lt_irrefl, dite_false]; linarith
  · simp [skew, h, h.not_gt, skew_apply hA j i]

lemma skew_eq_zero {a : {q : Fin d × Fin d // q.1 < q.2} → ℝ} (h : skew a = 0) : a = 0 := by
  funext ⟨⟨i, j⟩, hij⟩
  have hij' : i < j := hij
  simpa [skew, hij'] using congrFun (congrFun h i) j

/-- `(A,b) ↦ (x ↦ A p(x) + b)`. -/
def toMotion (p : V → Fin d → ℝ) : Pairs d →ₗ[ℝ] (V → Fin d → ℝ) where
  toFun q x := skew q.1 *ᵥ p x + q.2
  map_add' := by
    intro q r
    funext x
    have : skew (q.1 + r.1) = skew q.1 + skew r.1 := by
      ext i j; simp only [skew, Matrix.add_apply]; split_ifs <;> simp [add_comm]
    simp only [Prod.fst_add, Prod.snd_add, this, add_mulVec, Pi.add_apply]
    abel
  map_smul' := by
    intro c q
    funext x
    have : skew (c • q.1) = c • skew q.1 := by
      ext i j; simp only [skew, Matrix.smul_apply]; split_ifs <;> simp
    simp only [Prod.smul_fst, Prod.smul_snd, this, smul_mulVec, Pi.smul_apply, smul_add,
      RingHom.id_apply]

/-- The space `T` of the trivial motions. -/
def trivials (p : V → Fin d → ℝ) : Submodule ℝ (V → Fin d → ℝ) := LinearMap.range (toMotion p)

lemma mem_trivials {p u : V → Fin d → ℝ} : u ∈ trivials p ↔ IsTrivial p u := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨skew q.1, skew_transpose q.1, q.2, fun _ => rfl⟩
  · rintro ⟨A, hA, b, hu⟩
    exact ⟨(fun q => A q.1.1 q.1.2, b), funext fun x => by simp [toMotion, skew_surj hA, hu x]⟩

/-- `T ⊆ M`. -/
lemma trivials_le (G : SimpleGraph V) (p : V → Fin d → ℝ) : trivials p ≤ motions G p := by
  intro u hu x y _
  obtain ⟨A, hA, b, h⟩ := mem_trivials.1 hu
  have : u x - u y = A *ᵥ (p x - p y) := by rw [h, h, mulVec_sub]; abel
  rw [this, skew_dot hA]

/-- The pairs `(A,b)` form a space of dimension `d(d-1)/2 + d = d(d+1)/2`. -/
lemma finrank_pairs (d : ℕ) : finrank ℝ (Pairs d) = d * (d + 1) / 2 := by
  have h : Fintype.card {q : Fin d × Fin d // q.1 < q.2} = ∑ j : Fin d, (j : ℕ) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun i : Fin d => i < j) = Finset.Iio j := by ext; simp
    rw [this, Fin.card_Iio]
  rw [finrank_prod, finrank_fintype_fun_eq_card, finrank_fin_fun, h,
    Fin.sum_univ_eq_sum_range (fun i => i) d]
  have := Finset.sum_range_succ_comm (fun i => i) d
  have := Finset.sum_range_id_mul_two (d + 1)
  simp only [Nat.add_sub_cancel] at this
  rw [mul_comm d]
  omega

/-- If `(A,b)` is mapped to `0`, then `A` kills all differences of the points. -/
lemma kills {p : V → Fin d → ℝ} {q : Pairs d} (h : toMotion p q = 0) (x y : V) :
    skew q.1 *ᵥ (p x - p y) = 0 := by
  have hx : skew q.1 *ᵥ p x + q.2 = 0 := congrFun h x
  have hy : skew q.1 *ᵥ p y + q.2 = 0 := congrFun h y
  rw [mulVec_sub, eq_neg_of_add_eq_zero_left hx, eq_neg_of_add_eq_zero_left hy, sub_self]

/-- It is enough that `A = 0`; then `b = 0`. -/
lemma injective_of [Nonempty V] {p : V → Fin d → ℝ}
    (h : ∀ q : Pairs d, toMotion p q = 0 → skew q.1 = 0) : Function.Injective (toMotion p) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have h0 := h q hq
  obtain ⟨x⟩ := ‹Nonempty V›
  have hx : skew q.1 *ᵥ p x + q.2 = 0 := congrFun hq x
  rw [h0, zero_mulVec, zero_add] at hx
  exact Prod.ext (skew_eq_zero h0) hx

/-- The points lie in one hyperplane. -/
def InHyperplane (p : V → Fin d → ℝ) : Prop :=
  ∃ a : Fin d → ℝ, a ≠ 0 ∧ ∃ c : ℝ, ∀ x, a ⬝ᵥ p x = c

/-- Outside a hyperplane the differences span the space, so the map is injective. -/
lemma injective_of_hyperplane [Nonempty V] {p : V → Fin d → ℝ} (hp : ¬ InHyperplane p) :
    Function.Injective (toMotion p) := by
  let D : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ {z | ∃ x y, z = p x - p y}
  have hD : D = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := D.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    have hfa : ∀ z, f z = (fun i => f (Pi.single i 1)) ⬝ᵥ z := by
      intro z
      conv_lhs => rw [pi_eq_sum_univ' z, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨x₀⟩ := ‹Nonempty V›
    refine hp ⟨fun i => f (Pi.single i 1), ?_, f (p x₀), fun x => ?_⟩
    · intro h0
      apply hf
      ext z
      rw [LinearMap.comp_apply, hfa, h0, zero_dotProduct]; rfl
    · rw [← hfa]
      have : f (p x - p x₀) = 0 := hle (Submodule.subset_span ⟨x, x₀, rfl⟩)
      rw [map_sub] at this
      linarith
  refine injective_of fun q hq => ?_
  have hle : D ≤ LinearMap.ker (skew q.1).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    exact kills hq x y
  rw [hD, top_le_iff, LinearMap.ker_eq_top] at hle
  ext i j
  have := congrFun (LinearMap.congr_fun hle (Pi.single j 1)) i
  simpa using this

/-- In the plane two different points are enough. -/
lemma injective_of_plane {p : V → Fin 2 → ℝ} {x y : V} (hxy : p x ≠ p y) :
    Function.Injective (toMotion p) := by
  have : Nonempty V := ⟨x⟩
  refine injective_of fun q hq => ?_
  have hA := skew_transpose q.1
  have h := kills hq x y
  set A := skew q.1
  -- `A = !![0, -c; c, 0]`
  have h00 : A 0 0 = 0 := by have := skew_apply hA 0 0; linarith
  have h11 : A 1 1 = 0 := by have := skew_apply hA 1 1; linarith
  have h01 : A 0 1 = - A 1 0 := skew_apply hA 1 0
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, h00, h11, h01, Pi.zero_apply] at e0 e1
  have hc : A 1 0 = 0 := by
    by_contra hc
    apply hxy
    have z0 : (p x - p y) 0 = 0 := by simpa [hc] using e1
    have z1 : (p x - p y) 1 = 0 := by simpa [hc] using e0
    funext i
    fin_cases i
    · exact sub_eq_zero.1 z0
    · exact sub_eq_zero.1 z1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h01, hc]

lemma finrank_trivials_le (p : V → Fin d → ℝ) :
    finrank ℝ (trivials p) ≤ d * (d + 1) / 2 :=
  (LinearMap.finrank_range_le _).trans (finrank_pairs d).le

lemma finrank_trivials_eq {p : V → Fin d → ℝ} (h : Function.Injective (toMotion p)) :
    finrank ℝ (trivials p) = d * (d + 1) / 2 :=
  (LinearMap.finrank_range_of_inj h).trans (finrank_pairs d)

/-! The three parts. -/

variable [Fintype V]

/-- geo.rigidity.maxwell.proof, (a): `dim M - dim S = dn - m`. -/
theorem partA (G : SimpleGraph V) (p : V → Fin d → ℝ) :
    (finrank ℝ (motions G p) : ℤ) - finrank ℝ (stresses G p) =
      d * Fintype.card V - G.edgeSet.ncard := by
  have h1 := finrank_motions G p
  have h2 := finrank_stresses G p
  zify at h1 h2
  linarith

/-- Step 3: subtract `dim T`. -/
lemma difference (G : SimpleGraph V) (p : V → Fin d → ℝ)
    (hT : finrank ℝ (trivials p) = d * (d + 1) / 2) :
    (finrank ℝ (motions G p ⧸ (trivials p).submoduleOf (motions G p)) : ℤ)
      - finrank ℝ (stresses G p) =
      d * Fintype.card V - ((d * (d + 1) / 2 : ℕ) : ℤ) - G.edgeSet.ncard := by
  have h1 := partA G p
  have h2 := ((trivials p).submoduleOf (motions G p)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (trivials_le G p)).finrank_eq, hT] at h2
  zify at h2
  push_cast at h2 ⊢
  linarith

/-- geo.rigidity.maxwell.proof. The count of motions and stresses, parts (a), (b) and (c). -/
theorem maxwell [Nonempty V] (G : SimpleGraph V) (p : V → Fin d → ℝ) :
    -- (a)
    (finrank ℝ (motions G p) : ℤ) - finrank ℝ (stresses G p) =
      d * Fintype.card V - G.edgeSet.ncard ∧
    -- (b)
    ((∀ u, u ∈ trivials p ↔ IsTrivial p u) ∧ trivials p ≤ motions G p ∧
      finrank ℝ (trivials p) ≤ d * (d + 1) / 2 ∧
      (¬ InHyperplane p → finrank ℝ (trivials p) = d * (d + 1) / 2) ∧
      (d = 2 → (∃ x y, p x ≠ p y) → finrank ℝ (trivials p) = d * (d + 1) / 2)) ∧
    -- (c)
    (finrank ℝ (trivials p) = d * (d + 1) / 2 →
      (finrank ℝ (motions G p ⧸ (trivials p).submoduleOf (motions G p)) : ℤ)
        - finrank ℝ (stresses G p) =
        d * Fintype.card V - ((d * (d + 1) / 2 : ℕ) : ℤ) - G.edgeSet.ncard ∧
      (InfRigid G p →
        (d * Fintype.card V : ℤ) - ((d * (d + 1) / 2 : ℕ) : ℤ) ≤ G.edgeSet.ncard ∧
        ((G.edgeSet.ncard : ℤ) = d * Fintype.card V - ((d * (d + 1) / 2 : ℕ) : ℤ) ↔
          stresses G p = ⊥))) := by
  refine ⟨partA G p, ⟨fun _ => mem_trivials, trivials_le G p, finrank_trivials_le p,
    fun h => finrank_trivials_eq (injective_of_hyperplane h), ?_⟩, fun hT => ⟨difference G p hT, ?_⟩⟩
  · rintro rfl ⟨x, y, hxy⟩
    exact finrank_trivials_eq (injective_of_plane hxy)
  · intro hr
    have hMT : motions G p = trivials p :=
      le_antisymm (fun u hu => mem_trivials.2 (hr u hu)) (trivials_le G p)
    have h := partA G p
    rw [hMT, hT] at h
    rw [← Submodule.finrank_eq_zero (R := ℝ)]
    constructor
    · linarith [Int.natCast_nonneg (finrank ℝ (stresses G p))]
    · constructor
      · intro hm
        have : (finrank ℝ (stresses G p) : ℤ) = 0 := by linarith
        exact_mod_cast this
      · intro h0
        rw [h0] at h
        push_cast at h ⊢
        linarith

end Arche.Lessons.Rigidity.Maxwell
