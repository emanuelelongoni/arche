import Arche.Lessons.RootSystems.CartanMatrix

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared Arche.Lessons.RootSystems.Simple
  Arche.Lessons.RootSystems.WeylGroup Arche.Lessons.RootSystems.CartanMatrix
namespace Arche.Lessons.RootSystems.RankTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Φ : Set E}

/-! ### A set of vectors with integer coordinates -/

section Model
variable {ι : Type*} [Fintype ι]
/-- The vectors of `E` whose coordinates form an element of `S`. -/
def model (J : E →ₗ[ℝ] (ι → ℝ)) (S : Finset (ι → ℤ)) : Set E :=
  {x | ∃ a ∈ S, J x = fun i => (a i : ℝ)}

variable {J : E →ₗ[ℝ] (ι → ℝ)} (hJ : ∀ x y, ⟪x, y⟫ = ∑ i, J x i * J y i) {S : Finset (ι → ℤ)}
include hJ

lemma J_injective : Function.Injective J := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have := hJ x x
  simpa [hx] using this

lemma inner_int {x y : E} {a b : ι → ℤ} (hx : J x = fun i => (a i : ℝ))
    (hy : J y = fun i => (b i : ℝ)) : ⟪x, y⟫ = ((∑ i, a i * b i : ℤ) : ℝ) := by
  rw [hJ, hx, hy]; push_cast; rfl

/-- The conditions of a root system, checked with integers. -/
theorem model_isRootSystem (hspan : Submodule.span ℝ (model J S) = ⊤) (h0 : (0 : ι → ℤ) ∉ S)
    (h1 : ∀ a ∈ S, ∀ b ∈ S, ∃ k ∈ Finset.Icc (-3 : ℤ) 3,
      2 * ∑ i, b i * a i = k * ∑ i, a i * a i ∧ (fun i => b i - k * a i) ∈ S)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, (∀ i j, a i * b j = a j * b i) →
      b = a ∨ b = fun i => -a i) : IsRootSystem (model J S) := by
  have hne : ∀ x ∈ model J S, x ≠ 0 := by
    rintro x ⟨a, ha, hx⟩ rfl
    apply h0
    convert ha
    funext i
    have := congrFun hx i
    simp only [map_zero, Pi.zero_apply] at this ⊢
    exact_mod_cast this
  have hn : ∀ x ∈ model J S, ∀ y ∈ model J S, ∃ k : ℤ, n y x = k ∧ s x y ∈ model J S := by
    rintro x hx' y ⟨b, hb, hy⟩
    obtain ⟨a, ha, hx⟩ := id hx'
    obtain ⟨k, _, h3, h4⟩ := h1 a ha b hb
    have h5 : n y x = k := by
      have := inner_self_pos (hne x hx')
      rw [n, div_eq_iff this.ne', inner_int hJ hx hx, inner_int hJ hy hx]
      exact_mod_cast h3
    refine ⟨k, h5, _, h4, ?_⟩
    funext i
    simp [s_apply, h5, hx, hy]
  constructor
  · refine Set.Finite.of_finite_image (f := J) ?_ (J_injective hJ).injOn
    refine (S.finite_toSet.image fun a : ι → ℤ => fun i => (a i : ℝ)).subset ?_
    rintro _ ⟨x, ⟨a, ha, hx⟩, rfl⟩
    exact ⟨a, ha, hx.symm⟩
  · exact fun h3 => hne 0 h3 rfl
  · exact hspan
  · exact fun x hx y hy => (hn x hx y hy).choose_spec.2
  · exact fun x hx y hy => ⟨_, (hn x hx y hy).choose_spec.1⟩
  · rintro x hx' c ⟨b, hb, hy⟩
    obtain ⟨a, ha, hx⟩ := id hx'
    have hcab : ∀ i, c * a i = b i := fun i => by
      have := congrFun hy i
      rw [map_smul, Pi.smul_apply, hx] at this
      simpa using this
    have h3 : ∀ i j, a i * b j = a j * b i := fun i j => by
      have : (a i * b j : ℝ) = a j * b i := by rw [← hcab, ← hcab]; ring
      exact_mod_cast this
    have key : ∀ d : ℝ, (∀ i, (b i : ℝ) = d * a i) → c = d := by
      intro d hd
      have h4 : (c - d) • x = 0 := by
        apply J_injective hJ
        funext i
        rw [map_smul, map_zero, Pi.smul_apply, hx]
        simp only [smul_eq_mul, Pi.zero_apply]
        linear_combination hcab i + hd i
      rcases smul_eq_zero.1 h4 with h5 | h5
      · linarith
      · exact absurd h5 (hne x hx')
    rcases h2 a ha b hb h3 with rfl | rfl
    · exact Or.inl (key 1 fun i => by ring)
    · exact Or.inr (key (-1) fun i => by push_cast; ring)

lemma model_ncard (hS : ∀ a ∈ S, ∃ x, J x = fun i => (a i : ℝ)) :
    (model J S).ncard = S.card := by
  classical
  rw [← Set.ncard_coe_finset]
  choose! f hf using hS
  symm
  refine Set.ncard_congr (fun a _ => f a) (fun a ha => ⟨a, ha, hf a ha⟩) ?_ ?_
  · intro a b ha hb hab
    have h3 := (hf a ha).symm.trans ((congrArg J hab).trans (hf b hb))
    funext i
    have := congrFun h3 i
    exact_mod_cast this
  · rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, J_injective hJ (by rw [hf a ha, hx])⟩
end Model

/-! ### A test for simple roots -/

/-- If all products with `v` are integers different from `0`, then `v` is regular and a root
with the product `1` is simple, because it is not a sum of two positive roots. -/
lemma simple_of_one {v : E} (hint : ∀ δ ∈ Φ, ∃ k : ℤ, k ≠ 0 ∧ ⟪v, δ⟫ = k)
    {α : E} (hα : α ∈ Φ) (h1 : ⟪v, α⟫ = 1) : α ∈ simple Φ v := by
  refine ⟨⟨hα, by rw [h1]; exact one_pos⟩, ?_⟩
  have key : ∀ β ∈ pos Φ v, 1 ≤ ⟪v, β⟫ := by
    rintro β ⟨hβ, h2⟩
    obtain ⟨k, _, h3⟩ := hint β hβ
    rw [h3] at h2 ⊢
    exact_mod_cast h2
  rintro ⟨β, hβ, γ, hγ, rfl⟩
  rw [inner_add_right] at h1
  linarith [key β hβ, key γ hγ]

lemma regular_of_int {v : E} (hint : ∀ δ ∈ Φ, ∃ k : ℤ, k ≠ 0 ∧ ⟪v, δ⟫ = k) : Regular Φ v := by
  intro δ hδ
  obtain ⟨k, h1, h2⟩ := hint δ hδ
  rw [h2]; exact_mod_cast h1

/-- The test: `dim E` different roots with the product `1` are all the simple roots. -/
theorem numbering_of_one (h : IsRootSystem Φ) {v : E}
    (hint : ∀ δ ∈ Φ, ∃ k : ℤ, k ≠ 0 ∧ ⟪v, δ⟫ = k) {ι : Type*} [Fintype ι] (f : ι → E)
    (hf : Function.Injective f) (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hΦ : ∀ i, f i ∈ Φ) (h1 : ∀ i, ⟪v, f i⟫ = 1) :
    ∃ a : ι ≃ simple Φ v, ∀ i, (a i : E) = f i := by
  have := (finite_simple (v := v) h).fintype
  let g : ι → simple Φ v := fun i => ⟨f i, simple_of_one hint (hΦ i) (h1 i)⟩
  have hg : Function.Injective g := fun i j hij => hf (congrArg Subtype.val hij)
  have h2 : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
    ⟨hg, by rw [hcard, Module.finrank_eq_card_basis (basis h (regular_of_int hint))]⟩
  exact ⟨Equiv.ofBijective g h2, fun i => rfl⟩

/-! ### Step 1: four Cartan matrices -/

/-- The four matrices. The two entries outside the diagonal are `n(α, β)` and `n(β, α)`. -/
def mat (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![2, p; q, 2]

/-- Step 1. -/
theorem four_matrices (h : IsRootSystem Φ) (h2 : Module.finrank ℝ E = 2) {v : E}
    (hv : Regular Φ v) : ∃ a : Fin 2 ≃ simple Φ v, ‖(a 0 : E)‖ ≤ ‖(a 1 : E)‖ ∧
      (cartan a = mat 0 0 ∨ cartan a = mat (-1) (-1) ∨ cartan a = mat (-1) (-2) ∨
        cartan a = mat (-1) (-3)) := by
  have := (finite_simple (v := v) h).fintype
  have hcard : Fintype.card (simple Φ v) = 2 := by
    rw [← h2, Module.finrank_eq_card_basis (basis h hv)]
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 ≃ simple Φ v, ‖(a 0 : E)‖ ≤ ‖(a 1 : E)‖ := by
    let a := (Fintype.equivFinOfCardEq hcard).symm
    rcases le_total ‖(a 0 : E)‖ ‖(a 1 : E)‖ with h3 | h3
    · exact ⟨a, h3⟩
    · exact ⟨(Equiv.swap 0 1).trans a, by simpa using h3⟩
  refine ⟨a, ha, ?_⟩
  have hs : ∀ i, (a i : E) ∈ simple Φ v := fun i => (a i).2
  have hne : (a 1 : E) ≠ a 0 := fun h3 => by simpa using a.injective (Subtype.ext h3)
  have hne' : (a 1 : E) ≠ -a 0 := fun h3 => by
    have h4 := (hs 1).1.2
    rw [h3, inner_neg_right] at h4
    linarith [(hs 0).1.2]
  have h3 := inner_nonpos h hv (hs 0) (hs 1) hne.symm
  have h4 : ¬ 0 < n (a 0 : E) (a 1 : E) := by
    rw [n_pos_iff (h.ne_zero (simple_subset (hs 1)))]; exact not_lt.2 h3
  have h5 : ∀ p q : ℝ, n (a 0 : E) (a 1 : E) = p → n (a 1 : E) (a 0 : E) = q →
      cartan a = mat p q := by
    intro p q hp hq
    ext i j
    fin_cases i <;> fin_cases j
    · exact n_self (h.ne_zero (simple_subset (hs 0)))
    · exact hp
    · exact hq
    · exact n_self (h.ne_zero (simple_subset (hs 1)))
  rcases Angles.table h (simple_subset (hs 0)) (simple_subset (hs 1)) hne hne' ha with
    h | h | h | h | h | h | h
  · exact Or.inl (h5 _ _ h.1 h.2.1)
  · exact absurd (by rw [h.1]; exact one_pos) h4
  · exact Or.inr (Or.inl (h5 _ _ h.1 h.2.1))
  · exact absurd (by rw [h.1]; exact one_pos) h4
  · exact Or.inr (Or.inr (Or.inl (h5 _ _ h.1 h.2.1)))
  · exact absurd (by rw [h.1]; exact one_pos) h4
  · exact Or.inr (Or.inr (Or.inr (h5 _ _ h.1 h.2.1)))

/-! ### Step 2: the four systems -/

/-- The plane `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)
/-- The plane `x₁ + x₂ + x₃ = 0` in `ℝ³`. -/
def plane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | x 0 + x 1 + x 2 = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at *; linear_combination hx + hy
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at *; linear_combination c * hx

/-- The unit vectors. -/
def e {k : ℕ} (i : Fin k) : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1

def A1A1 : Set R2 := {e 0, -e 0, e 1, -e 1}
def A2 : Set plane := {x | ∃ i j, i ≠ j ∧ (x : EuclideanSpace ℝ (Fin 3)) = e i - e j}
def B2 : Set R2 :=
  {e 0, -e 0, e 1, -e 1, e 0 + e 1, e 0 - e 1, -e 0 + e 1, -e 0 - e 1}
def G2 : Set plane := {x | (∃ i j, i ≠ j ∧ (x : EuclideanSpace ℝ (Fin 3)) = e i - e j) ∨
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ((x : EuclideanSpace ℝ (Fin 3)) = (2 : ℝ) • e i - e j - e k ∨
      (x : EuclideanSpace ℝ (Fin 3)) = -((2 : ℝ) • e i - e j - e k))}

/-- Coordinates on the two planes. -/
def J2 : R2 →ₗ[ℝ] (Fin 2 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
def J3 : plane →ₗ[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ₗ plane.subtype
lemma J2_apply (x : R2) (i) : J2 x i = x i := rfl
lemma J3_apply (x : plane) (i) : J3 x i = (x : EuclideanSpace ℝ (Fin 3)) i := rfl
lemma J2_inner (x y : R2) : ⟪x, y⟫ = ∑ i, J2 x i * J2 y i := by
  simp [PiLp.inner_apply, J2_apply, mul_comm]
lemma J3_inner (x y : plane) : ⟪x, y⟫ = ∑ i, J3 x i * J3 y i := by
  rw [Submodule.coe_inner]
  simp [PiLp.inner_apply, J3_apply, mul_comm]

def SA1A1 : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
def SB2 : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![-1, 0], ![0, 1], ![0, -1], ![1, 1], ![1, -1], ![-1, 1], ![-1, -1]}
def SA2 : Finset (Fin 3 → ℤ) :=
  {![1, -1, 0], ![-1, 1, 0], ![0, 1, -1], ![0, -1, 1], ![1, 0, -1], ![-1, 0, 1]}
def SG2 : Finset (Fin 3 → ℤ) :=
  {![1, -1, 0], ![-1, 1, 0], ![0, 1, -1], ![0, -1, 1], ![1, 0, -1], ![-1, 0, 1],
   ![2, -1, -1], ![-2, 1, 1], ![-1, 2, -1], ![1, -2, 1], ![-1, -1, 2], ![1, 1, -2]}

lemma J2_eq (x y : R2) : x = y ↔ J2 x = J2 y := (J_injective J2_inner).eq_iff.symm

lemma A1A1_eq : A1A1 = model J2 SA1A1 := by
  ext x
  simp only [A1A1, model, SA1A1, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Set.mem_ofPred_eq, J2_eq]
  simp [funext_iff, Fin.forall_fin_two, J2_apply, e]

lemma B2_eq : B2 = model J2 SB2 := by
  ext x
  simp only [B2, model, SB2, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Set.mem_ofPred_eq, J2_eq]
  simp [funext_iff, Fin.forall_fin_two, J2_apply, e]

lemma coe_eq (x : plane) (y : EuclideanSpace ℝ (Fin 3)) :
    (x : EuclideanSpace ℝ (Fin 3)) = y ↔ J3 x = fun i => y i := by
  constructor
  · intro h1; funext i; rw [J3_apply, h1]
  · intro h1; ext i; exact congrFun h1 i

lemma A2_eq : A2 = model J3 SA2 := by
  ext x
  simp only [A2, model, SA2, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, Set.mem_ofPred_eq, coe_eq]
  simp only [Fin.exists_fin_succ, funext_iff, Fin.forall_fin_succ, e]
  simp
  tauto

lemma G2_eq : G2 = model J3 SG2 := by
  ext x
  simp only [G2, model, SG2, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, Set.mem_ofPred_eq, coe_eq]
  simp only [Fin.exists_fin_succ, funext_iff, Fin.forall_fin_succ, e]
  simp
  generalize (J3 x 0 = 1 ∧ J3 x 1 = -1 ∧ J3 x 2 = 0) = p0
  generalize (J3 x 0 = -1 ∧ J3 x 1 = 1 ∧ J3 x 2 = 0) = p1
  generalize (J3 x 0 = 0 ∧ J3 x 1 = 1 ∧ J3 x 2 = -1) = p2
  generalize (J3 x 0 = 0 ∧ J3 x 1 = -1 ∧ J3 x 2 = 1) = p3
  generalize (J3 x 0 = 1 ∧ J3 x 1 = 0 ∧ J3 x 2 = -1) = p4
  generalize (J3 x 0 = -1 ∧ J3 x 1 = 0 ∧ J3 x 2 = 1) = p5
  generalize (J3 x 0 = 2 ∧ J3 x 1 = -1 ∧ J3 x 2 = -1) = p6
  generalize (J3 x 0 = -2 ∧ J3 x 1 = 1 ∧ J3 x 2 = 1) = p7
  generalize (J3 x 0 = -1 ∧ J3 x 1 = 2 ∧ J3 x 2 = -1) = p8
  generalize (J3 x 0 = 1 ∧ J3 x 1 = -2 ∧ J3 x 2 = 1) = p9
  generalize (J3 x 0 = -1 ∧ J3 x 1 = -1 ∧ J3 x 2 = 2) = p10
  generalize (J3 x 0 = 1 ∧ J3 x 1 = 1 ∧ J3 x 2 = -2) = p11
  constructor <;> intro h <;> tauto

/-- The element `(a, b, -a-b)` of the plane. -/
def mk3 (a b : ℝ) : plane := ⟨!₂[a, b, -a - b], by
  change a + b + (-a - b) = 0; ring⟩
lemma J3_mk3 (a b : ℝ) : J3 (mk3 a b) = ![a, b, -a - b] := by
  funext i; fin_cases i <;> rfl
lemma J2_mk (a b : ℝ) : J2 !₂[a, b] = ![a, b] := by
  funext i; fin_cases i <;> rfl
lemma J3_sum (x : plane) : J3 x 2 = -J3 x 0 - J3 x 1 := by
  have : J3 x 0 + J3 x 1 + J3 x 2 = 0 := x.2
  linarith

/-- The plane has dimension `2`. -/
lemma finrank_plane : Module.finrank ℝ plane = 2 := by
  let f : plane ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![J3 x 0, J3 x 1]
      map_add' := fun x y => by funext i; fin_cases i <;> simp
      map_smul' := fun c x => by funext i; fin_cases i <;> simp
      invFun := fun y => mk3 (y 0) (y 1)
      left_inv := fun x => J_injective J3_inner (by
        rw [J3_mk3]; funext i; fin_cases i
        · rfl
        · rfl
        · exact (J3_sum x).symm)
      right_inv := fun y => by funext i; fin_cases i <;> simp [J3_mk3] }
  rw [f.finrank_eq]; simp
lemma finrank_R2 : Module.finrank ℝ R2 = 2 := by simp

lemma span2 {S : Finset (Fin 2 → ℤ)} (h1 : ![1, 0] ∈ S) (h2 : ![0, 1] ∈ S) :
    Submodule.span ℝ (model J2 S) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have h3 : x = J2 x 0 • (!₂[1, 0] : R2) + J2 x 1 • (!₂[0, 1] : R2) := by
    apply J_injective J2_inner
    rw [map_add, map_smul, map_smul, J2_mk, J2_mk]
    funext i; fin_cases i <;> simp
  rw [h3]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1, ?_⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2, ?_⟩)) <;>
  · rw [J2_mk]; funext i; fin_cases i <;> simp

lemma span3 {S : Finset (Fin 3 → ℤ)} (h1 : ![1, -1, 0] ∈ S) (h2 : ![0, 1, -1] ∈ S) :
    Submodule.span ℝ (model J3 S) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have h3 : x = J3 x 0 • mk3 1 (-1) + (J3 x 0 + J3 x 1) • mk3 0 1 := by
    apply J_injective J3_inner
    rw [map_add, map_smul, map_smul, J3_mk3, J3_mk3]
    funext i; fin_cases i
    · simp
    · simp
    · simp [J3_sum x]; ring
  rw [h3]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1, ?_⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2, ?_⟩)) <;>
  · rw [J3_mk3]; funext i; fin_cases i <;> simp

lemma surj2 (S : Finset (Fin 2 → ℤ)) : ∀ a ∈ S, ∃ x, J2 x = fun i => (a i : ℝ) :=
  fun a _ => ⟨!₂[(a 0 : ℝ), (a 1 : ℝ)], by rw [J2_mk]; funext i; fin_cases i <;> rfl⟩
lemma surj3 {S : Finset (Fin 3 → ℤ)} (h : ∀ a ∈ S, a 2 = -a 0 - a 1) :
    ∀ a ∈ S, ∃ x, J3 x = fun i => (a i : ℝ) :=
  fun a ha => ⟨mk3 (a 0) (a 1), by
    rw [J3_mk3]; funext i; fin_cases i
    · rfl
    · rfl
    · simp [h a ha]⟩

theorem A1A1_root : IsRootSystem A1A1 := by
  rw [A1A1_eq]
  exact model_isRootSystem J2_inner (span2 (by decide) (by decide)) (by decide) (by decide)
    (by decide)
theorem B2_root : IsRootSystem B2 := by
  rw [B2_eq]
  exact model_isRootSystem J2_inner (span2 (by decide) (by decide)) (by decide)
    (by decide +kernel) (by decide +kernel)
theorem A2_root : IsRootSystem A2 := by
  rw [A2_eq]
  exact model_isRootSystem J3_inner (span3 (by decide) (by decide)) (by decide)
    (by decide +kernel) (by decide +kernel)
theorem G2_root : IsRootSystem G2 := by
  rw [G2_eq]
  exact model_isRootSystem J3_inner (span3 (by decide) (by decide)) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem A1A1_card : A1A1.ncard = 4 := by
  rw [A1A1_eq, model_ncard J2_inner (surj2 _)]; decide
theorem A2_card : A2.ncard = 6 := by
  rw [A2_eq, model_ncard J3_inner (surj3 (by decide))]; decide
theorem B2_card : B2.ncard = 8 := by
  rw [B2_eq, model_ncard J2_inner (surj2 _)]; decide
theorem G2_card : G2.ncard = 12 := by
  rw [G2_eq, model_ncard J3_inner (surj3 (by decide))]; decide

/-- The products of a vector with rational coordinates `w / d` with all roots of a model. -/
lemma model_int {ι : Type*} [Fintype ι] {J : E →ₗ[ℝ] (ι → ℝ)}
    (hJ : ∀ x y, ⟪x, y⟫ = ∑ i, J x i * J y i) {S : Finset (ι → ℤ)} {v : E} (w : ι → ℤ) (d : ℤ)
    (hd : d ≠ 0) (hv : ∀ i, J v i * d = w i)
    (hS : ∀ a ∈ S, ∃ m ∈ Finset.Icc (-5 : ℤ) 5, m ≠ 0 ∧ ∑ i, w i * a i = d * m) :
    ∀ δ ∈ model J S, ∃ k : ℤ, k ≠ 0 ∧ ⟪v, δ⟫ = k := by
  rintro δ ⟨a, ha, hδ⟩
  obtain ⟨m, _, h1, h2⟩ := hS a ha
  refine ⟨m, h1, ?_⟩
  have h3 : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  apply mul_left_cancel₀ h3
  have h4 : ((∑ i, w i * a i : ℤ) : ℝ) = d * m := by rw [h2]; push_cast; ring
  rw [← h4, hJ, hδ, Finset.mul_sum]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [← hv]; ring

/-- `Φ` has, for some choice, simple roots `α, β` with the matrix `mat p q`. -/
def HasMatrix (Φ : Set E) (p q : ℝ) : Prop :=
  ∃ v, Regular Φ v ∧ ∃ a : Fin 2 ≃ simple Φ v, cartan a = mat p q

lemma hasMatrix_of (h : IsRootSystem Φ) (h2 : Module.finrank ℝ E = 2) {v α β : E}
    (hint : ∀ δ ∈ Φ, ∃ k : ℤ, k ≠ 0 ∧ ⟪v, δ⟫ = k) (hα : α ∈ Φ) (hβ : β ∈ Φ)
    (h3 : ⟪v, α⟫ = 1) (h4 : ⟪v, β⟫ = 1) {p q : ℝ} (hp : n α β = p) (hq : n β α = q)
    (hp2 : p ≠ 2) : HasMatrix Φ p q := by
  have hne : α ≠ β := by
    rintro rfl; exact hp2 (hp.symm.trans (n_self (h.ne_zero hα)))
  obtain ⟨a, ha⟩ := numbering_of_one h hint ![α, β]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]) (by simp [h2])
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
  refine ⟨v, regular_of_int hint, a, ?_⟩
  ext i j
  simp only [cartan, ha]
  fin_cases i <;> fin_cases j
  · exact n_self (h.ne_zero hα)
  · exact hp
  · exact hq
  · exact n_self (h.ne_zero hβ)

theorem A1A1_matrix : HasMatrix A1A1 0 0 := by
  refine hasMatrix_of A1A1_root finrank_R2 (v := !₂[1, 1]) (α := !₂[1, 0]) (β := !₂[0, 1])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · rw [A1A1_eq]
    exact model_int J2_inner ![1, 1] 1 one_ne_zero
      (by intro i; rw [J2_mk]; fin_cases i <;> simp) (by decide +kernel)
  · rw [A1A1_eq]
    exact ⟨![1, 0], by decide, by rw [J2_mk]; funext i; fin_cases i <;> simp⟩
  · rw [A1A1_eq]
    exact ⟨![0, 1], by decide, by rw [J2_mk]; funext i; fin_cases i <;> simp⟩
  all_goals simp only [n, J2_inner, J2_mk, Fin.sum_univ_two]; norm_num

theorem B2_matrix : HasMatrix B2 (-1) (-2) := by
  refine hasMatrix_of B2_root finrank_R2 (v := !₂[2, 1]) (α := !₂[0, 1]) (β := !₂[1, -1])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · rw [B2_eq]
    exact model_int J2_inner ![2, 1] 1 one_ne_zero
      (by intro i; rw [J2_mk]; fin_cases i <;> simp) (by decide +kernel)
  · rw [B2_eq]
    exact ⟨![0, 1], by decide, by rw [J2_mk]; funext i; fin_cases i <;> simp⟩
  · rw [B2_eq]
    exact ⟨![1, -1], by decide, by rw [J2_mk]; funext i; fin_cases i <;> simp⟩
  all_goals simp only [n, J2_inner, J2_mk, Fin.sum_univ_two]; norm_num

theorem A2_matrix : HasMatrix A2 (-1) (-1) := by
  refine hasMatrix_of A2_root finrank_plane (v := mk3 1 0) (α := mk3 1 (-1)) (β := mk3 0 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · rw [A2_eq]
    exact model_int J3_inner ![1, 0, -1] 1 one_ne_zero
      (by intro i; rw [J3_mk3]; fin_cases i <;> simp) (by decide +kernel)
  · rw [A2_eq]
    exact ⟨![1, -1, 0], by decide, by rw [J3_mk3]; funext i; fin_cases i <;> simp⟩
  · rw [A2_eq]
    exact ⟨![0, 1, -1], by decide, by rw [J3_mk3]; funext i; fin_cases i <;> simp⟩
  all_goals simp only [n, J3_inner, J3_mk3, Fin.sum_univ_three]; norm_num [Matrix.cons_val_two]

theorem G2_matrix : HasMatrix G2 (-1) (-3) := by
  refine hasMatrix_of G2_root finrank_plane (v := mk3 (-1 / 3) (-4 / 3)) (α := mk3 1 (-1))
    (β := mk3 (-2) 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num)
  · rw [G2_eq]
    exact model_int J3_inner ![-1, -4, 5] 3 (by norm_num)
      (by intro i; rw [J3_mk3]; fin_cases i <;> norm_num) (by decide +kernel)
  · rw [G2_eq]
    exact ⟨![1, -1, 0], by decide, by rw [J3_mk3]; funext i; fin_cases i <;> simp⟩
  · rw [G2_eq]
    exact ⟨![-2, 1, 1], by decide, by rw [J3_mk3]; funext i; fin_cases i <;> norm_num⟩
  all_goals simp only [n, J3_inner, J3_mk3, Fin.sum_univ_three]; norm_num [Matrix.cons_val_two]

/-! ### Step 3 -/

section Final
variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

lemma isomorphic_of_matrix {Φ' : Set E'} (h : IsRootSystem Φ) (h' : IsRootSystem Φ') {p q : ℝ}
    {v : E} (hv : Regular Φ v) (a : Fin 2 ≃ simple Φ v) (ha : cartan a = mat p q)
    (hm : HasMatrix Φ' p q) : Isomorphic Φ Φ' := by
  obtain ⟨v', hv', a', ha'⟩ := hm
  exact ⟨_, phi_isIso h hv h' hv' a a' (ha.trans ha'.symm)⟩

lemma ncard_of_isomorphic {Φ' : Set E'} (hi : Isomorphic Φ Φ') : Φ.ncard = Φ'.ncard := by
  obtain ⟨φ, h1, _⟩ := hi
  rw [← h1, Set.ncard_image_of_injective _ φ.injective]
end Final

/-- The statement that `Φ` is isomorphic to the system with the number `k` in the list
`A₁ × A₁`, `A₂`, `B₂`, `G₂`. -/
def IsoTo (Φ : Set E) (k : Fin 4) : Prop :=
  ![Isomorphic Φ A1A1, Isomorphic Φ A2, Isomorphic Φ B2, Isomorphic Φ G2] k

/-- Certifies grp.root-systems.rank-two.proof: the four sets are root systems of rank `2`,
and every root system of rank `2` is isomorphic to exactly one of them. -/
theorem rank_two :
    ((IsRootSystem A1A1 ∧ IsRootSystem A2 ∧ IsRootSystem B2 ∧ IsRootSystem G2) ∧
      (Module.finrank ℝ R2 = 2 ∧ Module.finrank ℝ plane = 2) ∧
      A1A1.ncard = 4 ∧ A2.ncard = 6 ∧ B2.ncard = 8 ∧ G2.ncard = 12) ∧
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : Set E),
      IsRootSystem Φ → Module.finrank ℝ E = 2 → ∃! k, IsoTo Φ k := by
  refine ⟨⟨⟨A1A1_root, A2_root, B2_root, G2_root⟩, ⟨finrank_R2, finrank_plane⟩,
    A1A1_card, A2_card, B2_card, G2_card⟩, ?_⟩
  intro E _ _ Φ h h2
  have hex : ∃ k, IsoTo Φ k := by
    obtain ⟨v, hv⟩ := h.exists_regular
    obtain ⟨a, _, h3 | h3 | h3 | h3⟩ := four_matrices h h2 hv
    · exact ⟨0, isomorphic_of_matrix h A1A1_root hv a h3 A1A1_matrix⟩
    · exact ⟨1, isomorphic_of_matrix h A2_root hv a h3 A2_matrix⟩
    · exact ⟨2, isomorphic_of_matrix h B2_root hv a h3 B2_matrix⟩
    · exact ⟨3, isomorphic_of_matrix h G2_root hv a h3 G2_matrix⟩
  -- the number of roots tells which one it is
  have hcard : ∀ k, IsoTo Φ k → Φ.ncard = ![4, 6, 8, 12] k := by
    intro k hk
    fin_cases k
    · exact (ncard_of_isomorphic hk).trans A1A1_card
    · exact (ncard_of_isomorphic hk).trans A2_card
    · exact (ncard_of_isomorphic hk).trans B2_card
    · exact (ncard_of_isomorphic hk).trans G2_card
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun l hl => ?_⟩
  have h3 := (hcard l hl).symm.trans (hcard k hk)
  have h4 : Function.Injective (![4, 6, 8, 12] : Fin 4 → ℕ) := by decide
  exact h4 h3

end Arche.Lessons.RootSystems.RankTwo
