import Arche.Lessons.RootSystems.LongestElement

/-!
The root system `B_r` of all `±e_i` and `±e_i ± e_j` in `ℝ^r`: its Weyl group is the group of
signed permutations, `w₀ = -id`, and the product of the simple reflections has the order `2r`.
The coordinates are numbered `0, …, r - 1`.
-/

noncomputable section
open scoped RealInnerProductSpace
open Arche.Lessons.RootSystems.Shared Arche.Lessons.RootSystems.LongestElement
open Arche.Lessons.RootSystems.WeylGroup
namespace Arche.Lessons.RootSystems.Signed

variable {r : ℕ}

/-- The space `ℝ^r`. -/
abbrev V (r : ℕ) := EuclideanSpace ℝ (Fin r)

/-- The unit vector `e_i`. -/
def e (i : Fin r) : V r := EuclideanSpace.single i 1

/-- A sign as a real number. -/
def sg (a : ℤˣ) : ℝ := ((a : ℤ) : ℝ)

lemma sg_cases (a : ℤˣ) : sg a = 1 ∨ sg a = -1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp [sg]
lemma sg_mul (a b : ℤˣ) : sg (a * b) = sg a * sg b := by simp [sg]
@[simp] lemma sg_one : sg 1 = 1 := by simp [sg]
@[simp] lemma sg_neg (a : ℤˣ) : sg (-a) = -sg a := by simp [sg]
lemma sg_sq (a : ℤˣ) : sg a * sg a = 1 := by rcases sg_cases a with h | h <;> rw [h] <;> norm_num
lemma sg_ne (a : ℤˣ) : sg a ≠ 0 := by rcases sg_cases a with h | h <;> rw [h] <;> norm_num
lemma sg_inj {a b : ℤˣ} (h : sg a = sg b) : a = b := by
  unfold sg at h; exact Units.ext (by exact_mod_cast h)

lemma e_apply (i k : Fin r) : e i k = if k = i then 1 else 0 := by
  simp [e]
lemma inner_e (x : V r) (i : Fin r) : ⟪x, e i⟫ = x i := by
  simp [e, EuclideanSpace.inner_single_right]
lemma e_inj {i j : Fin r} (h : e i = e j) : i = j := by
  by_contra hij
  have := congrArg (fun x : V r => x i) h
  simp [e_apply, hij] at this

/-- Isometries with the same values on the `e_i` are equal. -/
lemma ext_e {w w' : V r ≃ₗᵢ[ℝ] V r} (h : ∀ i, w (e i) = w' (e i)) : w = w' := by
  have h1 : (w.toLinearEquiv : V r →ₗ[ℝ] V r) = w'.toLinearEquiv := by
    refine (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.ext fun i => ?_
    simpa [e] using h i
  ext1 x; exact LinearMap.congr_fun h1 x

/-- The short vector `a e_i`. -/
def short (p : Fin r × ℤˣ) : V r := sg p.2 • e p.1
/-- The long vector `a e_i + b e_j`. -/
def long (i j : Fin r) (a b : ℤˣ) : V r := sg a • e i + sg b • e j

/-- The set of all `±e_i` and `±e_i ± e_j` with `i < j`. -/
def B (r : ℕ) : Set (V r) :=
  {x | (∃ i, x = e i ∨ x = -e i) ∨ ∃ i j, i < j ∧
    (x = e i + e j ∨ x = e i - e j ∨ x = -e i + e j ∨ x = -e i - e j)}

lemma mem_B {x : V r} : x ∈ B r ↔ (∃ p, x = short p) ∨ ∃ i j a b, i < j ∧ x = long i j a b := by
  constructor
  · rintro (⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl | rfl | rfl⟩)
    · exact .inl ⟨(i, 1), by simp [short]⟩
    · exact .inl ⟨(i, -1), by simp [short]⟩
    · exact .inr ⟨i, j, 1, 1, hij, by simp [long]⟩
    · exact .inr ⟨i, j, 1, -1, hij, by simp [long, sub_eq_add_neg]⟩
    · exact .inr ⟨i, j, -1, 1, hij, by simp [long]⟩
    · exact .inr ⟨i, j, -1, -1, hij, by simp [long, sub_eq_add_neg]⟩
  · rintro (⟨⟨i, a⟩, rfl⟩ | ⟨i, j, a, b, hij, rfl⟩)
    · refine .inl ⟨i, ?_⟩
      rcases sg_cases a with h | h <;> simp [short, h]
    · refine .inr ⟨i, j, hij, ?_⟩
      rcases sg_cases a with h | h <;> rcases sg_cases b with h' | h' <;>
        simp [long, h, h', sub_eq_add_neg]

lemma long_comm (i j : Fin r) (a b : ℤˣ) : long i j a b = long j i b a := add_comm _ _
lemma short_mem (i : Fin r) (a : ℤˣ) : short (i, a) ∈ B r := mem_B.2 (.inl ⟨_, rfl⟩)
lemma long_mem {i j : Fin r} (h : i ≠ j) (a b : ℤˣ) : long i j a b ∈ B r := by
  rcases lt_or_gt_of_ne h with h | h
  · exact mem_B.2 (.inr ⟨i, j, a, b, h, rfl⟩)
  · exact mem_B.2 (.inr ⟨j, i, b, a, h, long_comm ..⟩)

lemma inner_short (x : V r) (i : Fin r) (a : ℤˣ) : ⟪x, short (i, a)⟫ = sg a * x i := by
  rw [short, real_inner_smul_right, inner_e]
lemma inner_long (x : V r) (i j : Fin r) (a b : ℤˣ) :
    ⟪x, long i j a b⟫ = sg a * x i + sg b * x j := by
  rw [long, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_e, inner_e]
lemma short_apply (i k : Fin r) (a : ℤˣ) : short (i, a) k = if k = i then sg a else 0 := by
  simp [short, e_apply]
lemma long_apply (i j k : Fin r) (a b : ℤˣ) :
    long i j a b k = (if k = i then sg a else 0) + if k = j then sg b else 0 := by
  simp [long, e_apply]
lemma short_self (i : Fin r) (a : ℤˣ) : ⟪short (i, a), short (i, a)⟫ = 1 := by
  rw [inner_short, short_apply, ite_eq_left rfl, sg_sq]
lemma long_self {i j : Fin r} (h : i ≠ j) (a b : ℤˣ) : ⟪long i j a b, long i j a b⟫ = 2 := by
  rw [inner_long, long_apply, long_apply]
  simp only [h, h.symm, ite_true, ite_false, add_zero, zero_add, sg_sq]; norm_num

/-! ### Step 1: the group -/

/-- The signed permutation `e_i ↦ ε_i e_{π(i)}`. -/
def sp (π : Equiv.Perm (Fin r)) (ε : Fin r → ℤˣ) : V r ≃ₗᵢ[ℝ] V r where
  toFun x := WithLp.toLp 2 fun j => sg (ε (π.symm j)) * x (π.symm j)
  invFun y := WithLp.toLp 2 fun i => sg (ε i) * y (π i)
  map_add' x y := by ext j; simp [mul_add]
  map_smul' c x := by ext j; simp; ring
  left_inv x := by ext i; simp [← mul_assoc, sg_sq]
  right_inv y := by ext i; simp [← mul_assoc, sg_sq]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine (Equiv.sum_comp π.symm fun i => ‖sg (ε i) * x i‖ ^ 2).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases sg_cases (ε i) with h | h <;> simp [h]

lemma sp_e (π : Equiv.Perm (Fin r)) (ε : Fin r → ℤˣ) (i : Fin r) :
    sp π ε (e i) = sg (ε i) • e (π i) := by
  ext j
  change sg (ε (π.symm j)) * e i (π.symm j) = sg (ε i) * e (π i) j
  rw [e_apply, e_apply]
  by_cases h : j = π i
  · subst h; simp
  · have : π.symm j ≠ i := fun q => h (by rw [← q]; simp)
    simp [h, this]

lemma sp_mul (π π' : Equiv.Perm (Fin r)) (ε ε' : Fin r → ℤˣ) :
    sp π ε * sp π' ε' = sp (π * π') fun i => ε' i * ε (π' i) := by
  refine ext_e fun i => ?_
  rw [mul_app, sp_e, map_smul, sp_e, sp_e, smul_smul, sg_mul]; rfl

lemma sp_one : sp (1 : Equiv.Perm (Fin r)) 1 = 1 := ext_e fun i => by simp [sp_e]

lemma sp_inj : Function.Injective fun p : Equiv.Perm (Fin r) × (Fin r → ℤˣ) => sp p.1 p.2 := by
  rintro ⟨π, ε⟩ ⟨π', ε'⟩ h
  have h1 : ∀ i, sg (ε i) • e (π i) = sg (ε' i) • e (π' i) := fun i => by
    rw [← sp_e, ← sp_e]; exact congrArg (fun w : V r ≃ₗᵢ[ℝ] V r => w (e i)) h
  have h2 : ∀ i, π i = π' i := fun i => by
    by_contra hne
    have := congrArg (fun x : V r => x (π i)) (h1 i)
    simp [e_apply, hne, sg_ne] at this
  have h3 : ∀ i, ε i = ε' i := fun i => by
    have := congrArg (fun x : V r => x (π i)) (h1 i)
    simp only [PiLp.smul_apply, e_apply, h2, ite_true, smul_eq_mul, mul_one] at this
    exact sg_inj this
  exact Prod.ext (Equiv.ext h2) (funext h3)

/-- The group of all signed permutations. -/
def G (r : ℕ) : Subgroup (V r ≃ₗᵢ[ℝ] V r) where
  carrier := Set.range fun p : Equiv.Perm (Fin r) × (Fin r → ℤˣ) => sp p.1 p.2
  one_mem' := ⟨(1, 1), sp_one⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨(p.1 * q.1, fun i => q.2 i * p.2 (q.1 i)), (sp_mul ..).symm⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(p.1⁻¹, fun i => p.2 (p.1⁻¹ i)), eq_inv_of_mul_eq_one_left ?_⟩
    simp only [sp_mul, inv_mul_cancel]
    rw [← sp_one]
    congr 1
    funext i
    simp [Int.units_mul_self]

/-- The reflection for `±e_i` changes one sign. -/
lemma s_short (i : Fin r) (a : ℤˣ) :
    s (short (i, a)) = sp 1 fun k => if k = i then -1 else 1 := by
  refine ext_e fun k => ?_
  rw [sp_e, s_apply, n, short_self, inner_short, e_apply]
  by_cases h : k = i
  · subst h
    simp only [short, ite_true, Equiv.Perm.one_apply, sg_neg, sg_one, smul_smul]
    rw [show 2 * (sg a * 1) / 1 * sg a = 2 by linear_combination 2 * sg_sq a]; module
  · simp [h, Ne.symm h]

/-- The reflection for `a e_i + b e_j` exchanges `e_i` and `e_j`, with a change of both signs if
`a = b`. -/
lemma s_long {i j : Fin r} (h : i ≠ j) (a b : ℤˣ) :
    s (long i j a b) = sp (Equiv.swap i j) fun k => if k = i ∨ k = j then -(a * b) else 1 := by
  refine ext_e fun k => ?_
  rw [sp_e, s_apply, n, long_self h, inner_long, e_apply, e_apply]
  have ha := sg_sq a
  have hb := sg_sq b
  by_cases h1 : k = i
  · subst h1
    simp only [long, ite_true, h.symm, ite_false, true_or, Equiv.swap_apply_left, sg_neg, sg_mul]
    rw [show 2 * (sg a * 1 + sg b * 0) / 2 = sg a by ring, smul_add, smul_smul, smul_smul, ha]
    module
  · by_cases h2 : k = j
    · subst h2
      simp only [long, ite_true, h, ite_false, or_true, Equiv.swap_apply_right, sg_neg, sg_mul]
      rw [show 2 * (sg a * 0 + sg b * 1) / 2 = sg b by ring, smul_add, smul_smul, smul_smul, hb]
      module
    · simp [h1, h2, Ne.symm h1, Ne.symm h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma s_mem_G {α : V r} (hα : α ∈ B r) : s α ∈ G r := by
  rcases mem_B.1 hα with ⟨⟨i, a⟩, rfl⟩ | ⟨i, j, a, b, hij, rfl⟩
  · rw [s_short]; exact ⟨(_, _), rfl⟩
  · rw [s_long hij.ne]; exact ⟨(_, _), rfl⟩

/-- Signed permutations preserve the set of roots. -/
lemma sp_mem (π : Equiv.Perm (Fin r)) (ε : Fin r → ℤˣ) {α : V r} (hα : α ∈ B r) :
    sp π ε α ∈ B r := by
  rcases mem_B.1 hα with ⟨⟨i, a⟩, rfl⟩ | ⟨i, j, a, b, hij, rfl⟩
  · have : sp π ε (short (i, a)) = short (π i, a * ε i) := by
      simp only [short, map_smul, sp_e, smul_smul, sg_mul]
    rw [this]; exact short_mem _ _
  · have : sp π ε (long i j a b) = long (π i) (π j) (a * ε i) (b * ε j) := by
      simp only [long, map_add, map_smul, sp_e, smul_smul, sg_mul]
    rw [this]; exact long_mem (π.injective.ne hij.ne) _ _

/-- The coordinates of a root are `0`, `1`, `-1`, and not all are `0`. -/
lemma coords {α : V r} (hα : α ∈ B r) :
    (∀ k, α k = 0 ∨ α k = 1 ∨ α k = -1) ∧ ∃ k, α k = 1 ∨ α k = -1 := by
  rcases mem_B.1 hα with ⟨⟨i, a⟩, rfl⟩ | ⟨i, j, a, b, hij, rfl⟩
  · refine ⟨fun k => ?_, i, ?_⟩
    · rw [short_apply]; split_ifs
      · exact .inr (sg_cases a)
      · exact .inl rfl
    · rw [short_apply, ite_eq_left rfl]; exact sg_cases a
  · refine ⟨fun k => ?_, i, ?_⟩
    · rw [long_apply]
      by_cases h1 : k = i
      · subst h1; simpa [hij.ne] using Or.inr (sg_cases a)
      · by_cases h2 : k = j
        · subst h2; simpa [h1] using Or.inr (sg_cases b)
        · simp [h1, h2]
    · rw [long_apply]; simpa [hij.ne] using sg_cases a

lemma finite_B : (B r).Finite := by
  have : B r ⊆ Set.range short ∪ Set.range fun q : Fin r × Fin r × ℤˣ × ℤˣ =>
      long q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro x hx
    rcases mem_B.1 hx with ⟨p, rfl⟩ | ⟨i, j, a, b, -, rfl⟩
    · exact .inl ⟨p, rfl⟩
    · exact .inr ⟨(i, j, a, b), rfl⟩
  exact ((Set.finite_range _).union (Set.finite_range _)).subset this

/-- `B_r` is a root system. -/
theorem isRootSystem (r : ℕ) : IsRootSystem (B r) where
  finite := finite_B
  zero_notMem h := by obtain ⟨-, k, hk⟩ := coords h; simp at hk
  span := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span (.inl ⟨i, .inl ?_⟩)
    simp [e]
  refl_mem α hα β hβ := by
    obtain ⟨⟨π, ε⟩, h⟩ := s_mem_G hα
    rw [← h]; exact sp_mem π ε hβ
  int α hα β hβ := by
    have hz : ∀ k, ∃ z : ℤ, β k = z := fun k => by
      rcases (coords hβ).1 k with h | h | h
      exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩, ⟨-1, by simp [h]⟩]
    choose z hz using hz
    rcases mem_B.1 hα with ⟨⟨i, a⟩, rfl⟩ | ⟨i, j, a, b, hij, rfl⟩
    · refine ⟨2 * (a * z i), ?_⟩
      rw [n, short_self, inner_short, hz]; push_cast; simp [sg]
    · refine ⟨a * z i + b * z j, ?_⟩
      rw [n, long_self hij.ne, inner_long, hz, hz]; push_cast; simp only [sg]; ring
  reduced α hα c hc := by
    obtain ⟨-, k, hk⟩ := coords hα
    have h0 : c ≠ 0 := by
      rintro rfl
      obtain ⟨-, l, hl⟩ := coords hc
      simp at hl
    have := (coords hc).1 k
    simp only [PiLp.smul_apply, smul_eq_mul] at this
    rcases hk with hk | hk <;> rw [hk] at this <;> rcases this with h | h | h
    · exact absurd (by linarith) h0
    · left; linarith
    · right; linarith
    · exact absurd (by linarith) h0
    · right; linarith
    · left; linarith

lemma sp_perm_mem (π : Equiv.Perm (Fin r)) : sp π 1 ∈ weyl (B r) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => rw [sp_one]; exact one_mem _
  | swap_mul f i j hij ih =>
    have h1 : sp (Equiv.swap i j) 1 = s (long i j 1 (-1)) := by
      rw [s_long hij]; congr 1; funext k; simp
    have h2 : sp (Equiv.swap i j * f) 1 = sp (Equiv.swap i j) 1 * sp f 1 := by
      rw [sp_mul]; congr 1
    rw [h2, h1]
    exact mul_mem (IsRootSystem.s_mem_weyl (long_mem hij _ _)) ih

lemma sp_sign_mem (ε : Fin r → ℤˣ) : sp 1 ε ∈ weyl (B r) := by
  have key : ∀ S : Finset (Fin r), sp 1 (fun k => if k ∈ S then -1 else 1) ∈ weyl (B r) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : sp (r := r) 1 (fun k => if k ∈ (∅ : Finset (Fin r)) then -1 else 1) = 1 := by
        rw [← sp_one]; congr 1
      rw [this]; exact one_mem _
    | insert i S hi ih =>
      have : sp 1 (fun k => if k ∈ insert i S then -1 else 1) =
          s (short (i, 1)) * sp 1 (fun k => if k ∈ S then -1 else 1) := by
        rw [s_short, sp_mul, one_mul]
        congr 1; funext k
        by_cases h : k = i
        · subst h; simp [hi]
        · simp [h]
      rw [this]
      exact mul_mem (IsRootSystem.s_mem_weyl (short_mem i 1)) ih
  convert key (Finset.univ.filter fun k => ε k = -1) using 2
  funext k
  rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]

/-- Step 1: the Weyl group is the group of signed permutations. -/
theorem weyl_eq : weyl (B r) = G r := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨α, hα, rfl⟩; exact s_mem_G hα
  · rintro _ ⟨⟨π, ε⟩, rfl⟩
    have : sp π ε = sp π 1 * sp 1 ε := by rw [sp_mul]; congr 1; funext k; simp
    simp only
    rw [this]
    exact mul_mem (sp_perm_mem π) (sp_sign_mem ε)

theorem card_weyl : Nat.card (weyl (B r)) = 2 ^ r * r.factorial := by
  rw [weyl_eq]
  have : Nat.card (G r) = Nat.card (Equiv.Perm (Fin r) × (Fin r → ℤˣ)) :=
    Nat.card_congr (Equiv.ofInjective _ sp_inj).symm
  rw [this]
  simp [Fintype.card_perm, mul_comm]

/-! ### The simple roots -/

/-- The vector `(r, r - 1, …, 1)`. -/
def v (r : ℕ) : V r := WithLp.toLp 2 fun i => (r : ℝ) - i.val

lemma v_apply (i : Fin r) : v r i = (r : ℝ) - i.val := rfl
lemma v_pos (i : Fin r) : 1 ≤ v r i := by
  have : ((i.val + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast i.2
  rw [v_apply]; push_cast at this; linarith
lemma v_lt {i j : Fin r} (h : i < j) : v r j + 1 ≤ v r i := by
  have : ((i.val + 1 : ℕ) : ℝ) ≤ j.val := by exact_mod_cast h
  rw [v_apply, v_apply]; push_cast at this; linarith

/-- The positive roots are `e_i`, `e_i - e_j` and `e_i + e_j` with `i < j`. -/
lemma pos_cases {α : V r} (hα : α ∈ B r) :
    (1 ≤ ⟪v r, α⟫ ∧ ((∃ i, α = e i) ∨ ∃ i j, i < j ∧ (α = e i - e j ∨ α = e i + e j))) ∨
      ⟪v r, α⟫ ≤ -1 := by
  rcases hα with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl | rfl | rfl⟩ <;>
    simp only [inner_add_right, inner_sub_right, inner_neg_right, inner_e]
  · exact .inl ⟨v_pos i, .inl ⟨i, rfl⟩⟩
  · right; linarith [v_pos i]
  · exact .inl ⟨by linarith [v_pos i, v_pos j], .inr ⟨i, j, hij, .inr rfl⟩⟩
  · exact .inl ⟨by linarith [v_lt hij], .inr ⟨i, j, hij, .inl rfl⟩⟩
  · right; linarith [v_lt hij]
  · right; linarith [v_pos i, v_pos j]

lemma regular (r : ℕ) : Regular (B r) (v r) := fun α hα h0 => by
  rcases pos_cases hα with ⟨h, -⟩ | h <;> rw [h0] at h <;> linarith

/-- The simple roots in the given order: `e_i - e_{i+1}`, and `e_i` for the last `i`. -/
def root (i : Fin r) : V r := if h : i.val + 1 < r then e i - e ⟨i.val + 1, h⟩ else e i

/-- The simple roots for `(r, …, 1)` are `e_1 - e_2, …, e_{r-1} - e_r, e_r`. -/
theorem simple_eq : simple (B r) (v r) = Set.range (root (r := r)) := by
  have me : ∀ i : Fin r, e i ∈ pos (B r) (v r) := fun i =>
    ⟨.inl ⟨i, .inl rfl⟩, by rw [inner_e]; linarith [v_pos i]⟩
  have ms : ∀ i j : Fin r, i < j → e i - e j ∈ pos (B r) (v r) := fun i j h =>
    ⟨.inr ⟨i, j, h, .inr (.inl rfl)⟩, by rw [inner_sub_right, inner_e, inner_e]; linarith [v_lt h]⟩
  ext α
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases pos_cases h1 with ⟨-, ⟨i, rfl⟩ | ⟨i, j, hij, rfl | rfl⟩⟩ | h
    · refine ⟨i, ?_⟩
      unfold root
      split_ifs with h
      · exact absurd ⟨_, ms i ⟨i.val+1, h⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self _)), _, me _,
          (sub_add_cancel _ _).symm⟩ h3
      · rfl
    · have h : i.val + 1 < r := by have := j.2; have : i.val < j.val := hij; omega
      refine ⟨i, ?_⟩
      rw [root, dite_eq_left h]
      by_cases hj : j.val = i.val + 1
      · congr 2; exact Fin.ext hj.symm
      · refine absurd ⟨_, ms i ⟨i.val+1, h⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self _)), _,
          ms ⟨i.val+1, h⟩ j ?_, (sub_add_sub_cancel _ _ _).symm⟩ h3
        have : i.val < j.val := hij
        exact Fin.lt_def.2 (by simp only; omega)
    · exact absurd ⟨_, me i, _, me j, rfl⟩ h3
    · linarith
  · rintro ⟨i, rfl⟩
    have h1 : root i ∈ pos (B r) (v r) ∧ ⟪v r, root i⟫ = 1 := by
      unfold root
      split_ifs with h
      · refine ⟨ms _ _ (Fin.lt_def.2 (Nat.lt_succ_self _)), ?_⟩
        rw [inner_sub_right, inner_e, inner_e, v_apply, v_apply]; push_cast; ring
      · refine ⟨me i, ?_⟩
        have : ((i.val + 1 : ℕ) : ℝ) = r := by have := i.2; exact_mod_cast (by omega : i.val+1 = r)
        rw [inner_e, v_apply, ← this]; push_cast; ring
    refine ⟨h1.1, ?_⟩
    rintro ⟨β, hβ, γ, hγ, h2⟩
    have h3 := h1.2
    rw [h2, inner_add_right] at h3
    have key : ∀ δ ∈ pos (B r) (v r), 1 ≤ ⟪v r, δ⟫ := fun δ hδ => by
      rcases pos_cases hδ.1 with ⟨h, -⟩ | h
      · exact h
      · linarith [hδ.2]
    linarith [key β hβ, key γ hγ]

/-! ### Step 2: the longest element -/

lemma neg_mem : (negOne : V r ≃ₗᵢ[ℝ] V r) ∈ weyl (B r) := by
  rw [weyl_eq]
  exact ⟨(1, fun _ => -1), ext_e fun i => by simp [sp_e]⟩

/-- Step 2: `w₀ = -id`. -/
theorem w0_eq : w0 (isRootSystem r) (regular r) = negOne :=
  (eq_w0 _ _ neg_mem fun β hβ => by simpa using hβ).symm

/-! ### Step 3: the Coxeter element -/

/-- The product `s_1 ⋯ s_r` of the simple reflections in the given order; the last factor acts
first. -/
def cox (r : ℕ) : V r ≃ₗᵢ[ℝ] V r := (List.ofFn fun i : Fin r => s (root i)).prod

lemma s_diff {i j : Fin r} (h : i ≠ j) (k : Fin r) : s (e i - e j) (e k) = e (Equiv.swap i j k) := by
  have : e i - e j = long i j 1 (-1) := by simp [long, sub_eq_add_neg]
  rw [this, s_long h, sp_e]; simp

/-- The product of the first `k` factors, for `k < r`. -/
lemma partial_cox (k : ℕ) (hk : k < r) :
    let w := (List.ofFn fun i : Fin k => s (root (⟨i.val, i.2.trans hk⟩ : Fin r))).prod
    (∀ i, (hi : i < k) → w (e ⟨i, hi.trans hk⟩) = e ⟨i+1, by omega⟩) ∧
      w (e ⟨k, hk⟩) = e ⟨0, by omega⟩ ∧ ∀ i, (hi : i < r) → k < i → w (e ⟨i, hi⟩) = e ⟨i, hi⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    intro w
    have hw : ∀ x, w x = (List.ofFn fun i : Fin k => s (root (⟨i.val, by omega⟩ : Fin r))).prod
        (s (e ⟨k, by omega⟩ - e ⟨k+1, hk⟩) x) := fun x => by
      simp only [w, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        mul_app]
      congr 2
      simp [root, hk]
    have ne : (⟨k, by omega⟩ : Fin r) ≠ ⟨k+1, hk⟩ := by simp
    refine ⟨fun i hi => ?_, ?_, fun i hi hki => ?_⟩
    · rw [hw, s_diff ne]
      by_cases h : i = k
      · subst h; rw [Equiv.swap_apply_left]; exact h3 _ _ (by omega)
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h) (by simp; omega)]
        exact h1 i (by omega)
    · rw [hw, s_diff ne, Equiv.swap_apply_right]; exact h2
    · rw [hw, s_diff ne, Equiv.swap_apply_of_ne_of_ne (by simp; omega) (by simp; omega)]
      exact h3 i hi (by omega)

/-- Step 3: `c` sends `e_i` to `e_{i+1}`, and the last unit vector to the opposite of the first. -/
theorem cox_e : (∀ i, (h : i + 1 < r) → cox r (e ⟨i, by omega⟩) = e ⟨i+1, h⟩) ∧
    ∀ h : 0 < r, cox r (e ⟨r-1, by omega⟩) = -e ⟨0, h⟩ := by
  rcases r with _ | m
  · simp
  obtain ⟨h1, h2, h3⟩ := partial_cox (r := m+1) m (by omega)
  have hw : ∀ x, cox (m+1) x = (List.ofFn fun i : Fin m => s (root (⟨i.val, by omega⟩ : Fin (m+1)))).prod
        (s (e ⟨m, by omega⟩) x) := fun x => by
    simp only [cox, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      mul_app]
    congr 2
    simp [root, Fin.last]
  have hs : ∀ k : Fin (m+1), s (e ⟨m, by omega⟩) (e k) = if k.val = m then -e k else e k := by
    intro k
    have : e (⟨m, by omega⟩ : Fin (m+1)) = short (⟨m, by omega⟩, 1) := by simp [short]
    rw [this, s_short, sp_e]
    by_cases h : k.val = m
    · have : k = ⟨m, by omega⟩ := Fin.ext h
      simp [this]
    · have : k ≠ ⟨m, by omega⟩ := fun q => h (congrArg Fin.val q)
      simp [h, this]
  constructor
  · intro i h
    rw [hw, hs, ite_eq_right (by simp only; omega)]
    exact h1 i (by omega)
  · intro h
    rw [hw, hs, ite_eq_left (by simp), map_neg]
    exact congrArg Neg.neg h2

lemma cox_pow (k i : ℕ) (h : i + k < r) : (cox r ^ k) (e ⟨i, by omega⟩) = e ⟨i+k, h⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_app, ih (by omega)]
    exact cox_e.1 (i+k) (by omega)

/-- `c^r = -id`. -/
theorem cox_pow_r : cox r ^ r = negOne := by
  refine ext_e fun ⟨i, hi⟩ => ?_
  have h1 : cox r ^ r = cox r ^ i * (cox r * cox r ^ (r - 1 - i)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have h2 : (⟨i + (r-1-i), by omega⟩ : Fin r) = ⟨r-1, by omega⟩ := Fin.ext (by simp only; omega)
  have h3 : (⟨0 + i, by omega⟩ : Fin r) = ⟨i, hi⟩ := Fin.ext (by simp)
  rw [h1, mul_app, mul_app, cox_pow _ _ (by omega), h2, cox_e.2 (by omega), map_neg,
    cox_pow i 0 (by omega), h3]
  simp

/-- `c^k ≠ ±id` for `0 < k < r`. -/
lemma cox_pow_ne {k : ℕ} (h0 : 0 < k) (hk : k < r) : cox r ^ k ≠ 1 ∧ cox r ^ k ≠ negOne := by
  have h1 := cox_pow k 0 (by omega : 0 + k < r)
  have h2 : ∀ x : V r, e ⟨0+k, by omega⟩ = x → x ⟨0+k, by omega⟩ = 1 := by
    rintro _ rfl; simp [e_apply]
  have h3 : e (⟨0, by omega⟩ : Fin r) ⟨0+k, by omega⟩ = 0 := by
    rw [e_apply, ite_eq_right]; simp; omega
  constructor <;> intro h <;> rw [h] at h1
  · have h4 : e (⟨0, by omega⟩ : Fin r) ⟨0+k, by omega⟩ = 1 := h2 _ h1.symm
    rw [h3] at h4; norm_num at h4
  · have h4 : -(e (⟨0, by omega⟩ : Fin r) ⟨0+k, by omega⟩) = 1 := h2 _ h1.symm
    rw [h3] at h4; norm_num at h4

theorem orderOf_cox (hr : 0 < r) : orderOf (cox r) = 2 * r := by
  have hn : (negOne : V r ≃ₗᵢ[ℝ] V r) * negOne = 1 := by ext1 x; simp
  rw [orderOf_eq_iff (by omega)]
  refine ⟨by rw [two_mul, pow_add, cox_pow_r, hn], fun k hk h0 h => ?_⟩
  rcases lt_trichotomy k r with h1 | h1 | h1
  · exact (cox_pow_ne h0 h1).1 h
  · subst h1
    rw [cox_pow_r] at h
    have := congrArg (fun w : V k ≃ₗᵢ[ℝ] V k => w (e ⟨0, hr⟩) ⟨0, hr⟩) h
    simp [e_apply] at this
    norm_num at this
  · refine (cox_pow_ne (r := r) (k := k - r) (by omega) (by omega)).2 ?_
    have h2 : cox r ^ k = cox r ^ (k - r) * negOne := by
      rw [← cox_pow_r, ← pow_add]; congr 1; omega
    rw [h2] at h
    exact (eq_inv_of_mul_eq_one_left h).trans (inv_eq_of_mul_eq_one_left hn)

/-! ### The number of roots -/

lemma card_lt (r : ℕ) : Fintype.card {p : Fin r × Fin r // p.1 < p.2} * 2 = r * (r - 1) := by
  have h1 : Fintype.card {p : Fin r × Fin r // p.1 < p.2} =
      ∑ j : Fin r, j.val := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter]
    exact (congrArg Finset.card (by ext; simp)).trans (Fin.card_Iio j)
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id_mul_two]

/-- There are `2r` short and `4 r(r-1)/2` long roots. -/
theorem card_B (r : ℕ) : (B r).ncard = 2 * r ^ 2 := by
  let f : {p : Fin r × Fin r // p.1 < p.2} × ℤˣ × ℤˣ → V r := fun q =>
    long q.1.1.1 q.1.1.2 q.2.1 q.2.2
  have hB : B r = Set.range short ∪ Set.range f := by
    ext x
    rw [mem_B]
    constructor
    · rintro (⟨p, rfl⟩ | ⟨i, j, a, b, h, rfl⟩)
      · exact .inl ⟨p, rfl⟩
      · exact .inr ⟨(⟨(i, j), h⟩, a, b), rfl⟩
    · rintro (⟨p, rfl⟩ | ⟨⟨⟨⟨i, j⟩, h⟩, a, b⟩, rfl⟩)
      · exact .inl ⟨p, rfl⟩
      · exact .inr ⟨i, j, a, b, h, rfl⟩
  have hd : Disjoint (Set.range (short (r := r))) (Set.range f) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨i, a⟩, rfl⟩ ⟨⟨⟨⟨k, l⟩, h⟩, b, c⟩, h1⟩
    have h2 := long_self (ne_of_lt h) b c
    have h3 : long k l b c = short (i, a) := h1
    rw [h3, short_self] at h2
    norm_num at h2
  have h1 : Function.Injective (short (r := r)) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h2 := congrArg (fun x : V r => x i) h
    simp only [short_apply, ite_true] at h2
    split_ifs at h2 with h3
    · exact Prod.ext h3 (sg_inj h2)
    · exact absurd h2 (sg_ne a)
  have h2 : Function.Injective f := by
    rintro ⟨⟨⟨i, j⟩, h⟩, a, b⟩ ⟨⟨⟨k, l⟩, h'⟩, c, d⟩ h3
    have h4 : ∀ x, long i j a b x = long k l c d x := fun x => congrArg (fun y : V r => y x) h3
    simp only at h h'
    have hi := h4 i
    have hj := h4 j
    simp only [long_apply, ite_true, h.ne, h.ne', ite_false, add_zero, zero_add] at hi hj
    have e1 : i = k := by
      by_contra q
      by_cases q2 : i = l
      · subst q2
        have q3 : j ≠ k := fun q3 => absurd (q3 ▸ h') (not_lt.2 h.le)
        simp [q3, h.ne', sg_ne] at hj
      · simp [q, q2, sg_ne] at hi
    subst e1
    have e2 : j = l := by
      by_contra q
      simp [q, h.ne', sg_ne] at hj
    subst e2
    simp only [h.ne, h.ne', ite_true, ite_false, add_zero, zero_add] at hi hj
    rw [sg_inj hi, sg_inj hj]
  have hc := card_lt r
  rw [hB, Set.ncard_union_eq hd (Set.finite_range _) (Set.finite_range _),
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.ofInjective _ h1).symm, Nat.card_congr (Equiv.ofInjective _ h2).symm]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_units_int]
  rcases r with _ | m
  · simp at hc ⊢
  · simp only [Nat.add_sub_cancel] at hc
    nlinarith

/-- `x.grp.root-systems.signed.solution`: for `r ≥ 2` the set of all `±e_i` and `±e_i ± e_j` is a
root system with the simple roots `e_1 - e_2, …, e_{r-1} - e_r, e_r`. (a) Its Weyl group is the set of
all maps `e_i ↦ ε_i e_{π(i)}` and has the order `2^r r!`. (b) `w₀ = -id`, and `σ = -w₀` is the
identity on the simple roots. (c) The product `c` of the simple reflections sends `e_i` to `e_{i+1}`
and `e_r` to `-e_1`, it has the order `2r`, and the number of roots is `2r² = r · 2r`. -/
theorem signed (r : ℕ) (hr : 2 ≤ r) :
    ∃ (h : IsRootSystem (B r)) (hv : Regular (B r) (v r)),
      simple (B r) (v r) = Set.range (root (r := r)) ∧
      ((∀ w, w ∈ weyl (B r) ↔ ∃ (π : Equiv.Perm (Fin r)) (ε : Fin r → ℤˣ),
          ∀ i, w (e i) = ((ε i : ℤ) : ℝ) • e (π i)) ∧
        Nat.card (weyl (B r)) = 2 ^ r * r.factorial) ∧
      (w0 h hv = negOne ∧ sigma h hv = 1) ∧
      ((∀ i, (hi : i + 1 < r) → cox r (e ⟨i, by omega⟩) = e ⟨i+1, hi⟩) ∧
        cox r (e ⟨r-1, by omega⟩) = -e ⟨0, by omega⟩ ∧
        orderOf (cox r) = 2 * r ∧ (B r).ncard = 2 * r ^ 2 ∧ (B r).ncard = r * orderOf (cox r)) := by
  refine ⟨isRootSystem r, regular r, simple_eq, ⟨fun w => ?_, card_weyl⟩,
    ⟨w0_eq, (neg_mem_iff _ _).1 neg_mem⟩, cox_e.1, cox_e.2 (by omega), orderOf_cox (by omega),
    card_B r, by rw [card_B, orderOf_cox (by omega)]; ring⟩
  rw [weyl_eq]
  constructor
  · rintro ⟨⟨π, ε⟩, rfl⟩; exact ⟨π, ε, sp_e π ε⟩
  · rintro ⟨π, ε, h⟩; exact ⟨(π, ε), ext_e fun i => (sp_e π ε i).trans (h i).symm⟩

end Arche.Lessons.RootSystems.Signed
