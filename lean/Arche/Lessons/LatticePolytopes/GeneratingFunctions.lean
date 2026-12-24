import Arche.Lessons.LatticePolytopes.Shared
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
Formal sums of monomials `z^m`, `m ∈ ℤⁿ`, as a module over the Laurent polynomials, and the
rational value of a summable formal sum.
-/

open Module Set
open scoped Pointwise

noncomputable section
namespace Arche.Lessons.LatticePolytopes.GeneratingFunctions
open Shared

variable {n : ℕ}

/-! ### The ring, the field and the module -/

/-- The Laurent polynomials with rational coefficients. -/
abbrev R (n : ℕ) : Type := AddMonoidAlgebra ℚ (Fin n → ℤ)

/-- The field of fractions of the Laurent polynomials. -/
abbrev K (n : ℕ) : Type := FractionRing (R n)

/-- The monomial `z^m`. -/
def mon (m : Fin n → ℤ) : R n := AddMonoidAlgebra.single m 1

/-- All formal sums `∑ c_m z^m`: the families of coefficients. -/
def M (n : ℕ) : Type := (Fin n → ℤ) → ℚ

instance : AddCommGroup (M n) := inferInstanceAs (AddCommGroup ((Fin n → ℤ) → ℚ))
instance : Module ℚ (M n) := inferInstanceAs (Module ℚ ((Fin n → ℤ) → ℚ))

/-- The translation of a formal sum by `a`, which is the product with `z^a`. -/
def shift : Multiplicative (Fin n → ℤ) →* Module.End ℚ (M n) where
  toFun a := { toFun := fun f m => f (m - a.toAdd), map_add' := fun _ _ => rfl,
               map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f; funext m; exact congrArg f (sub_zero m)
  map_mul' a b := by
    ext f; funext m
    exact congrArg f (sub_sub m a.toAdd b.toAdd).symm

/-- The product of a Laurent polynomial and a formal sum makes `M` a module. -/
instance : Module (R n) (M n) :=
  Module.compHom _ (AddMonoidAlgebra.lift ℚ (Module.End ℚ (M n)) (Fin n → ℤ) shift).toRingHom

lemma smul_def (g : R n) (f : M n) :
    g • f = AddMonoidAlgebra.lift ℚ (Module.End ℚ (M n)) (Fin n → ℤ) shift g f := rfl

/-- The coefficients of the product are the finite sums `∑ g_a f_{m-a}`. -/
lemma smul_apply (g : R n) (f : M n) (m : Fin n → ℤ) :
    (g • f) m = ∑ a ∈ g.coeff.support, g.coeff a * f (m - a) := by
  rw [smul_def, AddMonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply]
  exact Finset.sum_apply m _ _

lemma single_smul (a : Fin n → ℤ) (c : ℚ) (f : M n) (m : Fin n → ℤ) :
    ((AddMonoidAlgebra.single a c : R n) • f) m = c * f (m - a) := by
  rw [smul_def, AddMonoidAlgebra.lift_single]; rfl

lemma mon_smul (a : Fin n → ℤ) (f : M n) (m : Fin n → ℤ) : (mon a • f) m = f (m - a) := by
  rw [mon, single_smul, one_mul]

/-- A Laurent polynomial as a formal sum; this is the inclusion `R ⊆ M`. -/
def ι : R n →ₗ[R n] M n where
  toFun g := fun m => g.coeff m
  map_add' _ _ := rfl
  map_smul' := fun g h => by
    funext m
    change (g * h).coeff m = (g • (show M n from fun m => h.coeff m)) m
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, zero_smul]; rfl
    | add a b ha hb => rw [add_mul, add_smul]; exact congrArg₂ (· + ·) ha hb
    | single a c =>
      rw [single_smul]
      have := AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (x := h) (r := c) (m := a) (m₁ := m)
        (m - a) (fun m' _ => by rw [eq_sub_iff_add_eq, add_comm])
      exact this

lemma ι_injective : Function.Injective (ι (n := n)) := fun _ _ e =>
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m => congrFun e m)

lemma ι_apply (g : R n) (m : Fin n → ℤ) : ι g m = g.coeff m := rfl

instance : IsScalarTower ℚ (R n) (M n) where
  smul_assoc c g f := by rw [smul_def, map_smul]; rfl

instance : SMulCommClass ℚ (R n) (M n) where
  smul_comm c g f := by rw [smul_def, smul_def, map_smul]

/-! ### Step 1: the value -/

/-- A formal sum is summable if a nonzero Laurent polynomial times it is a Laurent polynomial. -/
def Summable (f : M n) : Prop := ∃ g : R n, g ≠ 0 ∧ ∃ r : R n, g • f = ι r

/-- `q` is the value of `f`, computed with some `g`. -/
def HasVal (f : M n) (q : K n) : Prop :=
  ∃ g : R n, g ≠ 0 ∧ ∃ r : R n, g • f = ι r ∧ q = algebraMap (R n) (K n) r / algebraMap (R n) (K n) g

lemma am_ne {g : R n} (h : g ≠ 0) : algebraMap (R n) (K n) g ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (R n) (K n))).mpr h

/-- Step 1: the value does not depend on `g`. -/
lemma HasVal.unique {f : M n} {p q : K n} (hp : HasVal f p) (hq : HasVal f q) : p = q := by
  obtain ⟨g, hg, r, h, rfl⟩ := hp
  obtain ⟨g', hg', r', h', rfl⟩ := hq
  have e : g' * r = g * r' := ι_injective (by
    rw [← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul, ← h, ← h', smul_comm])
  rw [div_eq_div_iff (am_ne hg) (am_ne hg'), ← map_mul, ← map_mul, mul_comm, e, mul_comm]

lemma HasVal.add {f f' : M n} {p q : K n} (hp : HasVal f p) (hq : HasVal f' q) :
    HasVal (f + f') (p + q) := by
  obtain ⟨g, hg, r, h, rfl⟩ := hp
  obtain ⟨g', hg', r', h', rfl⟩ := hq
  refine ⟨g * g', mul_ne_zero hg hg', g' * r + g * r', ?_, ?_⟩
  · rw [smul_add, map_add, ← smul_eq_mul g' r, ← smul_eq_mul g r', map_smul, map_smul, ← h, ← h',
      smul_smul, smul_smul, mul_comm g' g]
  · have := am_ne hg
    have := am_ne hg'
    simp only [map_add, map_mul]
    field_simp

lemma HasVal.smul {f : M n} {p : K n} (h : R n) (hp : HasVal f p) :
    HasVal (h • f) (algebraMap (R n) (K n) h * p) := by
  obtain ⟨g, hg, r, e, rfl⟩ := hp
  refine ⟨g, hg, h * r, ?_, ?_⟩
  · rw [← smul_eq_mul, map_smul, ← e, smul_comm]
  · rw [map_mul, mul_div_assoc]

lemma hasVal_ι (r : R n) : HasVal (ι r) (algebraMap (R n) (K n) r) :=
  ⟨1, one_ne_zero, r, one_smul _ _, by rw [map_one, div_one]⟩

lemma Summable.hasVal {f : M n} (h : Summable f) : ∃ q, HasVal f q := by
  obtain ⟨g, hg, r, e⟩ := h
  exact ⟨_, g, hg, r, e, rfl⟩

lemma HasVal.summable {f : M n} {q : K n} (h : HasVal f q) : Summable f := by
  obtain ⟨g, hg, r, e, -⟩ := h
  exact ⟨g, hg, r, e⟩

/-- The submodule of the summable formal sums. -/
def Sm (n : ℕ) : Submodule (R n) (M n) where
  carrier := {f | Summable f}
  zero_mem' := ⟨1, one_ne_zero, 0, by rw [smul_zero, map_zero]⟩
  add_mem' ha hb := by
    obtain ⟨p, hp⟩ := Summable.hasVal ha
    obtain ⟨q, hq⟩ := Summable.hasVal hb
    exact (hp.add hq).summable
  smul_mem' g f hf := by
    obtain ⟨p, hp⟩ := Summable.hasVal hf
    exact (hp.smul g).summable

/-- The value `σ`, a linear map over the Laurent polynomials. -/
def σ : Sm n →ₗ[R n] K n where
  toFun f := (Summable.hasVal f.2).choose
  map_add' f f' := (Summable.hasVal (f + f').2).choose_spec.unique
    ((Summable.hasVal f.2).choose_spec.add (Summable.hasVal f'.2).choose_spec)
  map_smul' g f := by
    rw [RingHom.id_apply, Algebra.smul_def]
    exact (Summable.hasVal (g • f).2).choose_spec.unique
      ((Summable.hasVal f.2).choose_spec.smul g)

lemma σ_spec (f : Sm n) : HasVal f.1 (σ f) := (Summable.hasVal f.2).choose_spec

lemma HasVal.exists {f : M n} {q : K n} (h : HasVal f q) : ∃ hf : f ∈ Sm n, σ ⟨f, hf⟩ = q :=
  ⟨h.summable, (σ_spec ⟨f, h.summable⟩).unique h⟩

/-! ### Step 2: translations -/

/-- An integer vector as a point of `ℝⁿ`. -/
def toR : (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma toR_apply (m : Fin n → ℤ) (i : Fin n) : toR m i = m i := rfl

lemma toR_injective : Function.Injective (toR (n := n)) := fun a b h => by
  ext i
  have := congrFun h i
  rw [toR_apply, toR_apply] at this
  exact_mod_cast this

lemma toR_mem (m : Fin n → ℤ) : toR m ∈ lat n := fun i => ⟨m i, rfl⟩

lemma exists_toR {x : Fin n → ℝ} (h : x ∈ lat n) : ∃ m, toR m = x := by
  choose m hm using h
  exact ⟨m, funext hm⟩

open Classical in
/-- The formal sum `[A]` of the monomials of the lattice points in `A`. -/
def br (A : Set (Fin n → ℝ)) : M n := fun m => if toR m ∈ A then 1 else 0

open Classical in
lemma br_apply (A : Set (Fin n → ℝ)) (m : Fin n → ℤ) : br A m = if toR m ∈ A then 1 else 0 := rfl

/-- The translate `A + u`. -/
def tr (A : Set (Fin n → ℝ)) (u : Fin n → ℤ) : Set (Fin n → ℝ) := (fun x => x + toR u) '' A

lemma mem_tr {A : Set (Fin n → ℝ)} {u : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ tr A u ↔ x - toR u ∈ A :=
  ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, by simp⟩⟩

lemma br_empty : br (∅ : Set (Fin n → ℝ)) = 0 := by
  funext m; rw [br_apply, ite_eq_right (notMem_empty _)]; rfl

lemma mon_smul_br (A : Set (Fin n → ℝ)) (u : Fin n → ℤ) : mon u • br A = br (tr A u) := by
  classical
  funext m
  rw [mon_smul, br_apply, br_apply, mem_tr, map_sub]

/-- Step 2, the equation. -/
lemma cut {A : Set (Fin n → ℝ)} {u : Fin n → ℤ} (h : tr A u ⊆ A) :
    (1 - mon u) • br A = br (A \ tr A u) := by
  classical
  rw [sub_smul, one_smul, mon_smul_br]
  funext m
  change br A m - br (tr A u) m = _
  simp only [br_apply, mem_sdiff]
  by_cases h1 : toR m ∈ tr A u
  · simp [h1, h h1]
  · simp [h1]

lemma one_sub_mon_ne {u : Fin n → ℤ} (hu : u ≠ 0) : (1 - mon u : R n) ≠ 0 := by
  rw [sub_ne_zero, AddMonoidAlgebra.one_def, mon]
  exact fun h => hu ((AddMonoidAlgebra.single_left_injective one_ne_zero h).symm)

/-- Step 2, part (b). -/
lemma periodic {A : Set (Fin n → ℝ)} {u : Fin n → ℤ} (hu : u ≠ 0) (h : tr A u = A) :
    HasVal (br A) 0 := by
  refine ⟨1 - mon u, one_sub_mon_ne hu, 0, ?_, by simp⟩
  rw [cut h.subset, h, sdiff_self, br_empty, map_zero]

/-- A set with finitely many lattice points gives a Laurent polynomial. -/
lemma br_finite {A : Set (Fin n → ℝ)} (h : {m | toR m ∈ A}.Finite) :
    br A = ι (∑ m ∈ h.toFinset, mon m) := by
  classical
  funext m
  rw [ι_apply, AddMonoidAlgebra.coeff_sum, sum_apply, br_apply]
  simp [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma finite_pts {A : Set (Fin n → ℝ)} (h : Bornology.IsBounded A) : {m | toR m ∈ A}.Finite :=
  ((finite_lat h).preimage toR_injective.injOn).subset fun m hm => ⟨hm, toR_mem m⟩

/-! ### Step 3: cones -/

section Cone
variable {J : Type*} [Fintype J]

/-- The cone at `v` with the strict inequalities for `j ∈ B`. -/
def cone (v : Fin n → ℤ) (u : J → Fin n → ℤ) (B : Set J) : Set (Fin n → ℝ) :=
  {x | ∃ l : J → ℝ, (∀ j, 0 ≤ l j) ∧ (∀ j ∈ B, 0 < l j) ∧ x = toR v + ∑ j, l j • toR (u j)}

/-- The lattice points of the half-open box. -/
def boxPts (v : Fin n → ℤ) (u : J → Fin n → ℤ) (B : Set J) : Set (Fin n → ℤ) :=
  {p | ∃ θ : J → ℝ, (∀ j ∈ B, 0 < θ j ∧ θ j ≤ 1) ∧ (∀ j ∉ B, 0 ≤ θ j ∧ θ j < 1) ∧
    toR p = toR v + ∑ j, θ j • toR (u j)}

/-- The set `A_S`: the coordinates in `S` are bounded above. The prose has `S = {1, …, i}`. -/
def part (v : Fin n → ℤ) (u : J → Fin n → ℤ) (B : Set J) (S : Finset J) : Set (Fin n → ℝ) :=
  {x | ∃ l : J → ℝ, ((∀ j, 0 ≤ l j) ∧ (∀ j ∈ B, 0 < l j) ∧
    ∀ j ∈ S, (j ∈ B → l j ≤ 1) ∧ (j ∉ B → l j < 1)) ∧ x = toR v + ∑ j, l j • toR (u j)}

variable {v : Fin n → ℤ} {u : J → Fin n → ℤ} {B : Set J}

/-- The coordinates are determined by the point. -/
lemma coords (li : LinearIndependent ℝ fun j => toR (u j)) {l l' : J → ℝ}
    (h : toR v + ∑ j, l j • toR (u j) = toR v + ∑ j, l' j • toR (u j)) : l = l' := by
  have h := add_left_cancel h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [← sub_smul] at h
  funext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp li _ h j)

lemma sum_single [DecidableEq J] (l : J → ℝ) (i : J) (c : ℝ) :
    ∑ j, (l + Pi.single i c : J → ℝ) j • toR (u j) = ∑ j, l j • toR (u j) + c • toR (u i) := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i] <;> simp +contextual

/-- One step: the factor `1 - z^{u_i}` bounds the coordinate `i`. -/
lemma part_step [DecidableEq J] (li : LinearIndependent ℝ fun j => toR (u j)) {S : Finset J} {i : J}
    (hi : i ∉ S) : (1 - mon (u i)) • br (part v u B S) = br (part v u B (insert i S)) := by
  have sub : tr (part v u B S) (u i) ⊆ part v u B S := by
    rintro _ ⟨_, ⟨l, ⟨h0, h1, h2⟩, rfl⟩, rfl⟩
    refine ⟨l + Pi.single i 1, ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
    · by_cases e : j = i
      · subst e; simpa using add_nonneg (h0 j) zero_le_one
      · simpa [e] using h0 j
    · by_cases e : j = i
      · subst e; simpa using add_pos (h1 j hj) one_pos
      · simpa [e] using h1 j hj
    · have e : j ≠ i := fun e => hi (e ▸ hj)
      simpa [e] using h2 j hj
    · rw [sum_single, one_smul]; exact add_assoc _ _ _
  rw [cut sub]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨l, ⟨h0, h1, h2⟩, rfl⟩, hn⟩
    refine ⟨l, ⟨h0, h1, fun j hj => ?_⟩, rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    swap
    · exact h2 j hj
    rw [mem_tr] at hn
    by_contra hc
    refine hn ⟨l + Pi.single j (-1), ⟨fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
    · by_cases e : k = j
      · subst e
        have : 1 ≤ l k := by
          by_contra hl
          exact hc ⟨fun _ => (not_le.mp hl).le, fun _ => not_le.mp hl⟩
        simpa using this
      · simpa [e] using h0 k
    · by_cases e : k = j
      · subst e
        have : 1 < l k := by
          by_contra hl
          exact hc ⟨fun _ => not_lt.mp hl, fun h => absurd hk h⟩
        simpa using this
      · simpa [e] using h1 k hk
    · have e : k ≠ j := fun e => hi (e ▸ hk)
      simpa [e] using h2 k hk
    · rw [sum_single, neg_one_smul, ← add_assoc, sub_eq_add_neg]
  · rintro ⟨l, ⟨h0, h1, h2⟩, rfl⟩
    refine ⟨⟨l, ⟨h0, h1, fun j hj => h2 j (Finset.mem_insert_of_mem hj)⟩, rfl⟩, fun hn => ?_⟩
    rw [mem_tr] at hn
    obtain ⟨l', ⟨h0', h1', -⟩, e⟩ := hn
    have e2 : l = l' + Pi.single i 1 := coords (v := v) li (by
      rw [sum_single, one_smul, ← add_assoc, ← e, sub_add_cancel])
    have e3 : l i = l' i + 1 := by rw [e2]; simp
    have := h2 i (Finset.mem_insert_self _ _)
    by_cases hB : i ∈ B
    · linarith [this.1 hB, h1' i hB]
    · linarith [this.2 hB, h0' i]

lemma part_prod (li : LinearIndependent ℝ fun j => toR (u j)) (S : Finset J) :
    (∏ j ∈ S, (1 - mon (u j))) • br (cone v u B) = br (part v u B S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_smul]
    congr 1; ext x; simp [cone, part, and_assoc]
  | insert i S hi ih => rw [Finset.prod_insert hi, mul_smul, ih, part_step li hi]

lemma mem_part_univ (p : Fin n → ℤ) : toR p ∈ part v u B Finset.univ ↔ p ∈ boxPts v u B := by
  refine exists_congr fun l => ?_
  rw [← and_assoc (c := _ = _)]
  refine and_congr_left fun _ => ⟨fun ⟨h0, h1, h2⟩ => ⟨fun j hj => ⟨h1 j hj, (h2 j (Finset.mem_univ j)).1 hj⟩,
    fun j hj => ⟨h0 j, (h2 j (Finset.mem_univ j)).2 hj⟩⟩, fun ⟨h1, h2⟩ => ⟨fun j => ?_,
      fun j hj => (h1 j hj).1, fun j _ => ⟨fun hj => (h1 j hj).2, fun hj => (h2 j hj).2⟩⟩⟩
  by_cases hj : j ∈ B
  · exact (h1 j hj).1.le
  · exact (h2 j hj).1

lemma part_bounded : Bornology.IsBounded (part v u B Finset.univ) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖toR v‖ + ∑ j, ‖toR (u j)‖, ?_⟩
  rintro _ ⟨l, ⟨h0, -, h2⟩, rfl⟩
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)) _)
  have : l j ≤ 1 := by
    by_cases hj : j ∈ B
    · exact (h2 j (Finset.mem_univ j)).1 hj
    · exact ((h2 j (Finset.mem_univ j)).2 hj).le
  rw [norm_smul, Real.norm_of_nonneg (h0 j)]
  exact mul_le_of_le_one_left (norm_nonneg _) this

lemma boxPts_finite (v : Fin n → ℤ) (u : J → Fin n → ℤ) (B : Set J) : (boxPts v u B).Finite :=
  (finite_pts (part_bounded (v := v) (u := u) (B := B))).subset fun p hp => (mem_part_univ p).mpr hp

/-- Step 3, part (c). -/
lemma cone_val (li : LinearIndependent ℝ fun j => toR (u j)) :
    HasVal (br (cone v u B)) ((∑ p ∈ (boxPts_finite v u B).toFinset, algebraMap (R n) (K n) (mon p)) /
      ∏ j, (1 - algebraMap (R n) (K n) (mon (u j)))) := by
  have ne (j) : u j ≠ 0 := fun h => li.ne_zero j (by rw [h, map_zero])
  refine ⟨∏ j, (1 - mon (u j)), Finset.prod_ne_zero_iff.mpr fun j _ => one_sub_mon_ne (ne j),
    ∑ p ∈ (boxPts_finite v u B).toFinset, mon p, ?_, by simp⟩
  rw [part_prod li, br_finite (finite_pts part_bounded)]
  congr 2
  ext p
  simp [mem_part_univ]

end Cone

/-- geo.lattice-polytopes.generating-functions.proof: (a) the value does not depend on `g`, `σ` is
a linear map on the submodule `Sm` of the summable formal sums, and it is the identity on `R`; (b)
a set with a period has the value `0`; (c) the value of a half-open cone. -/
theorem generatingFunctions (n : ℕ) :
    ((∀ f : M n, f ∈ Sm n ↔ ∃ g : R n, g ≠ 0 ∧ ∃ r : R n, g • f = ι r) ∧
      (∀ (f : Sm n) (g r : R n), g ≠ 0 → g • f.1 = ι r →
        σ f = algebraMap (R n) (K n) r / algebraMap (R n) (K n) g) ∧
      ∀ r : R n, ∃ h : ι r ∈ Sm n, σ ⟨ι r, h⟩ = algebraMap (R n) (K n) r) ∧
    (∀ (A : Set (Fin n → ℝ)) (u : Fin n → ℤ), u ≠ 0 → (fun x => x + toR u) '' A = A →
      ∃ h : br A ∈ Sm n, σ ⟨br A, h⟩ = 0) ∧
    ∀ (k : ℕ) (v : Fin n → ℤ) (u : Fin k → Fin n → ℤ) (B : Set (Fin k)),
      LinearIndependent ℝ (fun j => toR (u j)) →
      ∃ (hf : (boxPts v u B).Finite) (h : br (cone v u B) ∈ Sm n), σ ⟨br (cone v u B), h⟩ =
        (∑ p ∈ hf.toFinset, algebraMap (R n) (K n) (mon p)) /
          ∏ j, (1 - algebraMap (R n) (K n) (mon (u j))) :=
  ⟨⟨fun _ => Iff.rfl, fun f g r hg e => (σ_spec f).unique ⟨g, hg, r, e, rfl⟩,
    fun r => (hasVal_ι r).exists⟩, fun _ _ hu h => (periodic hu h).exists,
    fun _ v u B li => ⟨boxPts_finite v u B, (cone_val li).exists⟩⟩

end Arche.Lessons.LatticePolytopes.GeneratingFunctions
