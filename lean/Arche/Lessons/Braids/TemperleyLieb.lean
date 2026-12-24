import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

namespace Arche.Lessons.Braids.TemperleyLieb

/-! ### Pairings without crossings

The points are `0, …, 2n-1`. A partition into sets with two elements is given by the map that
sends each point to its partner. This map is extended by the identity to all natural numbers, so a
pairing is an involution of `ℕ` that moves exactly the points below `2n`. -/

/-- A noncrossing pairing of the `2n` points `0, …, 2n-1`. -/
@[ext] structure Pairing (n : ℕ) where
  /-- The partner of a point. -/
  f : ℕ → ℕ
  inv : ∀ i, f (f i) = i
  moves : ∀ i, f i ≠ i ↔ i < 2 * n
  noncrossing : ∀ a b, a < b → b < f a → f a < f b → False

variable {n : ℕ}

instance : CoeFun (Pairing n) fun _ => ℕ → ℕ := ⟨Pairing.f⟩

lemma Pairing.lt (q : Pairing n) {i : ℕ} (h : i < 2 * n) : q i < 2 * n := by
  rw [← q.moves, q.inv]
  exact ((q.moves i).2 h).symm

lemma Pairing.eq_comm' (q : Pairing n) {i j : ℕ} : q i = j ↔ i = q j :=
  ⟨fun h => by rw [← h, q.inv], fun h => by rw [h, q.inv]⟩

lemma Pairing.inj (q : Pairing n) {i j : ℕ} (h : q i = q j) : i = j := by
  rw [← q.inv i, h, q.inv]

noncomputable instance : DecidableEq (Pairing n) := Classical.decEq _

instance : Finite (Pairing n) := by
  let F : Pairing n → (Fin (2 * n) → Fin (2 * n)) := fun q i => ⟨q i, q.lt i.2⟩
  apply Finite.of_injective F
  intro p q h
  ext i
  by_cases hi : i < 2 * n
  · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
  · rw [not_not.1 (mt (p.moves i).1 hi), not_not.1 (mt (q.moves i).1 hi)]

noncomputable instance : Fintype (Pairing n) := Fintype.ofFinite _

/-- Join `i` with `i+1`, and the former partners with each other. -/
def join (i : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = i then i + 1 else if x = i + 1 then i
  else if x = f i then f (i + 1) else if x = f (i + 1) then f i else f x

/-- The pairing in which `i` is joined with `i+1`. It has no crossings, since `i` and `i+1` are
neighbours. -/
def cup (i : ℕ) (h : i + 1 < 2 * n) (q : Pairing n) : Pairing n where
  f := join i q
  inv x := by
    have := q.inv; have := @q.inj; have := (q.moves i).2 (by omega)
    have := (q.moves (i + 1)).2 h
    unfold join; grind
  moves x := by
    have := q.inv; have := @q.inj; have := q.moves; have := @q.lt
    unfold join; grind
  noncrossing a b h1 h2 h3 := by
    have h4 := q.inv; have h5 := @q.inj; have h6 := q.moves; have h7 := q.noncrossing
    unfold join at h2 h3; grind

/-- The pairing of `i` with `2n-1-i`. -/
def parallel (n : ℕ) : Pairing n where
  f i := if i < 2 * n then 2 * n - 1 - i else i
  inv i := by grind
  moves i := by grind
  noncrossing a b h1 h2 h3 := by grind

@[simp] lemma cup_apply (i : ℕ) (h) (q : Pairing n) (x) : cup i h q x = join i q x := rfl
@[simp] lemma parallel_apply (i : ℕ) :
    parallel n i = if i < 2 * n then 2 * n - 1 - i else i := rfl

lemma cup_self {i : ℕ} (h : i + 1 < 2 * n) (q : Pairing n) : cup i h q i = i + 1 := by simp [join]

lemma cup_of_eq {i : ℕ} (h : i + 1 < 2 * n) {q : Pairing n} (e : q i = i + 1) : cup i h q = q := by
  have := q.inv; have := @q.inj
  ext x
  simp only [cup_apply, join]; grind

lemma cup_far {i j : ℕ} (hi : i + 1 < 2 * n) (hj : j + 1 < 2 * n) (h : i + 2 ≤ j) (q : Pairing n) :
    cup i hi (cup j hj q) = cup j hj (cup i hi q) := by
  have := q.inv; have := @q.inj; have := (q.moves i).2 (by omega)
  have := (q.moves (i + 1)).2 (by omega); have := (q.moves j).2 (by omega)
  have := (q.moves (j + 1)).2 (by omega)
  ext x
  simp only [cup_apply, join]; grind

lemma cup_near {i : ℕ} (h : i + 2 < 2 * n) (q : Pairing n) (e : q i = i + 1) :
    cup i (by omega) (cup (i + 1) h q) = q := by
  have := q.inv; have := @q.inj; have := (q.moves i).2 (by omega)
  have := (q.moves (i + 1)).2 (by omega); have := (q.moves (i + 2)).2 (by omega)
  ext x
  simp only [cup_apply, join]; grind

lemma cup_near' {i : ℕ} (h : i + 2 < 2 * n) (q : Pairing n) (e : q (i + 1) = i + 2) :
    cup (i + 1) h (cup i (by omega) q) = q := by
  have := q.inv; have := @q.inj; have := (q.moves i).2 (by omega)
  have := (q.moves (i + 1)).2 (by omega); have := (q.moves (i + 2)).2 (by omega)
  ext x
  simp only [cup_apply, join]; grind

/-! ### The module and the algebra -/

variable {R : Type*} [CommRing R] (δ : R)

/-- The factor of a closed curve that `E i` splits off. -/
def factor (i : ℕ) (q : Pairing n) : R := if q i = i + 1 then δ else 1

/-- The linear map `E_{i+1}` of the atom on the free module on the pairings. -/
noncomputable def E (i : ℕ) (h : i + 1 < 2 * n) : (Pairing n →₀ R) →ₗ[R] (Pairing n →₀ R) :=
  Finsupp.linearCombination R fun q => factor δ i q • Finsupp.single (cup i h q) 1

lemma E_single (i : ℕ) (h : i + 1 < 2 * n) (q : Pairing n) (c : R) :
    E δ i h (Finsupp.single q c) = (c * factor δ i q) • Finsupp.single (cup i h q) 1 := by
  simp [E, Finsupp.linearCombination_single]

lemma ext_single {M : Type*} [AddCommMonoid M] [Module R M] {f g : (Pairing n →₀ R) →ₗ[R] M}
    (h : ∀ q, f (Finsupp.single q 1) = g (Finsupp.single q 1)) : f = g :=
  Finsupp.lhom_ext' fun q => LinearMap.ext_ring (h q)

lemma factor_far {i j : ℕ} (hi : i + 1 < 2 * n) (hj : j + 1 < 2 * n) (h : i + 2 ≤ j)
    (q : Pairing n) :
    factor δ j q * factor δ i (cup j hj q) = factor δ i q * factor δ j (cup i hi q) := by
  have := q.inv; have := @q.inj; have := (q.moves i).2 (by omega)
  have := (q.moves (i + 1)).2 (by omega); have := (q.moves j).2 (by omega)
  have := (q.moves (j + 1)).2 (by omega)
  have a : cup j hj q i = i + 1 ↔ q i = i + 1 ∨ (q i = j ∧ q (i + 1) = j + 1) ∨
      (q i = j + 1 ∧ q (i + 1) = j) := by
    simp only [cup_apply, join]; grind
  have b : cup i hi q j = j + 1 ↔ q j = j + 1 ∨ (q i = j ∧ q (i + 1) = j + 1) ∨
      (q i = j + 1 ∧ q (i + 1) = j) := by
    simp only [cup_apply, join]; grind
  simp only [factor, a, b]
  grind

lemma factor_near {i : ℕ} (h : i + 2 < 2 * n) (q : Pairing n) (e : q i = i + 1) :
    factor δ (i + 1) q = 1 ∧ factor δ i (cup (i + 1) h q) = 1 := by
  have := q.inv; have := (q.moves i).2 (by omega)
  have := (q.moves (i + 1)).2 (by omega); have := (q.moves (i + 2)).2 (by omega)
  constructor
  · exact ite_eq_right (by grind)
  · refine ite_eq_right ?_
    simp only [cup_apply, join]; grind

lemma factor_near' {i : ℕ} (h : i + 2 < 2 * n) (q : Pairing n) (e : q (i + 1) = i + 2) :
    factor δ i q = 1 ∧ factor δ (i + 1) (cup i (by omega) q) = 1 := by
  have := q.inv; have := (q.moves i).2 (by omega)
  have := (q.moves (i + 1)).2 (by omega); have := (q.moves (i + 2)).2 (by omega)
  constructor
  · exact ite_eq_right (by grind)
  · refine ite_eq_right ?_
    simp only [cup_apply, join]; grind

/-- Step 1. `E_i² = δ E_i`. -/
lemma E_sq (i : ℕ) (h : i + 1 < 2 * n) : E δ i h * E δ i h = δ • E δ i h := by
  apply ext_single; intro q
  simp only [mul_apply_eq_comp, E_single, map_smul, LinearMap.smul_apply, one_mul]
  rw [cup_of_eq h (cup_self h q), show factor δ i (cup i h q) = δ from ite_eq_left (cup_self h q),
    smul_smul, smul_smul, mul_comm]

/-- Step 1. `E_i E_j = E_j E_i` for distant `i`, `j`. -/
lemma E_far {i j : ℕ} (hi : i + 1 < 2 * n) (hj : j + 1 < 2 * n) (h : i + 2 ≤ j) :
    E δ i hi * E δ j hj = E δ j hj * E δ i hi := by
  apply ext_single; intro q
  simp only [mul_apply_eq_comp, E_single, map_smul, one_mul]
  rw [cup_far hi hj h, smul_smul, smul_smul, factor_far δ hi hj h]

/-- Step 1. `E_i E_{i+1} E_i = E_i`. -/
lemma E_near {i : ℕ} (h : i + 2 < 2 * n) :
    E δ i (by omega) * E δ (i + 1) h * E δ i (by omega) = E δ i (by omega) := by
  apply ext_single; intro q
  simp only [mul_apply_eq_comp, E_single, map_smul, one_mul]
  have e := cup_self (by omega : i + 1 < 2 * n) q
  rw [cup_near h _ e, (factor_near δ h _ e).1, (factor_near δ h _ e).2, one_smul, one_smul]

/-- Step 1. `E_{i+1} E_i E_{i+1} = E_{i+1}`. -/
lemma E_near' {i : ℕ} (h : i + 2 < 2 * n) :
    E δ (i + 1) h * E δ i (by omega) * E δ (i + 1) h = E δ (i + 1) h := by
  apply ext_single; intro q
  simp only [mul_apply_eq_comp, E_single, map_smul, one_mul]
  have e := cup_self h q
  rw [cup_near' h _ e, (factor_near' δ h _ e).1, (factor_near' δ h _ e).2, one_smul, one_smul]

/-- The relations of the Temperley–Lieb algebra. -/
inductive Rel (n : ℕ) (δ : R) : FreeAlgebra R (Fin (n - 1)) → FreeAlgebra R (Fin (n - 1)) → Prop
  | square (i) : Rel n δ (.ι R i * .ι R i) (δ • .ι R i)
  | near (i j : Fin (n - 1)) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      Rel n δ (.ι R i * .ι R j * .ι R i) (.ι R i)
  | far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
      Rel n δ (.ι R i * .ι R j) (.ι R j * .ι R i)

/-- The Temperley–Lieb algebra `TL_n`, given by generators and relations. -/
abbrev TL (n : ℕ) (δ : R) : Type _ := RingQuot (Rel n δ)

/-- The generator `e_{i+1}` of the atom. -/
def gen (n : ℕ) (δ : R) (i : Fin (n - 1)) : TL n δ := RingQuot.mkAlgHom R (Rel n δ) (.ι R i)

lemma gen_sq (i : Fin (n - 1)) : gen n δ i * gen n δ i = δ • gen n δ i := by
  have := RingQuot.mkAlgHom_rel R (Rel.square (δ := δ) i)
  simpa [gen] using this

lemma gen_near (i j : Fin (n - 1)) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    gen n δ i * gen n δ j * gen n δ i = gen n δ i := by
  have := RingQuot.mkAlgHom_rel R (Rel.near (δ := δ) i j h)
  simpa [gen] using this

lemma gen_far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    gen n δ i * gen n δ j = gen n δ j * gen n δ i := by
  have := RingQuot.mkAlgHom_rel R (Rel.far (δ := δ) i j h)
  simpa [gen] using this

/-- The universal property of `TL_n`. -/
def tlLift {A : Type*} [Ring A] [Algebra R A] (f : Fin (n - 1) → A)
    (sq : ∀ i, f i * f i = δ • f i)
    (near : ∀ i j : Fin (n - 1), i.val + 1 = j.val ∨ j.val + 1 = i.val → f i * f j * f i = f i)
    (far : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val → f i * f j = f j * f i) :
    TL n δ →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro x y (i | ⟨i, j, h⟩ | ⟨i, j, h⟩)
    · simpa using sq i
    · simpa using near i j h
    · simpa using far i j h⟩

@[simp] lemma tlLift_gen {A : Type*} [Ring A] [Algebra R A] (f : Fin (n - 1) → A) (sq) (near) (far)
    (i) : tlLift δ f sq near far (gen n δ i) = f i := by simp [tlLift, gen]

lemma tl_hom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : TL n δ →ₐ[R] A}
    (h : ∀ i, f (gen n δ i) = g (gen n δ i)) : f = g :=
  RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext h))

/-- The action of `TL_n` on the pairings, with `e_i q = E_i q` for `i ≤ n - 1`. -/
noncomputable def act (n : ℕ) (δ : R) : TL n δ →ₐ[R] Module.End R (Pairing n →₀ R) :=
  tlLift δ (fun i => E δ i.val (by omega)) (fun i => E_sq δ i _)
    (fun i j h => by
      obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
      rcases h with h | h <;> (simp only at h; subst h)
      · exact E_near δ (by omega)
      · exact E_near' δ (by omega))
    (fun i j h => h.elim (fun h => E_far δ _ _ h) (fun h => (E_far δ _ _ h).symm))

@[simp] lemma act_gen (i : Fin (n - 1)) : act n δ (gen n δ i) = E δ i.val (by omega) :=
  tlLift_gen ..

/-! ### Steps 2 and 3: all pairings are reached -/

/-- If two points are paired, then there is a pair of neighbours between them. -/
lemma exists_neighbours (q : Pairing n) (d a : ℕ) (h : q a = a + d + 1) :
    ∃ j, a ≤ j ∧ j + 1 ≤ a + d + 1 ∧ q j = j + 1 := by
  induction d using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨a, le_rfl, le_rfl, h⟩
    have h1 := q.noncrossing; have h2 := q.inv; have h3 := (q.moves (a + 1)).2 (by
      have := q.lt ((q.moves a).1 (by omega)); omega)
    have h4 := @q.inj
    have h5 : q (a + 1) < q a := by
      by_contra hc
      exact h1 a (a + 1) (by omega) (by omega) (lt_of_le_of_ne (not_lt.1 hc) (by grind))
    have h6 : a + 1 < q (a + 1) := by
      by_contra hc
      have : q (a + 1) ≠ a := by grind
      exact h1 (q (a + 1)) a (by omega) (by rw [h2]; omega) (by rw [h2]; omega)
    obtain ⟨j, j1, j2, j3⟩ := ih (q (a + 1) - (a + 1) - 1) (by omega) (a + 1) (by omega)
    exact ⟨j, by omega, by omega, j3⟩

/-- The upper points that are paired with upper points. -/
def upper (q : Pairing n) : Finset ℕ := (Finset.range n).filter fun i => q i < n

/-- The image of `TL_n` in the module, as a submodule. -/
noncomputable def reach (n : ℕ) (δ : R) : Submodule R (Pairing n →₀ R) :=
  LinearMap.range ((LinearMap.applyₗ (Finsupp.single (parallel n) (1 : R))).comp
    (act n δ).toLinearMap)

lemma mem_reach {v : Pairing n →₀ R} :
    v ∈ reach n δ ↔ ∃ a, act n δ a (Finsupp.single (parallel n) 1) = v := Iff.rfl

/-- Two equal actions on the parallel pairing: `E_i q₀ = E_{2n-i} q₀`. -/
lemma E_parallel {i : ℕ} (h : i + 1 < n) :
    E δ i (by omega) (Finsupp.single (parallel n) 1) =
      E δ (2 * n - 2 - i) (by omega) (Finsupp.single (parallel n) 1) := by
  rw [E_single, E_single]
  have : cup i (by omega) (parallel n) = cup (2 * n - 2 - i) (by omega) (parallel n) := by
    ext x; simp only [cup_apply, join, parallel_apply]; grind
  rw [this]
  congr 2
  simp only [factor, parallel_apply]; grind

lemma tl_induction {C : TL n δ → Prop} (scalar : ∀ r, C (algebraMap R _ r))
    (gen : ∀ i, C (gen n δ i)) (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : TL n δ) : C a := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel n δ) a
  induction x using FreeAlgebra.induction with
  | grade0 r => simpa using scalar r
  | grade1 i => exact gen i
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- The lower maps `E_j` commute with the action of `TL_n`. -/
lemma E_comm_act {j : ℕ} (h1 : n ≤ j) (h2 : j + 1 < 2 * n) (a : TL n δ) :
    E δ j h2 * act n δ a = act n δ a * E δ j h2 := by
  induction a using tl_induction with
  | scalar r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | gen i => rw [act_gen]; exact (E_far δ _ _ (by omega)).symm
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

/-- `TL_n q₀` is mapped to itself by all `E_j` except the one in the middle. -/
lemma reach_E {j : ℕ} (h : j + 1 < 2 * n) (hj : j + 1 ≠ n) {v : Pairing n →₀ R}
    (hv : v ∈ reach n δ) : E δ j h v ∈ reach n δ := by
  obtain ⟨a, rfl⟩ := hv
  rcases lt_or_gt_of_ne hj with hj | hj
  · exact ⟨gen n δ ⟨j, by omega⟩ * a, by simp⟩
  · refine ⟨a * gen n δ ⟨2 * n - 2 - j, by omega⟩, ?_⟩
    have := LinearMap.congr_fun (E_comm_act δ (by omega) h a) (Finsupp.single (parallel n) 1)
    simp only [mul_apply_eq_comp] at this
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
      map_mul, mul_apply_eq_comp, act_gen]
    rw [this, E_parallel δ (by omega)]
    congr 3; omega

/-- A pairing is reached if it arises from a reached one without a factor. -/
lemma reach_of_cup {j : ℕ} (h : j + 1 < 2 * n) (hj : j + 1 ≠ n) {p q : Pairing n}
    (hp : p j ≠ j + 1) (e : cup j h p = q)
    (hv : Finsupp.single p (1 : R) ∈ reach n δ) : Finsupp.single q (1 : R) ∈ reach n δ := by
  have := reach_E δ h hj hv
  rwa [E_single, factor, ite_eq_right hp, one_mul, one_smul, e] at this

/-- Step 2. A cup of two neighbours can be moved to the right. -/
lemma move_right {j : ℕ} (h : j + 2 < 2 * n) (hj : j + 1 ≠ n) (q : Pairing n) (e : q j = j + 1)
    (hv : Finsupp.single (cup (j + 1) h q) (1 : R) ∈ reach n δ) :
    Finsupp.single q (1 : R) ∈ reach n δ := by
  refine reach_of_cup δ (by omega) hj (?_) (cup_near h q e) hv
  have := q.inv; have := (q.moves j).2 (by omega)
  have := (q.moves (j + 1)).2 (by omega); have := (q.moves (j + 2)).2 (by omega)
  simp only [cup_apply, join]; grind

/-- Step 2. A cup of two neighbours can be moved to the left. -/
lemma move_left {j : ℕ} (h : j + 2 < 2 * n) (hj : j + 2 ≠ n) (q : Pairing n)
    (e : q (j + 1) = j + 2)
    (hv : Finsupp.single (cup j (by omega) q) (1 : R) ∈ reach n δ) :
    Finsupp.single q (1 : R) ∈ reach n δ := by
  refine reach_of_cup δ h hj (?_) (cup_near' h q e) hv
  have := q.inv; have := (q.moves j).2 (by omega)
  have := (q.moves (j + 1)).2 (by omega); have := (q.moves (j + 2)).2 (by omega)
  simp only [cup_apply, join]; grind

/-- Moving an upper cup does not change the number of upper cups. -/
lemma upper_right {j : ℕ} (h : j + 2 < n) (q : Pairing n) (e : q j = j + 1) :
    (upper (cup (j + 1) (by omega) q)).card = (upper q).card := by
  have := q.inv; have := @q.inj; have := (q.moves (j + 2)).2 (by omega)
  let g : ℕ → ℕ := fun x => if x = j then j + 2 else if x = j + 2 then j else x
  apply Finset.card_nbij' g g
  · intro x hx
    simp only [upper, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, cup_apply, join, g]
      at hx ⊢
    grind
  · intro x hx
    simp only [upper, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, cup_apply, join, g]
      at hx ⊢
    grind
  · intro x _; simp only [g]; grind
  · intro x _; simp only [g]; grind

/-- Moving a lower cup does not change the upper cups. -/
lemma upper_left {j : ℕ} (h1 : n ≤ j) (h : j + 2 < 2 * n) (q : Pairing n) (e : q (j + 1) = j + 2) :
    upper (cup j (by omega) q) = upper q := by
  have := q.inv; have := @q.inj; have := (q.moves j).2 (by omega)
  ext x
  simp only [upper, Finset.mem_filter, Finset.mem_range, cup_apply, join]
  grind

/-- A pairing without upper cups is the parallel one: the pairs that connect both sides are
nested. -/
lemma eq_parallel (q : Pairing n) (h : ∀ i < n, n ≤ q i) : q = parallel n := by
  have anti : ∀ i j, i < j → j < n → q j < q i := by
    intro i j hij hj
    by_contra hc
    exact q.noncrossing i j hij (by have := h i (by omega); omega)
      (lt_of_le_of_ne (not_lt.1 hc) (fun e => by have := q.inj e; omega))
  have up : ∀ i < n, q i + i + 1 ≤ 2 * n := by
    intro i
    induction i with
    | zero => intro hi; have := q.lt (i := 0) (by omega); omega
    | succ i ih => intro hi; have := anti i (i + 1) (by omega) hi; have := ih (by omega); omega
  have down : ∀ d i, i + d + 1 = n → 2 * n ≤ q i + i + 1 := by
    intro d
    induction d with
    | zero => intro i hi; have := h i (by omega); omega
    | succ d ih => intro i hi; have := anti i (i + 1) (by omega) (by omega)
                   have := ih (i + 1) (by omega); omega
  have eq : ∀ i < n, q i = 2 * n - 1 - i := fun i hi => by
    have := up i hi; have := down (n - 1 - i) i (by omega); omega
  have := q.inv; have := q.moves
  ext x
  rw [parallel_apply]
  by_cases h1 : x < n
  · rw [eq x h1]; grind
  · by_cases h2 : x < 2 * n
    · have := eq (2 * n - 1 - x) (by omega); grind
    · grind

/-- A pairing with an upper cup has a lower cup. -/
lemma exists_lower (q : Pairing n) {i : ℕ} (hi : i < n) (h : q i < n) :
    ∃ j, n ≤ j ∧ j < 2 * n ∧ n ≤ q j := by
  by_contra hc
  push Not at hc
  have : (Finset.Ico n (2 * n)).card ≤ ((Finset.range n).erase i).card := by
    apply Finset.card_le_card_of_injOn q
    · intro x hx
      simp only [Finset.coe_Ico, Set.mem_Ico] at hx
      simp only [Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, Set.mem_Iio,
        Set.mem_singleton_iff]
      exact ⟨hc x hx.1 hx.2, fun e => by rw [q.eq_comm'] at e; omega⟩
    · intro x _ y _ e; exact q.inj e
  rw [Finset.card_erase_of_mem (by simpa using hi)] at this
  simp at this
  omega

/-- Step 3. The set `TL_n q₀` contains all noncrossing pairings. The induction is on the number of
upper points that are paired with upper points. -/
theorem reach_single (q : Pairing n) : Finsupp.single q (1 : R) ∈ reach n δ := by
  induction hc : (upper q).card using Nat.strong_induction_on generalizing q with
  | _ c ih =>
    -- both cups are in the middle
    have mid : ∀ q : Pairing n, (upper q).card = c → ∀ h : 2 ≤ n, q (n - 2) = n - 1 →
        q n = n + 1 → Finsupp.single q (1 : R) ∈ reach n δ := by
      intro q hc h e1 e2
      have i1 := q.inv; have i2 := @q.inj; have i3 := q.moves; have i4 := q.lt (i := n) (by omega)
      have e : cup (n - 2) (by omega) (cup (n - 1) (by omega) q) = q := by
        ext x; simp only [cup_apply, join]; grind
      refine reach_of_cup δ (by omega) (by omega) ?_ e (ih _ ?_ _ rfl)
      · simp only [cup_apply, join]; grind
      · refine lt_of_lt_of_eq (Finset.card_lt_card ?_) hc
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨n - 1, ?_, ?_⟩ <;>
            simp only [upper, Finset.mem_filter, Finset.mem_range, cup_apply, join] <;> grind
        · intro x
          simp only [upper, Finset.mem_filter, Finset.mem_range, cup_apply, join]
          grind
    -- the lower cup is moved to the left
    have low : ∀ d, ∀ q : Pairing n, (upper q).card = c → ∀ h : 2 ≤ n, q (n - 2) = n - 1 →
        n + d + 1 < 2 * n → q (n + d) = n + d + 1 → Finsupp.single q (1 : R) ∈ reach n δ := by
      intro d
      induction d with
      | zero => intro q hc h e1 _ e2; exact mid q hc h e1 e2
      | succ d ihd =>
        intro q hc h e1 h2 e2
        refine move_left δ (j := n + d) (by omega) (by omega) q e2
          (ihd _ ?_ h ?_ (by omega) (cup_self _ _))
        · exact (congrArg _ (upper_left (j := n + d) (by omega) (by omega) q e2)).trans hc
        · have i1 := q.inv; have i2 := @q.inj; have i3 := q.moves
          simp only [cup_apply, join]; grind
    -- the upper cup is moved to the right
    have high : ∀ d j, j + 2 + d = n → ∀ q : Pairing n, (upper q).card = c → q j = j + 1 →
        ∀ k, n ≤ k → k + 1 < 2 * n → q k = k + 1 → Finsupp.single q (1 : R) ∈ reach n δ := by
      intro d
      induction d with
      | zero =>
        intro j hj q hc e k h1 h2 e2
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
        exact low d q hc (by omega) (by grind) h2 e2
      | succ d ihd =>
        intro j hj q hc e k h1 h2 e2
        refine move_right δ (j := j) (by omega) (by omega) q e
          (ihd (j + 1) (by omega) _ ?_ (cup_self _ _) k h1 h2 ?_)
        · rw [upper_right (by omega) q e, hc]
        · have i1 := q.inv; have i2 := @q.inj; have i3 := q.moves
          simp only [cup_apply, join]; grind
    by_cases hq : ∀ i < n, n ≤ q i
    · rw [eq_parallel q hq]; exact ⟨1, by simp⟩
    push Not at hq
    obtain ⟨i, hi, hiq⟩ := hq
    obtain ⟨k, k1, k2, k3⟩ := exists_lower q hi hiq
    have i1 := q.inv; have i3 := q.moves
    obtain ⟨j, -, j2, j3⟩ : ∃ j, 0 ≤ j ∧ j + 1 < n ∧ q j = j + 1 := by
      rcases lt_or_gt_of_ne ((q.moves i).2 (by omega)) with h | h
      · obtain ⟨j, _, h2, h3⟩ := exists_neighbours q (i - q i - 1) (q i) (by rw [i1]; omega)
        exact ⟨j, by omega, by omega, h3⟩
      · obtain ⟨j, _, h2, h3⟩ := exists_neighbours q (q i - i - 1) i (by omega)
        exact ⟨j, by omega, by omega, h3⟩
    obtain ⟨l, l1, l2, l3⟩ : ∃ j, n ≤ j ∧ j + 1 < 2 * n ∧ q j = j + 1 := by
      have := q.lt k2
      rcases lt_or_gt_of_ne ((q.moves k).2 k2) with h | h
      · obtain ⟨j, _, h2, h3⟩ := exists_neighbours q (k - q k - 1) (q k) (by rw [i1]; omega)
        exact ⟨j, by omega, by omega, h3⟩
      · obtain ⟨j, _, h2, h3⟩ := exists_neighbours q (q k - k - 1) k (by omega)
        exact ⟨j, by omega, by omega, h3⟩
    exact high (n - 2 - j) j (by omega) q hc j3 l l1 l2 l3

/-! ### Steps 4 and 5: words -/

/-- The product of a word in the generators. A letter `i` stands for `e_{i+1}`; letters without a
meaning are sent to `0` and never occur below. -/
noncomputable def value (n : ℕ) (δ : R) (w : List ℕ) : TL n δ :=
  (w.map fun i => if h : i < n - 1 then gen n δ ⟨i, h⟩ else 0).prod

@[simp] lemma value_nil : value n δ [] = 1 := rfl
@[simp] lemma value_append (u v : List ℕ) : value n δ (u ++ v) = value n δ u * value n δ v := by
  simp [value]
lemma value_cons (i : ℕ) (v : List ℕ) : value n δ (i :: v) = value n δ [i] * value n δ v := by
  simp [value]
lemma value_single {i : ℕ} (h : i < n - 1) : value n δ [i] = gen n δ ⟨i, h⟩ := by simp [value, h]

/-- A word is split at the first place of a letter. -/
lemma split_first {a : ℕ} {w : List ℕ} (h : a ∈ w) : ∃ u v, w = u ++ a :: v ∧ a ∉ u :=
  List.eq_append_cons_of_mem h

/-- All letters are smaller than `m`. -/
def Below (m : ℕ) (w : List ℕ) : Prop := ∀ i ∈ w, i < m

lemma below_append {m : ℕ} {u v : List ℕ} : Below m (u ++ v) ↔ Below m u ∧ Below m v :=
  List.forall_mem_append

lemma below_cons {m i : ℕ} {v : List ℕ} : Below m (i :: v) ↔ i < m ∧ Below m v :=
  List.forall_mem_cons

lemma below_nil {m : ℕ} : Below m [] := by simp [Below]

lemma Below.mono {m k : ℕ} (h : m ≤ k) {w : List ℕ} (hw : Below m w) : Below k w :=
  fun i hi => (hw i hi).trans_le h

/-- The word `v` is equal to `w` up to a power of `δ`, and it is not longer. -/
def Red (n : ℕ) (δ : R) (w v : List ℕ) : Prop :=
  (∃ c : ℕ, value n δ w = δ ^ c • value n δ v) ∧ v.length ≤ w.length

variable {δ}

lemma Red.refl (w : List ℕ) : Red n δ w w := ⟨⟨0, by simp⟩, le_rfl⟩

lemma Red.of_eq {w v : List ℕ} (h : value n δ w = value n δ v) (l : v.length ≤ w.length) :
    Red n δ w v := ⟨⟨0, by simp [h]⟩, l⟩

lemma Red.trans {u v w : List ℕ} (h : Red n δ u v) (k : Red n δ v w) : Red n δ u w := by
  obtain ⟨⟨c, hc⟩, l⟩ := h; obtain ⟨⟨d, hd⟩, l'⟩ := k
  exact ⟨⟨c + d, by rw [hc, hd, smul_smul, pow_add]⟩, l'.trans l⟩

lemma Red.append {u v u' v' : List ℕ} (h : Red n δ u v) (k : Red n δ u' v') :
    Red n δ (u ++ u') (v ++ v') := by
  obtain ⟨⟨c, hc⟩, l⟩ := h; obtain ⟨⟨d, hd⟩, l'⟩ := k
  refine ⟨⟨c + d, ?_⟩, by simp; omega⟩
  rw [value_append, value_append, hc, hd, smul_mul_smul_comm, pow_add]

/-- A letter commutes with a word whose letters are smaller by at least two. -/
lemma value_comm {m : ℕ} (hm : m < n - 1) {w : List ℕ} (hw : Below (m - 1) w) :
    value n δ (m :: w) = value n δ (w ++ [m]) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := below_cons.1 hw
    rw [value_cons] at ih ⊢
    rw [value_cons δ i, List.cons_append, value_cons δ i (w ++ [m]), ← ih hw, ← mul_assoc,
      ← mul_assoc, value_single δ hm, value_single δ (by omega), gen_far δ _ _ (by simp; omega)]

/-- Two letters `m` with a word between them that contains `m-1` at most once: one of them can be
removed. -/
lemma remove {m : ℕ} (hm : m < n - 1) {w : List ℕ} (hw : Below m w)
    (hc : w.count (m - 1) ≤ 1) :
    ∃ w', Red n δ (m :: (w ++ [m])) w' ∧ Below (m + 1) w' ∧ w'.count m = 1 ∧
      w'.length < (m :: (w ++ [m])).length := by
  have count0 : ∀ v : List ℕ, Below m v → v.count m = 0 := fun v hv =>
    List.count_eq_zero.2 fun h => absurd (hv m h) (lt_irrefl m)
  by_cases hmem : m - 1 ∈ w
  · -- the letter `m-1` occurs once
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hmem
    obtain ⟨hu, hv⟩ := below_append.1 hw
    obtain ⟨h1, hv⟩ := below_cons.1 hv
    rw [List.count_append, List.count_cons_self] at hc
    have less : ∀ v : List ℕ, Below m v → v.count (m - 1) = 0 → Below (m - 1) v :=
      fun v hv h i hi => by
        have := hv i hi
        have : i ≠ m - 1 := fun e => List.count_eq_zero.1 h (e ▸ hi)
        omega
    have hu' := less u hu (by omega)
    have hv' := less v hv (by omega)
    refine ⟨u ++ m :: v, .of_eq ?_ (by simp; omega), ?_, ?_, by simp⟩
    · have a := value_comm (δ := δ) hm hu'
      have b := value_comm (δ := δ) hm hv'
      calc value n δ (m :: (u ++ (m - 1) :: v ++ [m]))
          = value n δ (m :: u) * value n δ [m - 1] * value n δ (v ++ [m]) := by
            rw [← value_append, ← value_append]; simp
        _ = value n δ u * (value n δ [m] * value n δ [m - 1] * value n δ [m]) * value n δ v := by
            rw [a, ← b, value_append, value_cons δ m v]; simp only [mul_assoc]
        _ = value n δ (u ++ m :: v) := by
            rw [value_single δ hm, value_single δ (by omega), gen_near δ _ _ (by simp; omega),
              value_append, value_cons δ m v, value_single δ hm, mul_assoc]
    · exact below_append.2 ⟨hu.mono (by omega), below_cons.2 ⟨by omega, hv.mono (by omega)⟩⟩
    · rw [List.count_append, List.count_cons_self, count0 u hu, count0 v hv]
  · -- the letter `m-1` does not occur
    have hw' : Below (m - 1) w := fun i hi => by
      have := hw i hi
      have : i ≠ m - 1 := fun e => hmem (e ▸ hi)
      omega
    refine ⟨w ++ [m], ⟨⟨1, ?_⟩, by simp⟩, ?_, ?_, by simp⟩
    · rw [← List.cons_append, value_append, value_comm hm hw', value_append, mul_assoc,
        value_single δ hm, gen_sq, pow_one, mul_smul_comm]
    · exact below_append.2 ⟨hw.mono (by omega), below_cons.2 ⟨by omega, below_nil⟩⟩
    · simp [count0 w hw]

/-- Step 4. Every word is a power of `δ` times a word in which the greatest index occurs at most
once. -/
lemma once (m : ℕ) (hm : m < n - 1) (w : List ℕ) (hw : Below (m + 1) w) :
    ∃ w', Red n δ w w' ∧ Below (m + 1) w' ∧ w'.count m ≤ 1 := by
  induction m using Nat.strong_induction_on generalizing w with
  | _ m ihm =>
  induction hc : w.length using Nat.strong_induction_on generalizing w with
  | _ c ih =>
    by_cases h1 : w.count m ≤ 1
    · exact ⟨w, .refl w, hw, h1⟩
    obtain ⟨u, r, rfl, hu⟩ := split_first
      (List.count_pos_iff.1 (by omega : 0 < w.count m))
    rw [List.count_append, List.count_cons_self, List.count_eq_zero.2 hu] at h1
    obtain ⟨v, t, rfl, hv⟩ := split_first
      (List.count_pos_iff.1 (by omega : 0 < r.count m))
    obtain ⟨bu, br⟩ := below_append.1 hw
    obtain ⟨-, br⟩ := below_cons.1 br
    obtain ⟨bv, bt⟩ := below_append.1 br
    obtain ⟨-, bt⟩ := below_cons.1 bt
    have bv' : Below m v := fun i hi => by
      have := bv i hi
      have : i ≠ m := fun e => hv (e ▸ hi)
      omega
    -- the word between two places can be assumed to contain `m-1` at most once
    obtain ⟨v', rv, bv', cv⟩ : ∃ v', Red n δ v v' ∧ Below m v' ∧ v'.count (m - 1) ≤ 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · have : v = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => absurd (bv' i hi) (by simp)
        subst this
        exact ⟨[], .refl _, below_nil, by simp⟩
      · obtain ⟨v', a, b, c⟩ := ihm (m - 1) (by omega) (by omega) v (by rwa [Nat.sub_add_cancel h0])
        exact ⟨v', a, by rwa [Nat.sub_add_cancel h0] at b, c⟩
    obtain ⟨x, rx, bx, cx, lx⟩ := remove (n := n) (δ := δ) hm bv' cv
    have red : Red n δ (u ++ m :: (v ++ m :: t)) (u ++ (x ++ t)) := by
      refine (Red.refl u).append ?_
      have : m :: (v ++ m :: t) = ([m] ++ (v ++ [m])) ++ t := by simp
      rw [this]
      exact ((((Red.refl [m]).append (rv.append (.refl [m]))).trans rx)).append (.refl t)
    obtain ⟨w', rw', bw', cw'⟩ := ih (u ++ (x ++ t)).length (by
      rw [← hc]; have := rv.2; simp at lx ⊢; omega) (u ++ (x ++ t))
      (below_append.2 ⟨bu, below_append.2 ⟨bx, bt⟩⟩) rfl
    exact ⟨w', red.trans rw', bw', cw'⟩

/-- The word `i, i-1, …, k`. -/
def run (i k : ℕ) : List ℕ := (List.range' k (i + 1 - k)).reverse

lemma run_self (i : ℕ) : run i i = [i] := by simp [run]

lemma run_succ {i k : ℕ} (h : k ≤ i) : run (i + 1) k = (i + 1) :: run i k := by
  have : i + 1 + 1 - k = (i + 1 - k) + 1 := by omega
  rw [run, this, List.range'_1_concat, List.reverse_append]
  simp [run]; omega

lemma mem_run {i k j : ℕ} : j ∈ run i k ↔ k ≤ j ∧ j ≤ i := by
  simp [run]; omega

/-- Step 5, first part. A word with one letter `m` can be written so that this letter begins a
descending run at the end. -/
lemma push (m : ℕ) (hm : m < n - 1) (u v : List ℕ) (hu : Below m u) (hv : Below m v) :
    ∃ u' k, Below m u' ∧ k ≤ m ∧ Red n δ (u ++ m :: v) (u' ++ run m k) := by
  induction m using Nat.strong_induction_on generalizing u v with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · have : v = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => absurd (hv i hi) (by simp)
    subst this
    exact ⟨u, 0, hu, le_rfl, by rw [run_self]; exact .refl _⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v', rv, bv, cv⟩ := once (n := n) (δ := δ) m (by omega) v hv
  have red := (Red.refl (n := n) (δ := δ) (u ++ [m + 1])).append rv
  simp only [List.append_assoc, List.singleton_append] at red
  by_cases hmem : m ∈ v'
  · obtain ⟨x, y, rfl, hx⟩ := split_first hmem
    rw [List.count_append, List.count_cons_self] at cv
    have hy : m ∉ y := List.count_eq_zero.1 (by omega)
    obtain ⟨bx, by'⟩ := below_append.1 bv
    obtain ⟨-, by'⟩ := below_cons.1 by'
    have less : ∀ v : List ℕ, Below (m + 1) v → m ∉ v → Below m v := fun v hv h i hi => by
      have := hv i hi
      have : i ≠ m := fun e => h (e ▸ hi)
      omega
    obtain ⟨z, k, bz, hk, rz⟩ := ih m (by omega) (by omega) [] y below_nil (less y by' hy)
    refine ⟨u ++ (x ++ z), k, ?_, by omega, red.trans ?_⟩
    · exact below_append.2 ⟨hu, below_append.2 ⟨bx, bz.mono (by omega)⟩⟩
    · rw [run_succ hk]
      have a := value_comm (δ := δ) (m := m + 1) hm (less x bx hx)
      have b := value_comm (δ := δ) (m := m + 1) hm bz
      have s1 : Red n δ (u ++ (m + 1) :: (x ++ m :: y)) (u ++ (x ++ ([m + 1] ++ (z ++ run m k)))) := by
        refine .trans (.of_eq (v := u ++ (x ++ ([m + 1] ++ m :: y))) ?_ (by simp; omega)) ?_
        · rw [value_append, value_append, ← List.cons_append, value_append, a]
          simp only [value_append, mul_assoc]
        · exact (Red.refl u).append ((Red.refl x).append ((Red.refl [m + 1]).append rz))
      refine s1.trans (.of_eq ?_ (by simp; omega))
      have : [m + 1] ++ (z ++ run m k) = (m + 1) :: z ++ run m k := by simp
      rw [this, value_append, value_append, value_append δ _ (run m k), b, value_append,
        value_append, value_append, value_append, value_cons δ (m + 1) (run m k)]
      simp only [mul_assoc]
  · refine ⟨u ++ v', m + 1, below_append.2 ⟨hu, bv⟩, le_rfl, red.trans (.of_eq ?_ (by simp [run_self]))⟩
    have : Below m v' := fun i hi => by
      have := bv i hi
      have : i ≠ m := fun e => hmem (e ▸ hi)
      omega
    rw [run_self, value_append, value_comm (m := m + 1) hm this]
    simp only [value_append, mul_assoc]

/-- Step 5. The letter `l` before a run that contains `l+1` and `l` makes the word shorter. -/
lemma shorten {m k l : ℕ} (hm : m < n - 1) (h1 : k ≤ l) (h2 : l < m) :
    ∃ w, value n δ (l :: run m k) = value n δ w ∧ w.length < (l :: run m k).length ∧
      Below (m + 1) w := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge l m with h | h
    · obtain ⟨w, e, hl, hb⟩ := ih (by omega) h
      refine ⟨(m + 1) :: w, ?_, ?_, below_cons.2 ⟨by omega, hb.mono (by omega)⟩⟩
      · rw [run_succ (by omega), value_cons δ (m + 1) w, ← e, value_cons, value_cons δ (m + 1),
          value_cons δ l (run m k), ← mul_assoc, ← mul_assoc, value_single δ hm,
          value_single δ (by omega), gen_far δ _ _ (by simp; omega)]
      · rw [run_succ (by omega)]; simp at hl ⊢; omega
    · obtain rfl : l = m := by omega
      refine ⟨run l k, ?_, by rw [run_succ h1]; simp, fun i hi => by
        have := (mem_run.1 hi).2; omega⟩
      obtain ⟨r, hr⟩ : ∃ r, run l k = l :: r := by
        rcases h1.eq_or_lt with rfl | h1
        · exact ⟨[], run_self k⟩
        · obtain ⟨t, rfl⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
          exact ⟨_, run_succ (by omega)⟩
      rw [run_succ h1, hr, value_cons, value_cons δ (l + 1), value_cons δ l r, ← mul_assoc,
        ← mul_assoc, value_single δ hm, value_single δ (by omega), gen_near δ _ _ (by simp)]

/-- The index lists of (c): pairs `(i₁,k₁), …, (iₘ,kₘ)` with increasing first and second entries,
where `k_j ≤ i_j`, and with first entries below `m`. -/
def Normal (m : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) ∧ ∀ a ∈ L, a.2 ≤ a.1 ∧ a.1 < m

/-- The word of a list of pairs. -/
def runs (L : List (ℕ × ℕ)) : List ℕ := L.flatMap fun a => run a.1 a.2

/-- A word of smallest length. -/
def Shortest (n : ℕ) (δ : R) (w : List ℕ) : Prop :=
  ∀ v, Below (n - 1) v → Red n δ w v → w.length ≤ v.length

/-- Step 5 for words of smallest length. -/
lemma normal_of_shortest (m : ℕ) (hm : m ≤ n - 1) (w : List ℕ) (hw : Below m w)
    (hs : Shortest n δ w) : ∃ L, Normal m L ∧ Red n δ w (runs L) := by
  induction m generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => absurd (hw i hi) (by simp)
    exact ⟨[], ⟨by simp, by simp⟩, by subst this; exact .refl _⟩
  | succ m ih =>
    obtain ⟨w', r', b', c'⟩ := once (n := n) (δ := δ) m (by omega) w hw
    have trans : ∀ v, Below (n - 1) v → Red n δ w v → Shortest n δ v := fun v _ r x bx rx =>
      r.2.trans (hs x bx (r.trans rx))
    have s' := trans w' (b'.mono (by omega)) r'
    by_cases hmem : m ∈ w'
    · obtain ⟨u, v, rfl, hu⟩ := split_first hmem
      rw [List.count_append, List.count_cons_self] at c'
      have hv : m ∉ v := List.count_eq_zero.1 (by omega)
      obtain ⟨bu, bv⟩ := below_append.1 b'
      obtain ⟨-, bv⟩ := below_cons.1 bv
      have less : ∀ v : List ℕ, Below (m + 1) v → m ∉ v → Below m v := fun v hv h i hi => by
        have := hv i hi
        have : i ≠ m := fun e => h (e ▸ hi)
        omega
      obtain ⟨x, k, bx, hk, rx⟩ := push (n := n) (δ := δ) m (by omega) u v (less u bu hu) (less v bv hv)
      have brun : Below (n - 1) (run m k) := fun i hi => by
        have := (mem_run.1 hi).2; omega
      have sx := trans _ (below_append.2 ⟨bx.mono (by omega), brun⟩) (r'.trans rx)
      -- the front part is also of smallest length
      have front : Shortest n δ x := fun y by' ry => by
        have := sx (y ++ run m k) (below_append.2 ⟨by', brun⟩) (ry.append (.refl _))
        simpa using this
      obtain ⟨L, ⟨L1, L2⟩, rL⟩ := ih (by omega) x bx front
      refine ⟨L ++ [(m, k)], ⟨?_, ?_⟩, ?_⟩
      · refine List.pairwise_append.2 ⟨L1, by simp, ?_⟩
        rintro ⟨i, l⟩ ha _ hb
        rw [List.mem_singleton] at hb; subst hb
        refine ⟨(L2 _ ha).2, ?_⟩
        -- it is enough to compare with the last run
        have L0 : L ≠ [] := List.ne_nil_of_mem ha
        obtain ⟨M, ⟨i', l'⟩, rfl⟩ : ∃ M b, L = M ++ [b] :=
          ⟨_, _, (List.dropLast_append_getLast L0).symm⟩
        have hl : l ≤ l' := by
          rcases List.mem_append.1 ha with h | h
          · exact ((List.pairwise_append.1 L1).2.2 _ h (i', l') (by simp)).2.le
          · simp at h; omega
        obtain ⟨q1, q2⟩ := L2 (i', l') (by simp)
        simp only at q1 q2 ⊢
        refine lt_of_le_of_lt hl ?_
        by_contra hc
        obtain ⟨y, ey, ly, by'⟩ := shorten (n := n) (δ := δ) (m := m) (k := k) (l := l') (by omega)
          (by omega) (by omega)
        obtain ⟨z, hz⟩ : ∃ z, run i' l' = z ++ [l'] := by
          refine ⟨(List.range' (l' + 1) (i' - l')).reverse, ?_⟩
          have : i' + 1 - l' = (i' - l') + 1 := by omega
          rw [run, this, List.range'_succ]; simp
        have hb : Below (n - 1) (runs M ++ z) := by
          intro j hj
          have : j ∈ runs (M ++ [(i', l')]) := by
            simp only [runs, List.flatMap_append, List.flatMap_singleton, hz] at hj ⊢
            simp only [List.mem_append] at hj ⊢; tauto
          simp only [runs, List.mem_flatMap] at this
          obtain ⟨a, ha, hj⟩ := this
          have := (mem_run.1 hj).2; have := (L2 a ha).2; omega
        have := sx (runs M ++ z ++ y) (below_append.2 ⟨hb, by'.mono (by omega)⟩) (by
          refine (rL.append (.refl _)).trans (.of_eq ?_ ?_)
          · simp only [runs, List.flatMap_append, List.flatMap_singleton, hz]
            rw [value_append δ _ y, ← ey, value_cons δ l' (run m k)]
            simp only [value_append, mul_assoc]
          · simp only [runs, List.flatMap_append, List.flatMap_singleton, hz]
            simp at ly ⊢; omega)
        have l1 := rL.2
        simp only [runs, List.flatMap_append, List.flatMap_singleton, hz] at l1 this
        simp at ly l1 this
        omega
      · intro a ha
        rcases List.mem_append.1 ha with h | h
        · have := L2 a h; omega
        · simp at h; subst h; exact ⟨hk, by simp⟩
      · refine (r'.trans rx).trans ?_
        have := rL.append (.refl (n := n) (δ := δ) (run m k))
        simpa [runs] using this
    · obtain ⟨L, L1, L2⟩ := ih (by omega) w' (fun i hi => by
        have := b' i hi
        have : i ≠ m := fun e => hmem (e ▸ hi)
        omega) s'
      exact ⟨L, ⟨L1.1, fun a ha => by have := L1.2 a ha; omega⟩, r'.trans L2⟩

/-- Step 5. Every word is a power of `δ` times a product as in (c). -/
theorem exists_normal (w : List ℕ) (hw : Below (n - 1) w) :
    ∃ L, Normal (n - 1) L ∧ ∃ c : ℕ, value n δ w = δ ^ c • value n δ (runs L) := by
  classical
  have ex : ∃ l, ∃ v, Below (n - 1) v ∧ Red n δ w v ∧ v.length = l := ⟨_, w, hw, .refl w, rfl⟩
  obtain ⟨v, bv, rv, lv⟩ := Nat.find_spec ex
  obtain ⟨L, h1, h2⟩ := normal_of_shortest (n - 1) le_rfl v bv fun x bx rx => by
    rw [lv]; exact Nat.find_min' ex ⟨x, bx, rv.trans rx, rfl⟩
  exact ⟨L, h1, (rv.trans h2).1⟩

/-! ### Step 6: counting -/

/-- Two pairings are put behind each other, and the first one is enclosed by a pair. -/
def glue {i j m : ℕ} (h : i + j = m) (p : Pairing i) (q : Pairing j) : Pairing (m + 1) where
  f x := if x = 0 then 2 * i + 1 else if x = 2 * i + 1 then 0
    else if x < 2 * i + 1 then p (x - 1) + 1 else q (x - (2 * i + 2)) + (2 * i + 2)
  inv x := by
    have := p.inv; have := q.inv; have := p.lt (i := x - 1)
    grind
  moves x := by
    have := p.moves (x - 1); have := q.moves (x - (2 * i + 2)); have := p.lt (i := x - 1)
    grind
  noncrossing a b h1 h2 h3 := by
    have := p.lt (i := a - 1); have := p.lt (i := b - 1)
    have := p.noncrossing (a - 1) (b - 1)
    have := q.noncrossing (a - (2 * i + 2)) (b - (2 * i + 2))
    grind

lemma glue_inj {i j i' j' m : ℕ} (h : i + j = m) (h' : i' + j' = m) {p : Pairing i} {q : Pairing j}
    {p' : Pairing i'} {q' : Pairing j'} (e : glue h p q = glue h' p' q') :
    i = i' ∧ HEq p p' ∧ HEq q q' := by
  have e : ∀ x, glue h p q x = glue h' p' q' x := fun x => by rw [e]
  have e0 := e 0
  simp only [glue, ↓reduceIte] at e0
  obtain rfl : i = i' := by omega
  obtain rfl : j = j' := by omega
  refine ⟨rfl, heq_of_eq ?_, heq_of_eq ?_⟩
  · ext x
    by_cases hx : x < 2 * i
    · have := e (x + 1)
      simp only [glue] at this
      grind
    · have := p.moves x; have := p'.moves x; grind
  · ext x
    have := e (x + (2 * i + 2))
    simp only [glue] at this
    grind

/-- The recursion of the Catalan numbers gives enough pairings: `0` is paired with `2i+1`, and the
points between them and the points after them are paired separately. -/
lemma catalan_le (n : ℕ) : catalan n ≤ Nat.card (Pairing n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero =>
    rw [catalan_zero, Nat.one_le_iff_ne_zero]
    have : Nonempty (Pairing 0) := ⟨parallel 0⟩
    exact Nat.card_pos.ne'
  | succ m =>
    rw [catalan_succ]
    let F : (Σ i : Fin m.succ, Pairing i.val × Pairing (m - i.val)) → Pairing (m + 1) :=
      fun x => glue (by omega) x.2.1 x.2.2
    have hF : Function.Injective F := by
      rintro ⟨i, p, q⟩ ⟨i', p', q'⟩ e
      obtain ⟨a, b, c⟩ := glue_inj _ _ e
      obtain rfl := Fin.ext a
      exact congrArg _ (Prod.ext (eq_of_heq b) (eq_of_heq c))
    refine le_trans ?_ (Nat.card_le_card_of_injective F hF)
    rw [Nat.card_sigma]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Nat.card_prod]
    exact Nat.mul_le_mul (ih _ (by omega)) (ih _ (by omega))

open DyckStep

/-- The word in `U` and `D` of a list of pairs: before the end of the `j`-th run of `D` there are
`i_j` letters `U` and `k_j` letters `D`. The numbers `a`, `b` count the letters before. -/
def path (n : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List DyckStep
  | a, b, [] => List.replicate (n - a) U ++ List.replicate (n - b) D
  | a, b, x :: L => List.replicate (x.1 + 1 - a) U ++ (List.replicate (x.2 + 1 - b) D ++
      path n (x.1 + 1) (x.2 + 1) L)

/-- After `a` letters `U` and `b` letters `D` no beginning contains more `D` than `U`. -/
def Above (a b : ℕ) (w : List DyckStep) : Prop :=
  ∀ j, (w.take j).count D + b ≤ (w.take j).count U + a

lemma above_up {a b x : ℕ} {w : List DyckStep} (h : b ≤ a) (hw : Above (a + x) b w) :
    Above a b (List.replicate x U ++ w) := by
  induction x generalizing a with
  | zero => simpa using hw
  | succ x ih =>
    intro j
    cases j with
    | zero => simpa using h
    | succ j =>
      have := ih (a := a + 1) (by omega) (by rwa [add_assoc, add_comm 1]) j
      simp [List.replicate_succ] at this ⊢; omega

lemma above_down {a b y : ℕ} {w : List DyckStep} (h : b + y ≤ a) (hw : Above a (b + y) w) :
    Above a b (List.replicate y D ++ w) := by
  induction y generalizing b with
  | zero => simpa using hw
  | succ y ih =>
    intro j
    cases j with
    | zero => simp; omega
    | succ j =>
      have := ih (b := b + 1) (by omega) (by rwa [add_assoc, add_comm 1]) j
      simp [List.replicate_succ] at this ⊢; omega

/-- The conditions of (c) for the rest of a list. -/
def Rest (n a b : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2) ∧
    ∀ x ∈ L, x.2 ≤ x.1 ∧ x.1 < n - 1 ∧ a ≤ x.1 ∧ b ≤ x.2

lemma Rest.tail {a b : ℕ} {x : ℕ × ℕ} {L : List (ℕ × ℕ)} (h : Rest n a b (x :: L)) :
    Rest n (x.1 + 1) (x.2 + 1) L := by
  obtain ⟨h1, h2⟩ := h
  rw [List.pairwise_cons] at h1
  exact ⟨h1.2, fun y hy => by
    have := h2 y (by simp [hy]); have := h1.1 y hy; omega⟩

lemma path_spec {a b : ℕ} {L : List (ℕ × ℕ)} (hb : b ≤ a) (ha : a ≤ n) (h : Rest n a b L) :
    Above a b (path n a b L) ∧ (path n a b L).count U = n - a ∧
      (path n a b L).count D = n - b := by
  induction L generalizing a b with
  | nil =>
    refine ⟨above_up hb ?_, by simp [path, List.count_replicate], by
      simp [path, List.count_replicate]⟩
    have := above_down (a := a + (n - a)) (b := b) (y := n - b) (w := []) (by omega) (by
      intro j; simp; omega)
    simpa using this
  | cons x L ih =>
    have hx := h.2 x (by simp)
    obtain ⟨h1, h2, h3⟩ := ih (a := x.1 + 1) (b := x.2 + 1) (by omega) (by omega) h.tail
    refine ⟨above_up hb (above_down (by omega) ?_), ?_, ?_⟩
    · convert h1 using 1 <;> omega
    · simp [path, List.count_replicate, h2]; omega
    · simp [path, List.count_replicate, h3]; omega

lemma head_path {a b : ℕ} {L : List (ℕ × ℕ)} (ha : a < n) (h : Rest n a b L) :
    ∃ w, path n a b L = U :: w := by
  cases L with
  | nil =>
    obtain ⟨d, hd⟩ : ∃ d, n - a = d + 1 := ⟨n - a - 1, by omega⟩
    exact ⟨_, by rw [path, hd, List.replicate_succ]; rfl⟩
  | cons x L =>
    have hx := h.2 x (by simp)
    obtain ⟨d, hd⟩ : ∃ d, x.1 + 1 - a = d + 1 := ⟨x.1 - a, by omega⟩
    exact ⟨_, by rw [path, hd, List.replicate_succ]; rfl⟩

lemma block {s : DyckStep} {x y : ℕ} {v w : List DyckStep}
    (hv : ∀ u, v ≠ s :: u) (hw : ∀ u, w ≠ s :: u)
    (e : List.replicate x s ++ v = List.replicate y s ++ w) : x = y ∧ v = w := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => exact ⟨rfl, by simpa using e⟩
    | succ y => exact absurd (by simpa [List.replicate_succ] using e) (hv _)
  | succ x ih =>
    cases y with
    | zero => exact absurd (by simpa [List.replicate_succ] using e.symm) (hw _)
    | succ y =>
      obtain ⟨a, b⟩ := ih (y := y) (by simpa [List.replicate_succ] using e)
      exact ⟨by omega, b⟩

lemma path_inj {a b : ℕ} {L M : List (ℕ × ℕ)} (hn : 1 ≤ n) (ha : a < n) (hb : b ≤ a)
    (hL : Rest n a b L) (hM : Rest n a b M) (e : path n a b L = path n a b M) : L = M := by
  have down : ∀ {y : ℕ} {w : List DyckStep}, 0 < y →
      ∀ u, List.replicate y D ++ w ≠ U :: u := by
    intro y w hy u
    obtain ⟨d, rfl⟩ : ∃ d, y = d + 1 := ⟨y - 1, by omega⟩
    simp [List.replicate_succ]
  have up : ∀ {a b : ℕ} {L : List (ℕ × ℕ)}, a < n → Rest n a b L →
      ∀ u, path n a b L ≠ D :: u := by
    intro a b L ha h u
    obtain ⟨w, hw⟩ := head_path ha h
    simp [hw]
  induction L generalizing a b M with
  | nil =>
    cases M with
    | nil => rfl
    | cons x M =>
      have hx := hM.2 x (by simp)
      rw [path, path, ← List.append_nil (List.replicate (n - b) D)] at e
      obtain ⟨-, e⟩ := block (down (by omega)) (down (by omega)) e
      obtain ⟨-, e⟩ := block (by simp) (up (by omega) hM.tail) e
      obtain ⟨w, hw⟩ := head_path (by omega) hM.tail
      simp [hw] at e
  | cons x L ih =>
    have hx := hL.2 x (by simp)
    cases M with
    | nil =>
      rw [path, path, ← List.append_nil (List.replicate (n - b) D)] at e
      obtain ⟨-, e⟩ := block (down (by omega)) (down (by omega)) e
      obtain ⟨-, e⟩ := block (up (by omega) hL.tail) (by simp) e
      obtain ⟨w, hw⟩ := head_path (by omega) hL.tail
      simp [hw] at e
    | cons y M =>
      have hy := hM.2 y (by simp)
      rw [path, path] at e
      obtain ⟨e1, e⟩ := block (down (by omega)) (down (by omega)) e
      obtain ⟨e2, e⟩ := block (up (by omega) hL.tail) (up (by omega) hM.tail) e
      obtain rfl : x = y := Prod.ext (by omega) (by omega)
      rw [ih (by omega) (by omega) hL.tail hM.tail e]

/-- The index set of (c). -/
abbrev Index (n : ℕ) : Type := {L : List (ℕ × ℕ) // Normal (n - 1) L}

lemma Normal.rest {L : List (ℕ × ℕ)} (h : Normal (n - 1) L) : Rest n 0 0 L :=
  ⟨h.1, fun x hx => by have := h.2 x hx; omega⟩

/-- The Dyck word of an index. -/
def dyck (L : Index n) : {w : DyckWord // w.semilength = n} :=
  ⟨⟨path n 0 0 L, by
      obtain ⟨_, h, k⟩ := path_spec le_rfl (Nat.zero_le n) L.2.rest; rw [h, k], fun j => by
      simpa using (path_spec le_rfl (Nat.zero_le n) L.2.rest).1 j⟩,
    (path_spec le_rfl (Nat.zero_le n) L.2.rest).2.1⟩

lemma dyck_inj (hn : 1 ≤ n) : Function.Injective (dyck (n := n)) := fun L M e =>
  Subtype.ext (path_inj hn hn le_rfl L.2.rest M.2.rest
    (congrArg (fun w => w.val.toList) e))

lemma index_finite (hn : 1 ≤ n) : Finite (Index n) := .of_injective _ (dyck_inj hn)

/-- There are at most as many products in (c) as the Catalan number says. -/
lemma card_index_le (hn : 1 ≤ n) : Nat.card (Index n) ≤ catalan n := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ (dyck_inj hn)

variable (n δ)

/-- The linear map from the free module on the indices to `TL_n`. -/
noncomputable def fromIndex : (Index n →₀ R) →ₗ[R] TL n δ :=
  Finsupp.linearCombination R fun L => value n δ (runs L.val)

/-- The linear map `a ↦ a q₀`. -/
noncomputable def toPairing : TL n δ →ₗ[R] (Pairing n →₀ R) :=
  (LinearMap.applyₗ (Finsupp.single (parallel n) (1 : R))).comp (act n δ).toLinearMap

variable {n δ}

lemma toPairing_apply (a : TL n δ) :
    toPairing n δ a = act n δ a (Finsupp.single (parallel n) 1) := rfl

lemma toPairing_surjective : Function.Surjective (toPairing n δ) := by
  intro v
  change v ∈ reach n δ
  rw [← Finsupp.sum_single v]
  refine Submodule.sum_mem _ fun q _ => ?_
  have := Submodule.smul_mem _ (v q) (reach_single δ q)
  rwa [Finsupp.smul_single_one] at this

/-- The words span the algebra. -/
lemma span_value : Submodule.span R {a | ∃ w, Below (n - 1) w ∧ value n δ w = a} = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  induction a using tl_induction with
  | scalar r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], below_nil, rfl⟩)
  | gen i =>
    exact Submodule.subset_span ⟨[i.val], below_cons.2 ⟨i.2, below_nil⟩, value_single δ i.2⟩
  | add a b ha hb => exact add_mem ha hb
  | mul a b ha hb =>
    have := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ++ v, below_append.2 ⟨hu, hv⟩, value_append δ u v⟩

lemma fromIndex_surjective : Function.Surjective (fromIndex n δ) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_value, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨L, hL, c, e⟩ := exists_normal (δ := δ) w hw
  exact ⟨Finsupp.single ⟨L, hL⟩ (δ ^ c), by simp [fromIndex, e]⟩

/-- The two numbers are equal to the Catalan number. -/
lemma cards (hn : 1 ≤ n) :
    Nat.card (Index n) = catalan n ∧ Nat.card (Pairing n) = catalan n := by
  have := index_finite hn
  have := Fintype.ofFinite (Index n)
  have h : Nat.card (Pairing n) ≤ Nat.card (Index n) := by
    have := LinearMap.finrank_le_finrank_of_surjective (R := ℚ)
      (f := (toPairing n 0).comp (fromIndex n 0))
      (toPairing_surjective.comp fromIndex_surjective)
    simpa [Module.finrank_finsupp_self, Nat.card_eq_fintype_card] using this
  have := card_index_le hn
  have := catalan_le n
  omega

/-- Step 6. A surjective linear map from the free module on the pairings to itself is bijective, so
both maps are bijective. -/
lemma both_bijective (hn : 1 ≤ n) :
    Function.Bijective (fromIndex n δ) ∧ Function.Bijective (toPairing n δ) := by
  have := index_finite hn
  obtain ⟨e⟩ : Nonempty (Pairing n ≃ Index n) :=
    Finite.card_eq.1 ((cards hn).2.trans (cards hn).1.symm)
  let c : (Pairing n →₀ R) ≃ₗ[R] (Index n →₀ R) := Finsupp.domLCongr e
  let f : Module.End R (Pairing n →₀ R) :=
    ((toPairing n δ).comp (fromIndex n δ)).comp c.toLinearMap
  have hf : Function.Surjective f :=
    (toPairing_surjective.comp fromIndex_surjective).comp c.surjective
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  have inj : Function.Injective f := by
    have : g.comp f = LinearMap.id := (LinearMap.comp_eq_id_comm R _).1 hg
    exact Function.LeftInverse.injective (g := g) fun x => LinearMap.congr_fun this x
  have inj' : Function.Injective ((toPairing n δ).comp (fromIndex n δ)) := by
    intro x y h
    have := @inj (c.symm x) (c.symm y) (by simpa [f] using h)
    exact c.symm.injective this
  have b1 : Function.Bijective (fromIndex n δ) :=
    ⟨fun x y h => inj' (by simp [h]), fromIndex_surjective⟩
  refine ⟨b1, fun x y h => ?_, toPairing_surjective⟩
  obtain ⟨x, rfl⟩ := b1.2 x
  obtain ⟨y, rfl⟩ := b1.2 y
  rw [inj' h]

/-- `grp.braids.temperley-lieb.proof`. The indices are shifted by one: `E δ i` and `gen n δ i` are
`E_{i+1}` and `e_{i+1}` of the atom. -/
theorem temperleyLieb {R : Type*} [CommRing R] (δ : R) (n : ℕ) (hn : 1 ≤ n) :
    -- (a) the relations hold for all `E_i`, so there is a module over `TL_n`
    ((∀ (i : ℕ) (h : i + 1 < 2 * n), E δ i h * E δ i h = δ • E δ i h) ∧
      (∀ (i j : ℕ) (hi : i + 1 < 2 * n) (hj : j + 1 < 2 * n), i + 1 = j ∨ j + 1 = i →
        E δ i hi * E δ j hj * E δ i hi = E δ i hi) ∧
      (∀ (i j : ℕ) (hi : i + 1 < 2 * n) (hj : j + 1 < 2 * n), i + 2 ≤ j ∨ j + 2 ≤ i →
        E δ i hi * E δ j hj = E δ j hj * E δ i hi) ∧
      ∀ i : Fin (n - 1), act n δ (gen n δ i) = E δ i.val (by omega)) ∧
    -- (b) the action on the parallel pairing is bijective, and the rank is the Catalan number
    (Function.Bijective (fun a : TL n δ => act n δ a (Finsupp.single (parallel n) 1)) ∧
      Nat.card (Pairing n) = (2 * n).choose n / (n + 1) ∧ (n + 1) ∣ (2 * n).choose n ∧
      Nonempty (Module.Basis (Fin ((2 * n).choose n / (n + 1))) R (TL n δ))) ∧
    -- (c) the products of descending runs are a basis
    ∃ b : Module.Basis (Index n) R (TL n δ), ∀ L : Index n, b L = value n δ (runs L.val) := by
  have cat : catalan n = (2 * n).choose n / (n + 1) := catalan_eq_centralBinom_div n
  refine ⟨⟨E_sq δ, ?_, ?_, act_gen δ⟩, ⟨(both_bijective hn).2, (cards hn).2.trans cat,
    Nat.succ_dvd_centralBinom n, ?_⟩, ?_⟩
  · rintro i j hi hj (rfl | rfl)
    · exact E_near δ hj
    · exact E_near' δ hi
  · rintro i j hi hj (h | h)
    · exact E_far δ hi hj h
    · exact (E_far δ hj hi h).symm
  · have e : Pairing n ≃ Fin ((2 * n).choose n / (n + 1)) :=
      Finite.equivFinOfCardEq ((cards hn).2.trans cat)
    exact ⟨(Module.Basis.ofRepr
      (LinearEquiv.ofBijective (toPairing n δ) (both_bijective hn).2)).reindex e⟩
  · refine ⟨.ofRepr (LinearEquiv.ofBijective (fromIndex n δ) (both_bijective hn).1).symm,
      fun L => ?_⟩
    simp [fromIndex]

end Arche.Lessons.Braids.TemperleyLieb
