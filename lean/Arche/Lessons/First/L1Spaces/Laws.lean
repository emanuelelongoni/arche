import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-!
# Vector spaces: the first consequences of the laws

Certificates for the proofs of the cluster `lin-spaces` that follow directly from the laws:
the rules about zero, spaces of functions, the test for subspaces, the change to a smaller field,
and additive maps over `ℚ` and `ℤ/p`. Each vector space that the prose constructs is built here
law by law. Mathlib's own instances for functions, submodules and restriction of scalars
are not used.
-/

namespace Arche.Lessons.First.L1Spaces.Laws

universe u v w x

/-! ## The two definitions of the prose -/

/-- A subspace, as in `lin.maps.vector-laws`: a subset that contains `0` and is closed under
addition and scaling. -/
def IsSubspace (K : Type u) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (S : Set V) : Prop :=
  (0 : V) ∈ S ∧ (∀ v ∈ S, ∀ w ∈ S, v + w ∈ S) ∧ ∀ (r : K), ∀ v ∈ S, r • v ∈ S

/-- A linear map, as in `lin.maps.linear`: it respects sums and multiples. -/
def IsLinear (K : Type u) {V : Type v} {Y : Type w} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] (T : V → Y) : Prop :=
  (∀ v w, T (v + w) = T v + T w) ∧ ∀ (r : K) (v : V), T (r • v) = r • T v

/-! ## `lin.spaces.zero-laws` -/

section ZeroLaws

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- The idea of the proof: a vector with `x + x = x` is zero. -/
theorem eq_zero_of_add_self {G : Type v} [AddCommGroup G] {x : G} (h : x + x = x) : x = 0 := by
  have h' : x + x - x = x - x := by rw [h]
  rwa [add_sub_cancel_right, sub_self] at h'

/-- Step 1, first half. -/
theorem zero_scalar (v : V) : (0 : K) • v = 0 := by
  apply eq_zero_of_add_self
  rw [← add_smul, add_zero]

/-- Step 1, second half. -/
theorem scalar_zero (r : K) : r • (0 : V) = 0 := by
  apply eq_zero_of_add_self
  rw [← smul_add, add_zero]

/-- Step 2, first half. -/
theorem neg_scalar (r : K) (v : V) : (-r) • v = -(r • v) := by
  have h : r • v + (-r) • v = 0 := by rw [← add_smul, add_neg_cancel, zero_scalar]
  exact (neg_eq_of_add_eq_zero_right h).symm

/-- Step 2, second half. -/
theorem scalar_neg (r : K) (v : V) : r • (-v) = -(r • v) := by
  have h : r • v + r • (-v) = 0 := by rw [← smul_add, add_neg_cancel, scalar_zero]
  exact (neg_eq_of_add_eq_zero_right h).symm

/-- Step 2, the special case `r = 1`. -/
theorem neg_one_scalar (v : V) : (-1 : K) • v = -v := by
  rw [neg_scalar, one_smul]

/-- Step 3. -/
theorem vector_zero {r : K} {v : V} (h : r • v = 0) (hr : r ≠ 0) : v = 0 := by
  calc v = (1 : K) • v := (one_smul K v).symm
    _ = (r⁻¹ * r) • v := by rw [inv_mul_cancel₀ hr]
    _ = r⁻¹ • (r • v) := mul_smul _ _ _
    _ = 0 := by rw [h, scalar_zero]

/-- Step 4, first half. -/
theorem cancel_scalar {r : K} {v w : V} (hr : r ≠ 0) (h : r • v = r • w) : v = w := by
  have h0 : r • (v - w) = 0 := by
    rw [sub_eq_add_neg, smul_add, scalar_neg, h, add_neg_cancel]
  exact sub_eq_zero.mp (vector_zero h0 hr)

/-- Step 4, second half. -/
theorem cancel_vector {r s : K} {v : V} (hv : v ≠ 0) (h : r • v = s • v) : r = s := by
  have h0 : (r - s) • v = 0 := by
    rw [sub_eq_add_neg, add_smul, neg_scalar, h, add_neg_cancel]
  by_contra hrs
  exact hv (vector_zero h0 (sub_ne_zero.mpr hrs))

/-- Certifies `lin.spaces.zero-laws.proof`: all rules (a) to (d). -/
theorem zero_laws (r s : K) (v w : V) :
    ((0 : K) • v = 0 ∧ r • (0 : V) = 0) ∧
    ((-r) • v = -(r • v) ∧ -(r • v) = r • (-v) ∧ (-1 : K) • v = -v) ∧
    (r • v = 0 → r = 0 ∨ v = 0) ∧
    (r • v = r • w → r ≠ 0 → v = w) ∧ (r • v = s • v → v ≠ 0 → r = s) := by
  refine ⟨⟨zero_scalar v, scalar_zero r⟩,
    ⟨neg_scalar r v, (scalar_neg r v).symm, neg_one_scalar v⟩, fun h => ?_,
    fun h hr => cancel_scalar hr h, fun h hv => cancel_vector hv h⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  · exact Or.inr (vector_zero h hr)

/-- The remark of the proof: with integers as scalars and the classes modulo `6` as vectors,
Step 3 fails. -/
theorem no_step_three_over_int :
    (2 : ℤ) • (3 : ZMod 6) = 0 ∧ (2 : ℤ) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 := by decide

end ZeroLaws

/-! ## `lin.spaces.functions` -/

section Functions

variable (K : Type u) (X : Type w) (V : Type v) [Field K] [AddCommGroup V] [Module K V]

/-- The set of all functions `X → V`, under a name for which Mathlib knows no operations. -/
def Fun (X : Type w) (V : Type v) : Type (max w v) := X → V

/-- Functions form a commutative group: every law is the law in `V` at one point. -/
@[reducible] def functionGroup : AddCommGroup (Fun X V) :=
  letI : Zero (Fun X V) := ⟨fun _ => 0⟩
  letI : Add (Fun X V) := ⟨fun f g x => f x + g x⟩
  letI : Neg (Fun X V) := ⟨fun f x => -f x⟩
  { add_assoc := fun f g h => funext fun x => add_assoc (f x) (g x) (h x)
    zero_add := fun f => funext fun x => zero_add (f x)
    add_zero := fun f => funext fun x => add_zero (f x)
    add_comm := fun f g => funext fun x => add_comm (f x) (g x)
    neg_add_cancel := fun f => funext fun x => neg_add_cancel (f x)
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- Functions form a vector space: every law is the law in `V` at one point. -/
@[reducible] def functionSpace : @Module K (Fun X V) _ (functionGroup X V).toAddCommMonoid :=
  letI := functionGroup X V
  { smul := fun r f x => r • f x
    one_smul := fun f => funext fun x => one_smul K (f x)
    mul_smul := fun r s f => funext fun x => mul_smul r s (f x)
    smul_zero := fun r => funext fun _ => scalar_zero r
    smul_add := fun r f g => funext fun x => smul_add r (f x) (g x)
    add_smul := fun r s f => funext fun x => add_smul r s (f x)
    zero_smul := fun f => funext fun x => zero_scalar (f x) }

/-- Certifies `lin.spaces.functions.proof`. There is a vector space structure on `X → V` whose
operations are those of the prose, and for it (a) the zero and the negatives are as described,
(b) the functions with finitely many nonzero values form a subspace, and (c) taking the value
at a point is linear. If `X` is empty, all functions are equal. -/
theorem functions :
    ∃ (A : AddCommGroup (X → V)) (M : @Module K (X → V) _ A.toAddCommMonoid),
      ((∀ f g x, A.add f g x = f x + g x) ∧ (∀ (r : K) f x, M.smul r f x = r • f x) ∧
        (∀ x, A.zero x = 0) ∧ ∀ f x, A.neg f x = -f x) ∧
      @IsSubspace K (X → V) _ A M {f | {x | f x ≠ 0}.Finite} ∧
      (∀ x : X, @IsLinear K (X → V) V _ A M _ _ fun f => f x) ∧
      (IsEmpty X → ∀ f g : X → V, f = g) := by
  refine ⟨functionGroup X V, functionSpace K X V,
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, ⟨?_, ?_, ?_⟩,
    fun x => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun h f g => funext fun x => h.elim x⟩
  · -- the zero function has no nonzero value
    have h : {x : X | (0 : V) ≠ 0} = ∅ := by ext; simp
    change {x : X | (0 : V) ≠ 0}.Finite
    rw [h]
    exact Set.finite_empty
  · -- the sum is zero outside `A ∪ B`
    intro f hf g hg
    refine (Set.Finite.union hf hg).subset fun x hx => ?_
    by_contra hn
    have hfx : f x = 0 := by by_contra h; exact hn (Or.inl h)
    have hgx : g x = 0 := by by_contra h; exact hn (Or.inr h)
    apply hx
    change f x + g x = 0
    rw [hfx, hgx, add_zero]
  · -- the multiple is zero outside `A`, because `r0 = 0`
    intro r f hf
    refine Set.Finite.subset hf fun x hx hfx => hx ?_
    change r • f x = 0
    rw [hfx, scalar_zero]

end Functions

/-! ## `lin.spaces.subspace-test` -/

section SubspaceTest

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Step 1: the test with one condition. -/
theorem subspace_iff (S : Set V) :
    IsSubspace K S ↔ S.Nonempty ∧ ∀ v ∈ S, ∀ w ∈ S, ∀ r : K, v + r • w ∈ S := by
  constructor
  · rintro ⟨h0, hadd, hsmul⟩
    exact ⟨⟨0, h0⟩, fun v hv w hw r => hadd v hv _ (hsmul r w hw)⟩
  · rintro ⟨⟨v, hv⟩, h⟩
    have h0 : (0 : V) ∈ S := by
      have h1 := h v hv v hv (-1)
      rwa [neg_one_scalar, add_neg_cancel] at h1
    refine ⟨h0, fun v hv w hw => ?_, fun r w hw => ?_⟩
    · have h1 := h v hv w hw 1
      rwa [one_smul] at h1
    · have h1 := h 0 h0 w hw r
      rwa [zero_add] at h1

/-- Step 2: a subspace is a vector space with the operations of `V`. -/
theorem subspace_space {S : Set V} (hS : IsSubspace K S) :
    ∃ (A : AddCommGroup S) (M : @Module K S _ A.toAddCommMonoid),
      (∀ v w : S, (A.add v w : V) = v + w) ∧ ∀ (r : K) (v : S), (M.smul r v : V) = r • (v : V) := by
  obtain ⟨h0, hadd, hsmul⟩ := hS
  have hneg : ∀ v ∈ S, -v ∈ S := fun v hv => by
    have h1 := hsmul (-1) v hv
    rwa [neg_one_scalar] at h1
  let iz : Zero S := ⟨⟨0, h0⟩⟩
  let ia : Add S := ⟨fun v w => ⟨v + w, hadd v v.2 w w.2⟩⟩
  let ineg : Neg S := ⟨fun v => ⟨-v, hneg v v.2⟩⟩
  let A : AddCommGroup S :=
    { add_assoc := fun u v w => Subtype.ext (add_assoc (u : V) v w)
      zero_add := fun v => Subtype.ext (zero_add (v : V))
      add_zero := fun v => Subtype.ext (add_zero (v : V))
      add_comm := fun v w => Subtype.ext (add_comm (v : V) w)
      neg_add_cancel := fun v => Subtype.ext (neg_add_cancel (v : V))
      nsmul := nsmulRec
      zsmul := zsmulRec }
  exact ⟨A,
    { smul := fun r v => ⟨r • (v : V), hsmul r v v.2⟩
      one_smul := fun v => Subtype.ext (one_smul K (v : V))
      mul_smul := fun r s v => Subtype.ext (mul_smul r s (v : V))
      smul_zero := fun r => Subtype.ext (scalar_zero r)
      smul_add := fun r v w => Subtype.ext (smul_add r (v : V) w)
      add_smul := fun r s v => Subtype.ext (add_smul r s (v : V))
      zero_smul := fun v => Subtype.ext (zero_scalar (v : V)) },
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Step 3: intersections, by the test of Step 1. -/
theorem subspace_inter {I : Type w} [Nonempty I] (S : I → Set V)
    (hS : ∀ i, IsSubspace K (S i)) : IsSubspace K (⋂ i, S i) := by
  rw [subspace_iff]
  refine ⟨⟨0, Set.mem_iInter.mpr fun i => (hS i).1⟩, fun v hv w hw r => ?_⟩
  refine Set.mem_iInter.mpr fun i => ?_
  exact ((subspace_iff (S i)).mp (hS i)).2 v (Set.mem_iInter.mp hv i) w (Set.mem_iInter.mp hw i) r

/-- Certifies `lin.spaces.subspace-test.proof`: (a) the test, (b) a subspace is a vector space
with the operations of `V`, (c) intersections of nonempty families. -/
theorem subspace_test (S : Set V) :
    (IsSubspace K S ↔ S.Nonempty ∧ ∀ v ∈ S, ∀ w ∈ S, ∀ r : K, v + r • w ∈ S) ∧
    (IsSubspace K S → ∃ (A : AddCommGroup S) (M : @Module K S _ A.toAddCommMonoid),
      (∀ v w : S, (A.add v w : V) = v + w) ∧
        ∀ (r : K) (v : S), (M.smul r v : V) = r • (v : V)) ∧
    (∀ (I : Type w) [Nonempty I] (F : I → Set V), (∀ i, IsSubspace K (F i)) →
      IsSubspace K (⋂ i, F i)) :=
  ⟨subspace_iff S, subspace_space, fun _ _ F hF => subspace_inter F hF⟩

end SubspaceTest

/-! ## `lin.spaces.larger-field` -/

section LargerField

variable {K : Type u} {L : Type v} [Field K] [Field L]

/-- Step 1: the scaling `r · w = φ(r) w` obeys the laws over the smaller field. -/
@[reducible] def scaleAlong (φ : K →+* L) (W : Type w) [AddCommGroup W] [Module L W] :
    Module K W where
  smul r w := φ r • w
  one_smul w := by
    change φ 1 • w = w
    rw [map_one, one_smul]
  mul_smul r s w := by
    change φ (r * s) • w = φ r • φ s • w
    rw [map_mul, mul_smul]
  add_smul r s w := by
    change φ (r + s) • w = φ r • w + φ s • w
    rw [map_add, add_smul]
  smul_add r v w := smul_add (φ r) v w
  smul_zero r := scalar_zero (φ r)
  zero_smul w := by
    change φ 0 • w = 0
    rw [map_zero, zero_scalar]

/-- Step 3, first half: the laws of the field `L` contain the laws of a space over `L`. -/
@[reducible] def fieldOverItself (L : Type v) [Field L] : Module L L where
  smul a b := a * b
  one_smul := one_mul
  mul_smul := mul_assoc
  add_smul := add_mul
  smul_add := mul_add
  smul_zero := mul_zero
  zero_smul := zero_mul

/-- Complex conjugation, written out. -/
def conj (z : ℂ) : ℂ := ⟨z.re, -z.im⟩

theorem conj_add (z w : ℂ) : conj (z + w) = conj z + conj w := by
  apply Complex.ext
  · rfl
  · simp only [conj, Complex.add_im]; ring

theorem conj_real_mul (r : ℝ) (z : ℂ) : conj ((r : ℂ) * z) = (r : ℂ) * conj z := by
  apply Complex.ext <;> simp [conj]

theorem conj_I_ne : conj (Complex.I * 1) ≠ Complex.I * conj 1 := by
  intro h
  have h' := congrArg Complex.im h
  norm_num [conj] at h'

/-- Certifies `lin.spaces.larger-field.proof`. (a) is the structure `scaleAlong φ W`, whose
scaling is `φ(r) w`. (b) Subspaces and linear maps over `L` are subspaces and linear maps over `K`;
for `ℝ ⊆ ℂ` both converses fail. (c) `L` is a space over `K` with the scaling `φ(r) x`; so `ℂ` is
one over `ℝ` and `ℝ` is one over `ℚ`. -/
theorem larger_field (φ : K →+* L) (W : Type w) (Y : Type x) [AddCommGroup W] [Module L W]
    [AddCommGroup Y] [Module L Y] :
    (∃ M : Module K W, ∀ (r : K) (w : W), M.smul r w = φ r • w) ∧
    ((∀ S : Set W, IsSubspace L S → @IsSubspace K W _ _ (scaleAlong φ W) S) ∧
      (∀ T : W → Y, IsLinear L T →
        @IsLinear K W Y _ _ (scaleAlong φ W) _ (scaleAlong φ Y) T)) ∧
    ((@IsSubspace ℝ ℂ _ _ (scaleAlong Complex.ofRealHom ℂ) (Set.range ((↑) : ℝ → ℂ)) ∧
        ¬ IsSubspace ℂ (Set.range ((↑) : ℝ → ℂ))) ∧
      (@IsLinear ℝ ℂ ℂ _ _ (scaleAlong Complex.ofRealHom ℂ) _ (scaleAlong Complex.ofRealHom ℂ)
          conj ∧ ¬ IsLinear ℂ conj)) ∧
    ((∃ M : Module K L, ∀ (r : K) (y : L), M.smul r y = φ r * y) ∧
      (∃ M : Module ℝ ℂ, ∀ (r : ℝ) (z : ℂ), M.smul r z = (r : ℂ) * z) ∧
      ∃ M : Module ℚ ℝ, ∀ (q : ℚ) (y : ℝ), M.smul q y = (q : ℝ) * y) := by
  refine ⟨⟨scaleAlong φ W, fun _ _ => rfl⟩,
    ⟨fun S hS => ⟨hS.1, hS.2.1, fun r v hv => hS.2.2 (φ r) v hv⟩,
      fun T hT => ⟨hT.1, fun r v => hT.2 (φ r) v⟩⟩, ⟨⟨⟨⟨0, Complex.ofReal_zero⟩, ?_, ?_⟩, ?_⟩,
      ⟨conj_add, conj_real_mul⟩, fun h => conj_I_ne (h.2 Complex.I 1)⟩,
    ⟨@scaleAlong K L _ _ φ L _ (fieldOverItself L), fun _ _ => rfl⟩,
    ⟨@scaleAlong ℝ ℂ _ _ Complex.ofRealHom ℂ _ (fieldOverItself ℂ), fun _ _ => rfl⟩,
    ⟨@scaleAlong ℚ ℝ _ _ (Rat.castHom ℝ) ℝ _ (fieldOverItself ℝ), fun _ _ => rfl⟩⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a + b, Complex.ofReal_add a b⟩
  · rintro r _ ⟨a, rfl⟩
    exact ⟨r * a, Complex.ofReal_mul r a⟩
  · -- `i · 1` is not real
    intro h
    obtain ⟨a, ha⟩ := h.2.2 Complex.I 1 ⟨1, Complex.ofReal_one⟩
    have h' := congrArg Complex.im ha
    norm_num at h'

end LargerField

/-! ## `lin.spaces.additive-over-prime-fields` -/

section Additive

/-- Step 1: an additive map respects the multiples by `m · 1` for every integer `m`. -/
theorem whole_multiples {K : Type u} {V : Type v} {Y : Type w} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup Y] [Module K Y] {T : V → Y} (hT : ∀ v w, T (v + w) = T v + T w)
    (m : ℤ) (v : V) : T ((m : K) • v) = (m : K) • T v := by
  have h0 : T 0 = 0 := eq_zero_of_add_self (by rw [← hT, add_zero])
  have hnat : ∀ n : ℕ, T ((n : K) • v) = (n : K) • T v := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, zero_scalar, zero_scalar, h0]
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, hT, ih, add_smul, one_smul]
  have hneg : ∀ w, T (-w) = -T w := fun w =>
    eq_neg_of_add_eq_zero_left (by rw [← hT, neg_add_cancel, h0])
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [Int.cast_natCast, hnat]
  · rw [Int.cast_neg, Int.cast_natCast, neg_scalar, neg_scalar, hneg, hnat]

/-- Certifies `lin.spaces.additive-over-prime-fields.proof`: over `ℤ/p` and over `ℚ` every map
that respects sums is linear. -/
theorem additive_over_prime_fields :
    (∀ (p : ℕ) [Fact p.Prime] (V : Type v) (Y : Type w) [AddCommGroup V] [Module (ZMod p) V]
      [AddCommGroup Y] [Module (ZMod p) Y] (T : V → Y), (∀ v w, T (v + w) = T v + T w) →
        IsLinear (ZMod p) T) ∧
    (∀ (V : Type v) (Y : Type w) [AddCommGroup V] [Module ℚ V]
      [AddCommGroup Y] [Module ℚ Y] (T : V → Y), (∀ v w, T (v + w) = T v + T w) →
        IsLinear ℚ T) := by
  refine ⟨?_, ?_⟩
  · -- Step 2: every scalar is `m · 1`
    intro p _ V Y _ _ _ _ T hT
    refine ⟨hT, fun r v => ?_⟩
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective r
    exact whole_multiples hT m v
  · -- Step 3: multiply by the denominator, and cancel it
    intro V Y _ _ _ _ T hT
    refine ⟨hT, fun r v => ?_⟩
    have hn : ((r.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have hnr : ((r.den : ℤ) : ℚ) * r = (r.num : ℚ) := by
      rw [Int.cast_natCast]; exact Rat.den_mul_eq_num r
    apply cancel_scalar hn
    calc ((r.den : ℤ) : ℚ) • T (r • v) = T (((r.den : ℤ) : ℚ) • r • v) :=
          (whole_multiples hT _ _).symm
      _ = T ((r.num : ℚ) • v) := by rw [← mul_smul, hnr]
      _ = (r.num : ℚ) • T v := whole_multiples hT _ _
      _ = ((r.den : ℤ) : ℚ) • r • T v := by rw [← mul_smul, hnr]

end Additive

end Arche.Lessons.First.L1Spaces.Laws
