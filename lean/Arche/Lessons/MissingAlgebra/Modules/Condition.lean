import Arche.Lessons.MissingAlgebra.Modules.Shared

/-! Ore's condition: the certificate of `ring.ore.condition.proof`. -/

namespace Arche.Lessons.MissingAlgebra.Modules.Condition
open Shared

universe u v w

/-- `D` is a division ring of left fractions of `R`, where `R` sits in `D` by `i`. -/
structure LeftFractions {R : Type u} [Ring R] (D : Type v) [DivisionRing D] (i : R →+* D) :
    Prop where
  inj : Function.Injective i
  frac : ∀ x : D, ∃ a b : R, a ≠ 0 ∧ x = (i a)⁻¹ * i b

variable {R : Type u} [Ring R]

/-- `Ra ∩ Rb ≠ 0` for all nonzero `a` and `b`. -/
def Ore (R : Type u) [Ring R] : Prop :=
  ∀ a b : R, a ≠ 0 → b ≠ 0 → Ideal.span {a} ⊓ Ideal.span {b} ≠ ⊥

/-- Any two nonzero left ideals meet. -/
def Meet (R : Type u) [Ring R] : Prop := ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥

lemma LeftFractions.ne {D : Type v} [DivisionRing D] {i : R →+* D} (h : LeftFractions D i)
    {a : R} (ha : a ≠ 0) : i a ≠ 0 := fun z => ha (h.inj (z.trans (map_zero i).symm))

/-- Step 1 in elements: `a b⁻¹ = c⁻¹ d` gives `c a = d b`, and this is not zero. -/
lemma common {D : Type v} [DivisionRing D] {i : R →+* D} (h : LeftFractions D i) (a : R) {b : R}
    (hb : b ≠ 0) : ∃ c d : R, c ≠ 0 ∧ c * a = d * b := by
  obtain ⟨c, d, hc, e⟩ := h.frac (i a * (i b)⁻¹)
  refine ⟨c, d, hc, h.inj ?_⟩
  rw [map_mul, map_mul]
  calc i c * i a = i c * (i a * (i b)⁻¹) * i b := by
        rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (h.ne hb), mul_one]
    _ = i d * i b := by rw [e, ← mul_assoc, mul_inv_cancel₀ (h.ne hc), one_mul]

/-- Step 1. The condition is necessary. -/
lemma necessary [NoZeroDivisors R] {D : Type v} [DivisionRing D] {i : R →+* D}
    (h : LeftFractions D i) : Ore R := by
  intro a b ha hb z
  obtain ⟨c, d, hc, e⟩ := common h a hb
  have : c * a ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
    ⟨Ideal.mem_span_singleton'.mpr ⟨c, rfl⟩, Ideal.mem_span_singleton'.mpr ⟨d, e.symm⟩⟩
  rw [z] at this
  exact mul_ne_zero hc ha this

/-- The condition on two left ideals follows from the one on two elements. -/
lemma meet_iff : Ore R ↔ Meet R := by
  constructor
  · intro h I J hI hJ z
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    refine h a b ha0 hb0 (eq_bot_iff.mpr (le_trans (inf_le_inf ?_ ?_) z.le))
    · exact (Ideal.span_singleton_le_iff_mem I).mpr ha
    · exact (Ideal.span_singleton_le_iff_mem J).mpr hb
  · intro h a b ha hb
    exact h _ _ (by simpa using ha) (by simpa using hb)

/-- The nonzero left ideals. -/
def NZ (R : Type u) [Ring R] : Set (Ideal R) := {I | I ≠ ⊥}

section Construction
variable [Nontrivial R] [NoZeroDivisors R] [m : Fact (Meet R)]

omit [Nontrivial R] in
/-- Step 2. A partial map is zero or injective: here, if one nonzero `x` goes to `0`, all `y`
do. -/
lemma zero_or {I : Ideal R} {f : R → R} (h : LinOn I f) {x : R} (hx : x ∈ I) (x0 : x ≠ 0)
    (fx : f x = 0) : ∀ y ∈ I, f y = 0 := by
  intro y hy
  by_cases y0 : y = 0
  · rw [y0, h.zero]
  obtain ⟨z, ⟨hz, hz'⟩, z0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (meet_iff.mpr m.out x y x0 y0)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hz'
  have s0 : s ≠ 0 := by rintro rfl; exact z0 (by rw [← hs, zero_mul])
  have : s * f y = 0 := by rw [← h.mul s y hy, hs, ← hr, h.mul r x hx, fx, mul_zero]
  exact (mul_eq_zero.mp this).resolve_left s0

omit [Nontrivial R] in
lemma inj_or {I : Ideal R} {f : R → R} (h : LinOn I f) :
    (∀ x ∈ I, f x = 0) ∨ Set.InjOn f I := by
  by_cases z : ∃ x ∈ I, x ≠ 0 ∧ f x = 0
  · obtain ⟨x, hx, x0, fx⟩ := z
    exact Or.inl (zero_or h hx x0 fx)
  · refine Or.inr fun x hx y hy e => ?_
    by_contra ne
    refine z ⟨x - y, I.sub_mem hx hy, sub_ne_zero.mpr ne, ?_⟩
    have := h.add (x - y) (I.sub_mem hx hy) y hy
    rw [sub_add_cancel, e] at this
    exact left_eq_add.mp (by rwa [add_comm] at this)

/-- The image `I f`. -/
def im {I : Ideal R} {f : R → R} (h : LinOn I f) : Ideal R where
  carrier := f '' I
  zero_mem' := ⟨0, I.zero_mem, h.zero⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I.add_mem hx hy, h.add x hx y hy⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, rfl⟩
    exact ⟨r * x, I.mul_mem_left r hx, h.mul r x hx⟩

/-- Step 3. Sums and products are defined on nonzero left ideals: `I ∩ J ≠ 0`, and the preimage
of `J` is `I` if `f = 0` and is not zero otherwise, since `I f` meets `J`. -/
instance large : Large (NZ R) where
  top := top_ne_bot
  inf I hI J hJ := m.out I J hI hJ
  pre I hI f h J hJ := by
    by_cases z : ∀ x ∈ I, f x = 0
    · intro e
      refine hI (eq_bot_iff.mpr fun x hx => ?_)
      rw [← e]
      exact ⟨hx, by rw [z x hx]; exact J.zero_mem⟩
    · push Not at z
      obtain ⟨x, hx, fx⟩ := z
      have : im h ≠ ⊥ := fun e => fx (by
        have : f x ∈ im h := ⟨x, hx, rfl⟩
        rwa [e] at this)
      obtain ⟨_, ⟨⟨y, hy, rfl⟩, hJy⟩, y0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (m.out _ _ this hJ)
      intro e
      have : y ∈ pre h J := ⟨hy, hJy⟩
      rw [e] at this
      exact y0 (by rw [(Submodule.mem_bot R).mp this, h.zero])

/-- Step 3. `r ↦ ϱ_r` embeds `R`. -/
lemma rho_inj : Function.Injective (rho (NZ R)) := by
  refine (injective_iff_map_eq_zero _).mpr fun r hr => ?_
  obtain ⟨E, hE, h⟩ := rho_zero hr
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  exact (mul_eq_zero.mp (h x hx)).resolve_left x0

/-- Step 4. The class of a partial map is zero or has a two-sided inverse: the inverse map
`I f → I`. -/
lemma invertible (q : Q (NZ R)) (hq : q ≠ 0) : ∃ p, q * p = 1 ∧ p * q = 1 := by
  obtain ⟨f, rfl⟩ := cl_surj q
  have inj : Set.InjOn f.map f.dom := (inj_or f.lin).resolve_left fun z =>
    hq (agree fun x hx _ => (z x hx).trans (mul_zero x).symm)
  have back (x) (hx : x ∈ f.dom) : Function.invFunOn f.map f.dom (f.map x) = x :=
    inj.leftInvOn_invFunOn hx
  let g : PMap (NZ R) :=
    { dom := im f.lin
      mem := by
        obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot f.mem
        intro e
        have : f.map x ∈ im f.lin := ⟨x, hx, rfl⟩
        rw [e] at this
        exact x0 (inj hx f.dom.zero_mem (((Submodule.mem_bot R).mp this).trans f.lin.zero.symm))
      map := Function.invFunOn f.map f.dom
      lin := by
        constructor
        · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [← f.lin.add x hx y hy, back _ (f.dom.add_mem hx hy), back x hx, back y hy]
        · rintro r _ ⟨x, hx, rfl⟩
          rw [← f.lin.mul r x hx, back _ (f.dom.mul_mem_left r hx), back x hx] }
  refine ⟨cl g, agree fun x hx _ => ?_, agree fun y hy _ => ?_⟩
  · exact (back x hx.1).trans (mul_one x).symm
  · obtain ⟨⟨x, hx, rfl⟩, _⟩ := hy
    change f.map (Function.invFunOn f.map f.dom (f.map x)) = f.map x * 1
    rw [back x hx, mul_one]

open Classical in
/-- Step 4. `D` is a division ring. -/
noncomputable instance : DivisionRing (Q (NZ R)) where
  exists_pair_ne := ⟨0, 1, fun e => zero_ne_one (α := R) (rho_inj (by simpa using e))⟩
  inv q := if h : q = 0 then 0 else (invertible q h).choose
  mul_inv_cancel q h := by
    change q * (if h : q = 0 then 0 else (invertible q h).choose) = 1
    rw [dite_eq_right h]; exact (invertible q h).choose_spec.1
  inv_zero := dite_eq_left rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Step 5. Every class is a left fraction: `ϱ_a f = ϱ_b` for `0 ≠ a ∈ I` and `b = a f`. -/
lemma fractions : LeftFractions (Q (NZ R)) (rho (NZ R)) where
  inj := rho_inj
  frac q := by
    obtain ⟨f, rfl⟩ := cl_surj q
    obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot f.mem
    refine ⟨a, f.map a, a0, ?_⟩
    have ne : rho (NZ R) a ≠ 0 := fun z => a0 (rho_inj (z.trans (map_zero _).symm))
    rw [← rho_mul f ha, ← mul_assoc, inv_mul_cancel₀ ne, one_mul]

end Construction

section Uniqueness
variable [NoZeroDivisors R] {D : Type v} [DivisionRing D] {i : R →+* D}
  {D' : Type w} [DivisionRing D'] {i' : R →+* D'}

omit [NoZeroDivisors R] in
/-- `a⁻¹ b = (r a)⁻¹ (r b)`. -/
lemma expand (h : LeftFractions D i) {r a : R} (b : R) (n : r * a ≠ 0) :
    (i a)⁻¹ * i b = (i (r * a))⁻¹ * i (r * b) := by
  have hr : r ≠ 0 := by rintro rfl; exact n (zero_mul a)
  have ha : a ≠ 0 := by rintro rfl; exact n (mul_zero r)
  rw [map_mul, map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (i r)⁻¹, inv_mul_cancel₀ (h.ne hr),
    one_mul]

/-- Step 6. Equality of fractions is a condition that speaks only of `R`. -/
lemma eq_iff (h : LeftFractions D i) {a b c d : R} (ha : a ≠ 0) (hc : c ≠ 0) :
    (i a)⁻¹ * i b = (i c)⁻¹ * i d ↔ ∃ r s, r * a = s * c ∧ r * a ≠ 0 ∧ r * b = s * d := by
  constructor
  · intro e
    obtain ⟨r, s, hr, rs⟩ := common h a hc
    have n : r * a ≠ 0 := mul_ne_zero hr ha
    refine ⟨r, s, rs, n, h.inj ?_⟩
    rw [expand h b n, expand h d (rs ▸ n), ← rs] at e
    exact mul_left_cancel₀ (inv_ne_zero (h.ne n)) e
  · rintro ⟨r, s, rs, n, e⟩
    rw [expand h b n, expand h d (rs ▸ n), ← rs, e]

/-- The map `a⁻¹ b ↦ a⁻¹ b`. -/
noncomputable def carry (h : LeftFractions D i) (i' : R →+* D') (x : D) : D' :=
  (i' (h.frac x).choose)⁻¹ * i' (h.frac x).choose_spec.choose

lemma carry_eq (h : LeftFractions D i) (h' : LeftFractions D' i') {a : R} (b : R) (ha : a ≠ 0) :
    carry h i' ((i a)⁻¹ * i b) = (i' a)⁻¹ * i' b := by
  obtain ⟨n, e⟩ := (h.frac ((i a)⁻¹ * i b)).choose_spec.choose_spec
  exact (eq_iff h' n ha).mpr ((eq_iff h n ha).mp e.symm)

lemma carry_carry (h : LeftFractions D i) (h' : LeftFractions D' i') (x : D) :
    carry h' i (carry h i' x) = x := by
  obtain ⟨a, b, ha, rfl⟩ := h.frac x
  rw [carry_eq h h' b ha, carry_eq h' h b ha]

/-- After passing to a common denominator, sums are preserved. -/
lemma carry_add (h : LeftFractions D i) (h' : LeftFractions D' i') (x y : D) :
    carry h i' (x + y) = carry h i' x + carry h i' y := by
  obtain ⟨a, b, ha, rfl⟩ := h.frac x
  obtain ⟨c, d, hc, rfl⟩ := h.frac y
  obtain ⟨r, s, hr, rs⟩ := common h a hc
  have n : r * a ≠ 0 := mul_ne_zero hr ha
  rw [expand h b n, expand h d (rs ▸ n), ← rs, ← mul_add, ← map_add, carry_eq h h' _ n,
    carry_eq h h' _ n, carry_eq h h' _ n, map_add, mul_add]

omit [NoZeroDivisors R] in
/-- With `c b = d a'` one has `a⁻¹ b · a'⁻¹ b' = (c a)⁻¹ d b'`. -/
lemma mul_frac (h : LeftFractions D i) {a b a' b' c d : R} (n : c * a ≠ 0) (ha' : a' ≠ 0)
    (e : c * b = d * a') :
    (i a)⁻¹ * i b * ((i a')⁻¹ * i b') = (i (c * a))⁻¹ * i (d * b') := by
  rw [expand h b n, e, map_mul i d a', map_mul i d b', mul_assoc, mul_assoc,
    ← mul_assoc (i a'), mul_inv_cancel₀ (h.ne ha'), one_mul]

lemma carry_mul (h : LeftFractions D i) (h' : LeftFractions D' i') (x y : D) :
    carry h i' (x * y) = carry h i' x * carry h i' y := by
  obtain ⟨a, b, ha, rfl⟩ := h.frac x
  obtain ⟨a', b', ha', rfl⟩ := h.frac y
  obtain ⟨c, d, hc, e⟩ := common h b ha'
  have n : c * a ≠ 0 := mul_ne_zero hc ha
  rw [mul_frac h n ha' e, carry_eq h h' _ n, carry_eq h h' _ ha, carry_eq h h' _ ha',
    mul_frac h' n ha' e]

/-- Step 6. There is exactly one isomorphism that is the identity on `R`. -/
lemma unique [Nontrivial R] (h : LeftFractions D i) (h' : LeftFractions D' i') :
    ∃! e : D ≃+* D', ∀ r, e (i r) = i' r := by
  refine ⟨{ toFun := carry h i', invFun := carry h' i, left_inv := carry_carry h h',
            right_inv := carry_carry h' h, map_add' := carry_add h h',
            map_mul' := carry_mul h h' }, fun r => ?_, fun e he => ?_⟩
  · change carry h i' (i r) = i' r
    simpa using carry_eq h h' r one_ne_zero
  · ext x
    obtain ⟨a, b, ha, rfl⟩ := h.frac x
    refine Eq.trans ?_ (carry_eq h h' b ha).symm
    rw [map_mul, map_inv₀, he, he]

end Uniqueness

/-- ring.ore.condition.proof. A ring without zero divisors has a division ring of left fractions
exactly if `Ra ∩ Rb ≠ 0` for all nonzero `a`, `b`, equivalently if any two nonzero left ideals
meet; and it is unique up to exactly one isomorphism over `R`. The condition holds in every
commutative domain. -/
theorem condition (R : Type u) [Ring R] [Nontrivial R] [NoZeroDivisors R] :
    ((∃ (D : Type u) (_ : DivisionRing D) (i : R →+* D), LeftFractions D i) ↔ Ore R) ∧
    (Ore R ↔ Meet R) ∧
    (∀ (D : Type v) (D' : Type w) [DivisionRing D] [DivisionRing D'] (i : R →+* D)
      (i' : R →+* D'), LeftFractions D i → LeftFractions D' i' →
        ∃! e : D ≃+* D', ∀ r, e (i r) = i' r) ∧
    ((∀ a b : R, a * b = b * a) → Ore R) := by
  refine ⟨⟨fun ⟨D, _, i, h⟩ => necessary h, fun h => ?_⟩, meet_iff, fun D D' _ _ i i' h h' =>
    unique h h', fun comm a b ha hb z => ?_⟩
  · have : Fact (Meet R) := ⟨meet_iff.mp h⟩
    exact ⟨Q (NZ R), inferInstance, rho (NZ R), fractions⟩
  · have : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨Ideal.mem_span_singleton'.mpr ⟨b, comm b a⟩, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩
    rw [z] at this
    exact mul_ne_zero ha hb this

end Arche.Lessons.MissingAlgebra.Modules.Condition
