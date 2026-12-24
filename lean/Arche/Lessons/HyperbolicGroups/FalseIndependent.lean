import Arche.Lessons.HyperbolicGroups.Free
import Arche.Lessons.HyperbolicGroups.Invariant

/-! `grp.hyperbolic.false-independent`: independent elements of a hyperbolic group need not be a
basis of a free subgroup. -/

namespace Arche.Lessons.HyperbolicGroups.FalseIndependent

open Arche.Lessons.HyperbolicGroups

/-- The free group with the basis `a = of false`, `b = of true`. -/
abbrev F : Type := FreeGroup Bool

/-- The automorphism that exchanges `a` and `b`. -/
def sigma : F ≃* F := FreeGroup.freeGroupCongr Equiv.boolNot

lemma sigma_of (i : Bool) : sigma (FreeGroup.of i) = FreeGroup.of (!i) := by simp [sigma]

lemma sigma_sigma (x : F) : sigma (sigma x) = x := by
  have : (sigma.toMonoidHom.comp sigma.toMonoidHom) = MonoidHom.id F := by
    ext i
    simp [sigma_of]
  exact DFunLike.congr_fun this x

/-- `σ^ε`. -/
def power (e : Bool) (x : F) : F := if e then sigma x else x

lemma power_mul (e : Bool) (x y : F) : power e (x * y) = power e x * power e y := by
  cases e <;> simp [power]

lemma power_power (e d : Bool) (x : F) : power e (power d x) = power (e ^^ d) x := by
  cases e <;> cases d <;> simp [power, sigma_sigma]

/-- The pairs `(x, ε)`; the second component is taken modulo `2`. -/
@[ext] structure P where
  x : F
  e : Bool

instance : Mul P := ⟨fun p q => ⟨p.x * power p.e q.x, p.e ^^ q.e⟩⟩
instance : One P := ⟨⟨1, false⟩⟩
instance : Inv P := ⟨fun p => ⟨power p.e p.x⁻¹, p.e⟩⟩

lemma mul_def (p q : P) : p * q = ⟨p.x * power p.e q.x, p.e ^^ q.e⟩ := rfl
lemma one_def : (1 : P) = ⟨1, false⟩ := rfl
lemma inv_def (p : P) : p⁻¹ = ⟨power p.e p.x⁻¹, p.e⟩ := rfl

/-- This is a group. -/
instance : Group P := Group.ofLeftAxioms
  (fun p q r => by
    simp only [mul_def, power_mul, power_power, mul_assoc, Bool.xor_assoc])
  (fun p => by simp [mul_def, one_def, power])
  (fun p => by
    simp only [mul_def, inv_def, one_def, ← power_mul, inv_mul_cancel, Bool.xor_self]
    cases p.e <;> simp [power])

/-- `x ↦ (x, 0)`. -/
def inc : F →* P where
  toFun x := ⟨x, false⟩
  map_one' := rfl
  map_mul' x y := by simp [mul_def, power]

lemma inc_injective : Function.Injective inc := fun _ _ h => congrArg P.x h

/-- `t = (e, 1)`. -/
def t : P := ⟨1, true⟩

/-- The second component is a homomorphism. -/
def second : P →* Multiplicative (ZMod 2) where
  toFun p := Multiplicative.ofAdd (if p.e then 1 else 0)
  map_one' := rfl
  map_mul' p q := by
    rw [mul_def, ← ofAdd_add]
    cases p.e <;> cases q.e <;> rfl

lemma range_inc : inc.range = second.ker := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    obtain ⟨x, e⟩ := p
    cases e
    · exact ⟨x, rfl⟩
    · exact absurd h (by change ¬ (Multiplicative.ofAdd (1 : ZMod 2) = 1); decide)

/-- The subgroup `F` has the index `2`. -/
lemma index : inc.range.index = 2 := by
  rw [range_inc, Subgroup.index_ker, MonoidHom.range_eq_top.mpr, Subgroup.card_top]
  · simp
  · intro z
    by_cases h : z = 1
    · exact ⟨1, h.symm⟩
    · refine ⟨t, ?_⟩
      change Multiplicative.ofAdd (1 : ZMod 2) = z
      revert z
      decide

/-- Isomorphic groups are hyperbolic together. -/
lemma transfer {G H : Type} [Group G] [Group H] (f : G ≃* H) (h : HypGroup G) : HypGroup H := by
  obtain ⟨n, S, δ, h⟩ := h
  let T : Group.Generators H (Fin n) := ⟨f ∘ S.val, by
    rw [Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, S.closure_eq_top,
      Subgroup.map_top_of_surjective _ f.surjective]⟩
  have prod (w : List (Fin n × Bool)) : T.wordProd w = f (S.wordProd w) := by
    induction w with
    | nil => simp
    | cons a w ih =>
      obtain ⟨i, b⟩ := a
      rw [T.wordProd_cons, S.wordProd_cons, ih, map_mul]
      cases b <;> simp [T]
  have len (y : H) : S.wordLength (f.symm y) = T.wordLength y := by
    refine eq_of_forall_ge_iff fun m => ?_
    rw [S.wordLength_le_iff, T.wordLength_le_iff]
    simp only [prod, MulEquiv.eq_symm_apply]
  refine ⟨n, T, δ, h.of_dist (Y := WordSpace T) (fun y => f.symm y) fun x y => ?_⟩
  have hom (x y : H) : S.wordLength ((f.symm x)⁻¹ * f.symm y) = T.wordLength (x⁻¹ * y) := by
    rw [← len, map_mul, map_inv]
  exact congrArg (Nat.cast (R := ℝ)) (hom x y)

/-- The group is finitely generated, by `a`, `b` and `t`. -/
instance : Group.FG P := by
  let f : FreeGroup (Option Bool) →* P :=
    FreeGroup.lift fun i => i.elim t fun j => inc (FreeGroup.of j)
  have hf : f.comp (FreeGroup.map some) = inc := by
    ext1 i
    simp [f]
  refine Group.fg_of_surjective (f := f) fun p => ?_
  obtain ⟨x, e⟩ := p
  have hx : f (FreeGroup.map some x) = inc x := DFunLike.congr_fun hf x
  cases e
  · exact ⟨_, hx⟩
  · refine ⟨FreeGroup.map some x * FreeGroup.of none, ?_⟩
    rw [map_mul, hx]
    simp [f, inc, t, mul_def, power]

/-- The group is hyperbolic. -/
theorem hyperbolic : HypGroup P := by
  have : inc.range.FiniteIndex := ⟨by rw [index]; norm_num⟩
  exact (Invariant.finite_index inc.range).mp
    (transfer (MonoidHom.ofInjective inc_injective) (Free.hypGroup Bool))

/-- `a` and `b` in the free group. -/
def a : F := FreeGroup.of false
def b : F := FreeGroup.of true

/-- `g = a` and `h = at`. -/
def g : P := inc a
def h : P := inc a * t

lemma t_sq : t * t = 1 := by simp [mul_def, one_def, t, power]

lemma t_conj : t * inc a * t⁻¹ = inc b := by
  simp [mul_def, inv_def, inc, t, power, a, b, sigma_of]

/-- `h² = ab`. -/
lemma h_sq : h ^ 2 = inc (a * b) := by
  have e : h ^ 2 = inc a * (t * inc a * t⁻¹) * (t * t) := by rw [h, sq]; group
  rw [e, t_conj, t_sq, mul_one, map_mul]

/-- The homomorphism `F → ℤ²` with `a ↦ (1,0)` and `b ↦ (0,1)`. -/
def count : F →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i then (0, 1) else (1, 0))

lemma count_a : count a = Multiplicative.ofAdd (1, 0) := by simp [count, a]
lemma count_b : count b = Multiplicative.ofAdd (0, 1) := by simp [count, b]

lemma compare {i k : ℤ} (e : a ^ i = (a * b) ^ k) : i = 0 ∧ k = 0 := by
  have := congrArg count e
  rw [map_zpow, map_zpow, map_mul, count_a, count_b, ← ofAdd_add, ← ofAdd_zsmul,
    ← ofAdd_zsmul] at this
  have := Multiplicative.ofAdd.injective this
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul] at this
  omega

/-- `g^i = h^j` holds only for `i = j = 0`. -/
theorem independent {i j : ℤ} (e : g ^ i = h ^ j) : i = 0 ∧ j = 0 := by
  -- The second component shows that `j` is even.
  have par := congrArg second e
  have sg : second g = 1 := rfl
  have sh : second h = Multiplicative.ofAdd 1 := rfl
  rw [map_zpow, map_zpow, sg, sh, one_zpow, ← ofAdd_zsmul] at par
  have par : (0 : ZMod 2) = j • (1 : ZMod 2) := Multiplicative.ofAdd.injective par
  rw [zsmul_one, eq_comm, ZMod.intCast_eq_zero_iff_even] at par
  obtain ⟨k, rfl⟩ := par
  rw [← two_mul, zpow_mul, zpow_ofNat, h_sq, g, ← map_zpow, ← map_zpow] at e
  obtain ⟨h1, h2⟩ := compare (inc_injective e)
  omega

lemma g_infinite : ¬IsOfFinOrder g := by
  rw [isOfFinOrder_iff_zpow_eq_one]
  rintro ⟨n, hn, e⟩
  exact hn (independent (j := 0) (by rw [e, zpow_zero])).1

lemma h_infinite : ¬IsOfFinOrder h := by
  rw [isOfFinOrder_iff_zpow_eq_one]
  rintro ⟨n, hn, e⟩
  exact hn (independent (i := 0) (by rw [e, zpow_zero])).2

/-- `g⁻¹h = t` has the order `2`. -/
lemma quotient : g⁻¹ * h = t ∧ orderOf t = 2 := by
  refine ⟨by rw [g, h, inv_mul_cancel_left], ?_⟩
  refine orderOf_eq_prime (by rw [sq, t_sq]) fun e => ?_
  simpa [t, one_def] using congrArg P.e e

/-- The homomorphism from a free group with a basis of two elements to `u` and `v`. The two
elements are a basis of a free subgroup iff it is injective. -/
def onto {G : Type} [Group G] (u v : G) : FreeGroup Bool →* G :=
  FreeGroup.lift fun i => cond i v u

/-- `g` and `h` are not a basis of a free group. -/
theorem notBasis : ¬Function.Injective (onto g h) := by
  intro inj
  have e : onto g h (a⁻¹ * b * a⁻¹ * b) = 1 := by
    have : onto g h (a⁻¹ * b * a⁻¹ * b) = g⁻¹ * h * (g⁻¹ * h) := by
      simp [onto, a, b, mul_assoc]
    rw [this, quotient.1, t_sq]
  have := congrArg count (inj (e.trans (map_one _).symm))
  rw [map_mul, map_mul, map_mul, map_inv, count_a, count_b, map_one] at this
  have := congrArg Prod.fst (congrArg Multiplicative.toAdd this)
  simp at this

/-- The closing remark: `g` and `h²` are a basis, since `a` and `ab` are one. -/
theorem squareBasis : Function.Injective (onto g (h ^ 2)) := by
  let back : F →* F := FreeGroup.lift fun i => cond i (a⁻¹ * b) a
  have one : onto g (h ^ 2) = inc.comp (onto a (a * b)) := by
    ext1 i
    cases i <;> simp [onto, h_sq, g]
  have two : back.comp (onto a (a * b)) = MonoidHom.id F := by
    ext1 i
    cases i <;> simp [onto, back, a, b]
  rw [one]
  refine inc_injective.comp (Function.LeftInverse.injective (g := back) fun x => ?_)
  exact DFunLike.congr_fun two x

/-- grp.hyperbolic.false-independent.witness -/
theorem witness :
    (HypGroup P ∧ ¬IsOfFinOrder g ∧ ¬IsOfFinOrder h ∧
      (∀ i j : ℤ, g ^ i = h ^ j → i = 0 ∧ j = 0) ∧ (g⁻¹ * h) ^ 2 = 1 ∧ g⁻¹ * h ≠ 1 ∧
      ¬Function.Injective (onto g h) ∧ Function.Injective (onto g (h ^ 2))) ∧
    ¬∀ (G : Type) [Group G], HypGroup G → ∀ g h : G, ¬IsOfFinOrder g → ¬IsOfFinOrder h →
      (∀ i j : ℤ, g ^ i = h ^ j → i = 0 ∧ j = 0) → Function.Injective (onto g h) := by
  have ind := fun i j => independent (i := i) (j := j)
  refine ⟨⟨hyperbolic, g_infinite, h_infinite, ind, ?_, ?_, notBasis, squareBasis⟩,
    fun all => notBasis (all P hyperbolic g h g_infinite h_infinite ind)⟩
  · rw [quotient.1, sq, t_sq]
  · rw [quotient.1]
    intro e
    have := quotient.2
    rw [e, orderOf_one] at this
    omega

end Arche.Lessons.HyperbolicGroups.FalseIndependent

