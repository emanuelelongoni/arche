import Arche.Lessons.Actions.CauchyBySubset
import Arche.Lessons.PGroups.PCentre
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Finite groups whose elements are all alike

Certificate for `grp.self.all-alike.proof`.  The group `C_p^n` is written
`Multiplicative (Fin n → ZMod p)`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Self.AllAlike

open Module

/-- Condition (a): any two elements other than `e` are carried to each other. -/
def Alike (G : Type*) [Group G] : Prop :=
  ∀ x y : G, x ≠ 1 → y ≠ 1 → ∃ α : MulAut G, α x = y

/-! ### Linear algebra: what the proof takes from the existence of bases -/

/-- Two independent families with the same finite index set are the beginnings of two bases. All
bases have equally many elements, so a linear automorphism sends the first family to the second. -/
theorem carry {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [Finite ι] {v w : ι → V} (hv : LinearIndependent K v) (hw : LinearIndependent K w) :
    ∃ e : V ≃ₗ[K] V, ∀ i, e (v i) = w i := by
  let b := Basis.sumExtend hv
  let c := Basis.sumExtend hw
  have : Finite (ι ⊕ Basis.sumExtendIndex hv) := Module.Finite.finite_basis b
  have : Finite (ι ⊕ Basis.sumExtendIndex hw) := Module.Finite.finite_basis c
  have : Finite (Basis.sumExtendIndex hv) := Finite.of_injective _ (Sum.inr_injective (α := ι))
  have : Finite (Basis.sumExtendIndex hw) := Finite.of_injective _ (Sum.inr_injective (α := ι))
  have same := (finrank_eq_nat_card_basis b).symm.trans (finrank_eq_nat_card_basis c)
  rw [Nat.card_sum, Nat.card_sum] at same
  obtain ⟨σ⟩ := Finite.card_eq.mp (Nat.add_left_cancel same)
  refine ⟨b.equiv c ((Equiv.refl ι).sumCongr σ), fun i => ?_⟩
  have hb : b (Sum.inl i) = v i := by simp [b, Basis.sumExtend]; rfl
  have hc : c (Sum.inl i) = w i := by simp [c, Basis.sumExtend]; rfl
  rw [← hb, Basis.equiv_apply, ← hc]
  rfl

/-- A finite vector space has a basis of `n` elements, which gives coordinates. -/
theorem coordinates {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    ∃ n : ℕ, Nonempty (V ≃+ (Fin n → K)) :=
  ⟨finrank K V, ⟨(finBasis K V).equivFun.toAddEquiv⟩⟩

/-- An abelian group with `x ^ p = e` for all `x` is a vector space over the field with `p`
elements. If it is finite, a basis with `n` elements makes it `C_p^n`. -/
theorem elementary {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (comm : ∀ x y : G, x * y = y * x) (pow : ∀ x : G, x ^ p = 1) :
    ∃ n : ℕ, Nonempty (G ≃* Multiplicative (Fin n → ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  let : CommGroup G := { ‹Group G› with mul_comm := comm }
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule fun x => pow x.toMul
  have : Finite (Additive G) := ‹Finite G›
  obtain ⟨n, ⟨e⟩⟩ := coordinates (K := ZMod p) (V := Additive G)
  exact ⟨n, ⟨
    { toFun := fun x => Multiplicative.ofAdd (e (Additive.ofMul x))
      invFun := fun v => (e.symm v.toAdd).toMul
      left_inv := fun x => e.symm_apply_apply (Additive.ofMul x)
      right_inv := fun v => e.apply_symm_apply v.toAdd
      map_mul' := fun x y => e.map_add (Additive.ofMul x) (Additive.ofMul y) }⟩⟩

/-! ### The three steps -/

variable {G : Type*} [Group G] [Finite G]

/-- Step 1: all elements other than `e` have the same prime order `p`, and `|G|` is a power
of `p`. -/
theorem one_prime (h : Alike G) (nt : Nontrivial G) :
    ∃ p : ℕ, p.Prime ∧ (∀ x : G, x ≠ 1 → orderOf x = p) ∧ ∃ k, 0 < k ∧ Nat.card G = p ^ k := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := G)).ne'
  obtain ⟨a, ha, -⟩ := Arche.Lessons.Actions.CauchyBySubset.cauchy hp hd
  have a1 : a ≠ 1 := by
    rintro rfl
    exact hp.one_lt.ne (orderOf_one.symm.trans ha)
  have orders : ∀ x : G, x ≠ 1 → orderOf x = p := by
    intro x hx
    obtain ⟨α, rfl⟩ := h a x a1 hx
    rw [MulEquiv.orderOf_eq, ha]
  have only : ∀ {q : ℕ}, q.Prime → q ∣ Nat.card G → q = p := by
    intro q hq hqd
    obtain ⟨b, hb, -⟩ := Arche.Lessons.Actions.CauchyBySubset.cauchy hq hqd
    have b1 : b ≠ 1 := by
      rintro rfl
      exact hq.one_lt.ne (orderOf_one.symm.trans hb)
    exact hb.symm.trans (orders b b1)
  have power := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos (α := G)).ne' only
  refine ⟨p, hp, orders, _, Nat.pos_of_ne_zero fun k0 => ?_, power⟩
  rw [k0, pow_zero] at power
  exact (Finite.one_lt_card (α := G)).ne' power

/-- Step 2, first half: a central element other than `e` is carried to every other element, and
automorphisms preserve the centre. So `G` is abelian. -/
theorem abelian (h : Alike G) {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (card : Nat.card G = p ^ k) (x y : G) : x * y = y * x := by
  have : Fact p.Prime := ⟨hp⟩
  have large := (Arche.Lessons.PGroups.PCentre.centreFixed card hk).2.1
  have : Nontrivial (Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mp (hp.one_lt.trans_le large)
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center G)
  by_cases hx : x = 1
  · simp [hx]
  obtain ⟨α, rfl⟩ := h z x (fun e => hz (Subtype.ext e)) hx
  obtain ⟨y, rfl⟩ := α.surjective y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2 y]

omit [Finite G] in
/-- Step 3: in `C_p^n` any two vectors other than `0` are first vectors of bases. -/
theorem vectors {p n : ℕ} (hp : p.Prime) (e : G ≃* Multiplicative (Fin n → ZMod p)) :
    Alike G := by
  have : Fact p.Prime := ⟨hp⟩
  intro x y hx hy
  have ne : ∀ {g : G}, g ≠ 1 → (e g).toAdd ≠ 0 := fun hg h0 =>
    hg (e.map_eq_one_iff.mp (Multiplicative.toAdd.injective h0))
  obtain ⟨l, hl⟩ := carry (K := ZMod p) (ι := Unit)
    (v := fun _ => (e x).toAdd) (w := fun _ => (e y).toAdd)
    (LinearIndependent.of_subsingleton () (ne hx)) (LinearIndependent.of_subsingleton () (ne hy))
  refine ⟨(e.trans (AddEquiv.toMultiplicative l.toAddEquiv)).trans e.symm, ?_⟩
  exact e.symm_apply_eq.mpr (Multiplicative.toAdd.injective (hl ()))

/-- The theorem, for a finite group. -/
theorem alike_iff : Alike G ↔ (Subsingleton G ∨
    ∃ p n : ℕ, p.Prime ∧ 1 ≤ n ∧ Nonempty (G ≃* Multiplicative (Fin n → ZMod p))) := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial G with t | nt
    · exact Or.inl t
    obtain ⟨p, hp, orders, k, hk, card⟩ := one_prime h nt
    have pow : ∀ x : G, x ^ p = 1 := fun x => by
      by_cases hx : x = 1
      · simp [hx]
      · rw [← orders x hx, pow_orderOf_eq_one]
    obtain ⟨n, ⟨e⟩⟩ := elementary hp (abelian h hp hk card) pow
    refine Or.inr ⟨p, n, hp, Nat.one_le_iff_ne_zero.mpr ?_, ⟨e⟩⟩
    rintro rfl
    have : Subsingleton (Multiplicative (Fin 0 → ZMod p)) :=
      inferInstanceAs (Subsingleton (Fin 0 → ZMod p))
    exact not_subsingleton G e.injective.subsingleton
  · rintro (t | ⟨p, n, hp, -, ⟨e⟩⟩)
    · exact fun x _ hx => (hx (Subsingleton.elim x 1)).elim
    · exact vectors hp e

/-! ### The remarks: the rational numbers, and equal orders do not suffice -/

/-- The matrix of the remark. -/
def M (x y z : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, x, z; 0, 1, y; 0, 0, 1]

theorem M_mul (x y z x' y' z' : ZMod 3) :
    M x y z * M x' y' z' = M (x + x') (y + y') (z + z' + x * y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem M_zero : M 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M]

theorem M_inj {x y z x' y' z' : ZMod 3} (h : M x y z = M x' y' z') :
    x = x' ∧ y = y' ∧ z = z' :=
  ⟨congrFun (congrFun h 0) 1, congrFun (congrFun h 1) 2, congrFun (congrFun h 0) 2⟩

/-- `M x y z` as an invertible matrix. -/
def unit (x y z : ZMod 3) : (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ where
  val := M x y z
  inv := M (-x) (-y) (x * y - z)
  val_inv := by rw [M_mul, ← M_zero]; congr 1 <;> ring
  inv_val := by rw [M_mul, ← M_zero]; congr 1 <;> ring

/-- The group of the matrices of the remark. -/
def H : Subgroup (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ where
  carrier := {u | ∃ x y z, u = unit x y z}
  one_mem' := ⟨0, 0, 0, Units.ext M_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨x, y, z, rfl⟩ ⟨x', y', z', rfl⟩
    exact ⟨_, _, _, Units.ext (M_mul ..)⟩
  inv_mem' := by
    rintro _ ⟨x, y, z, rfl⟩
    exact ⟨_, _, _, Units.ext rfl⟩

/-- The elements of `H` are the triples `(x, y, z)`. -/
noncomputable def triples : (ZMod 3 × ZMod 3 × ZMod 3) ≃ H :=
  Equiv.ofBijective (fun t => ⟨unit t.1 t.2.1 t.2.2, _, _, _, rfl⟩) <| by
    constructor
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
      obtain ⟨rfl, rfl, rfl⟩ := M_inj (congrArg (fun u : H => u.1.1) h)
      rfl
    · rintro ⟨_, x, y, z, rfl⟩
      exact ⟨(x, y, z), rfl⟩

theorem H_card : Nat.card H = 27 := by
  rw [← Nat.card_congr triples]
  simp

theorem H_order (u : H) (hu : u ≠ 1) : orderOf u = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime ?_ hu
  obtain ⟨_, x, y, z, rfl⟩ := u
  refine Subtype.ext (Units.ext ?_)
  change M x y z ^ 3 = 1
  rw [pow_succ, pow_two, M_mul, M_mul, ← M_zero]
  have three : (3 : ZMod 3) = 0 := rfl
  congr 1
  · linear_combination x * three
  · linear_combination y * three
  · linear_combination (z + x * y) * three

/-- A central element other than `e` is not carried to an element outside the centre. -/
theorem H_apart : ∃ z g : H, z ≠ 1 ∧ g ≠ 1 ∧ z ∈ Subgroup.center H ∧ g ∉ Subgroup.center H ∧
    ∀ α : MulAut H, α z ≠ g := by
  let z : H := ⟨unit 0 0 1, _, _, _, rfl⟩
  let g : H := ⟨unit 1 0 0, _, _, _, rfl⟩
  have hz : z ∈ Subgroup.center H := by
    rw [Subgroup.mem_center_iff]
    rintro ⟨_, a, b, c, rfl⟩
    refine Subtype.ext (Units.ext ?_)
    change M a b c * M 0 0 1 = M 0 0 1 * M a b c
    rw [M_mul, M_mul]
    congr 1 <;> ring
  have hg : g ∉ Subgroup.center H := fun h => by
    have e := Subgroup.mem_center_iff.mp h ⟨unit 0 1 0, _, _, _, rfl⟩
    have e' : M 0 1 0 * M 1 0 0 = M 1 0 0 * M 0 1 0 := congrArg (fun u : H => u.1.1) e
    rw [M_mul, M_mul] at e'
    exact absurd (M_inj e').2.2 (by decide)
  refine ⟨z, g, fun h => ?_, fun h => hg (h ▸ one_mem _), hz, hg, fun α h => hg ?_⟩
  · have e : M 0 0 1 = M 0 0 0 := (congrArg (fun u : H => u.1.1) h).trans M_zero.symm
    exact absurd (M_inj e).2.2 (by decide)
  · rw [← h, Subgroup.mem_center_iff]
    intro x
    obtain ⟨x, rfl⟩ := α.surjective x
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]

/-- **`grp.self.all-alike.proof`.** For a finite group (a) and (b) are equivalent. Then the remark
of the statement on the rational numbers, and the remark of the proof: the group of 27 matrices has
only elements of order 3 beside `e`, is not abelian, and its centre tells elements apart. -/
theorem certificate :
    (∀ (G : Type*) [Group G] [Finite G],
      (∀ x y : G, x ≠ 1 → y ≠ 1 → ∃ α : MulAut G, α x = y) ↔ (Subsingleton G ∨
        ∃ p n : ℕ, p.Prime ∧ 1 ≤ n ∧ Nonempty (G ≃* Multiplicative (Fin n → ZMod p)))) ∧
    (∀ x y : ℚ, x ≠ 0 → y ≠ 0 → ∃ α : ℚ ≃+ ℚ, (∀ z, α z = y / x * z) ∧ α x = y) ∧
    (Nat.card H = 27 ∧ (∀ u : H, u ≠ 1 → orderOf u = 3) ∧ (¬ ∀ u v : H, u * v = v * u) ∧
      ∃ z g : H, z ≠ 1 ∧ g ≠ 1 ∧ z ∈ Subgroup.center H ∧ g ∉ Subgroup.center H ∧
        ∀ α : MulAut H, α z ≠ g) := by
  refine ⟨fun G _ _ => alike_iff, fun x y hx hy => ?_, H_card, H_order, fun h => ?_, H_apart⟩
  · have c0 := div_ne_zero hy hx
    exact ⟨{ Equiv.mulLeft₀ (y / x) c0 with map_add' := mul_add (y / x) }, fun z => rfl,
      div_mul_cancel₀ y hx⟩
  · obtain ⟨-, g, -, -, -, hg, -⟩ := H_apart
    exact hg (Subgroup.mem_center_iff.mpr fun u => h u g)

end Arche.Lessons.Next.N2Self.AllAlike
