import Arche.Lessons.PGroups.FrattiniOfSubgroupsAndQuotients
import Arche.Lessons.Nilpotent.FrattiniOfNormalSubgroups
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight
import Arche.Lessons.PGroups.HammingCodes
import Mathlib

/-!
Witnesses of false claims about `p`-groups.
-/

namespace Arche.Lessons.Sol.L5.C19

open Subgroup
open scoped commutatorElement

/-! ### The Heisenberg group -/

/-- Triples with `(a,b,c)(a',b',c') = (a+a', b+b', c+c'+ab')`. -/
@[ext] structure Heis (R : Type) where
  a : R
  b : R
  c : R

namespace Heis
variable {R : Type} [CommRing R]

instance : Mul (Heis R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One (Heis R) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis R) := ⟨fun x => ⟨-x.a, -x.b, x.a * x.b - x.c⟩⟩

@[simp] theorem mul_a (x y : Heis R) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : Heis R) : (x * y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : Heis R) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] theorem one_a : (1 : Heis R).a = 0 := rfl
@[simp] theorem one_b : (1 : Heis R).b = 0 := rfl
@[simp] theorem one_c : (1 : Heis R).c = 0 := rfl
@[simp] theorem inv_a (x : Heis R) : x⁻¹.a = -x.a := rfl
@[simp] theorem inv_b (x : Heis R) : x⁻¹.b = -x.b := rfl
@[simp] theorem inv_c (x : Heis R) : x⁻¹.c = x.a * x.b - x.c := rfl

instance : Group (Heis R) :=
  Group.ofLeftAxioms
    (fun x y z => by ext <;> simp <;> ring)
    (fun x => by ext <;> simp)
    (fun x => by ext <;> simp)

theorem pow_eq (x : Heis R) (n : ℕ) :
    x ^ n = ⟨n * x.a, n * x.b, n * x.c + (n.choose 2 : ℕ) * (x.a * x.b)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp; ring
    · simp; ring
    · simp [Nat.choose_succ_succ' n 1]; ring

theorem comm_eq (x y : Heis R) : ⁅x, y⁆ = ⟨0, 0, x.a * y.b - y.a * x.b⟩ := by
  rw [commutatorElement_def]
  ext <;> simp <;> ring

def equivProd : Heis R ≃ R × R × R where
  toFun x := (x.a, x.b, x.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [DecidableEq R] : DecidableEq (Heis R) := equivProd.decidableEq
instance [Fintype R] : Fintype (Heis R) := Fintype.ofEquiv _ equivProd.symm

theorem card (n : ℕ) [NeZero n] : Nat.card (Heis (ZMod n)) = n ^ 3 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring

/-- The matrix with rows `(1,a,c)`, `(0,1,b)`, `(0,0,1)`. -/
def toMat : Heis R →* Matrix (Fin 3) (Fin 3) R where
  toFun x := !![1, x.a, x.c; 0, 1, x.b; 0, 0, 1]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem toMat_injective : Function.Injective (toMat (R := R)) := by
  intro x y h
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 2
  have h3 := congrFun (congrFun h 0) 2
  simp [toMat] at h1 h2 h3
  exact Heis.ext h1 h2 h3

/-- The image of `toMat` is the set of all unitriangular `3 × 3` matrices. -/
theorem range_toMat : Set.range (toMat (R := R)) =
    {M | (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0} := by
  ext M
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · fin_cases i <;> simp [toMat]
    · fin_cases i <;> fin_cases j <;> simp [toMat] at h ⊢
  · rintro ⟨hd, hl⟩
    refine ⟨⟨M 0 1, M 1 2, M 0 2⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat, hd, hl]

theorem noncomm [Nontrivial R] :
    (⟨1,0,0⟩ : Heis R) * ⟨0,1,0⟩ = ⟨1,1,1⟩ ∧ (⟨0,1,0⟩ : Heis R) * ⟨1,0,0⟩ = ⟨1,1,0⟩ ∧
    (⟨1,0,0⟩ : Heis R) * ⟨0,1,0⟩ ≠ ⟨0,1,0⟩ * ⟨1,0,0⟩ := by
  have h1 : (⟨1,0,0⟩ : Heis R) * ⟨0,1,0⟩ = ⟨1,1,1⟩ := by ext <;> simp
  have h2 : (⟨0,1,0⟩ : Heis R) * ⟨1,0,0⟩ = ⟨1,1,0⟩ := by ext <;> simp
  refine ⟨h1, h2, fun h => ?_⟩
  rw [h1, h2] at h
  exact one_ne_zero (congrArg Heis.c h)

theorem pow_prime_odd (p : ℕ) (hp : p.Prime) (odd : Odd p) (x : Heis (ZMod p)) : x ^ p = 1 := by
  have h : ((p.choose 2 : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    have : 2 < p := by
      rcases hp.two_le.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd odd (by decide)
    exact hp.dvd_choose_self (by decide) this
  rw [pow_eq]
  ext <;> simp [h]

end Heis

/-! ### Exponent `p` -/

/-- A group of exponent `p` and order below `27` is abelian. -/
theorem exponent_small {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (h : ∀ x : G, x ^ p = 1) :
    IsPGroup p G ∧ ((¬ ∀ x y : G, x * y = y * x) → p ≠ 2 ∧ p ^ 3 ≤ Nat.card G ∧
      27 ≤ Nat.card G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hG : IsPGroup p G := fun x => ⟨1, by rw [pow_one]; exact h x⟩
  refine ⟨hG, fun nc => ?_⟩
  have p2 : p ≠ 2 := by
    rintro rfl
    apply nc
    intro x y
    have inv (z : G) : z⁻¹ = z := inv_eq_of_mul_eq_one_left (by rw [← sq, h])
    rw [← inv (x * y), mul_inv_rev, inv, inv]
  have p3 : 3 ≤ p := by
    have := hp.two_le; omega
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hG
  have k3 : 3 ≤ k := by
    by_contra hk3
    apply nc
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [pow_zero] at hk
      have := (Nat.card_eq_one_iff_unique.1 hk).1
      intro x y; exact Subsingleton.elim _ _
    · rw [pow_one] at hk
      have := isCyclic_of_prime_card hk
      let := IsCyclic.commGroup (α := G)
      exact fun x y => mul_comm x y
    · let := IsPGroup.commGroupOfCardEqPrimeSq hk
      exact fun x y => mul_comm x y
  have le : p ^ 3 ≤ Nat.card G := hk ▸ Nat.pow_le_pow_right hp.pos k3
  exact ⟨p2, le, le_trans (Nat.pow_le_pow_left p3 3) le⟩

/-- `grp.pgroups.false-exponent-p-abelian.witness`. -/
theorem exponent_p_abelian :
    (∀ x y : Heis (ZMod 3), Heis.toMat (x * y) = Heis.toMat x * Heis.toMat y) ∧
    Function.Injective (Heis.toMat (R := ZMod 3)) ∧
    Nat.card (Heis (ZMod 3)) = 27 ∧
    (∀ x : Heis (ZMod 3), x ^ 2 = ⟨2 * x.a, 2 * x.b, 2 * x.c + x.a * x.b⟩ ∧ x ^ 3 = 1) ∧
    (⟨1,0,0⟩ : Heis (ZMod 3)) * ⟨0,1,0⟩ = ⟨1,1,1⟩ ∧
    (⟨0,1,0⟩ : Heis (ZMod 3)) * ⟨1,0,0⟩ = ⟨1,1,0⟩ ∧
    (¬ ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G], (∀ x : G, x ^ p = 1) →
      ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → (∀ x : G, x ^ p = 1) →
      IsPGroup p G ∧ ((¬ ∀ x y : G, x * y = y * x) → p ≠ 2 ∧ p ^ 3 ≤ Nat.card G ∧
        27 ≤ Nat.card G)) ∧
    (∀ p : ℕ, p.Prime → Odd p → (∀ x : Heis (ZMod p), x ^ p = 1) ∧
      Nat.card (Heis (ZMod p)) = p ^ 3 ∧ ¬ ∀ x y : Heis (ZMod p), x * y = y * x) ∧
    (∀ (G : Type*) [Group G], (∀ x : G, x ^ 2 = 1) → ∀ x y : G,
      x * y = (x * y)⁻¹ ∧ (x * y)⁻¹ = y⁻¹ * x⁻¹ ∧ y⁻¹ * x⁻¹ = y * x) ∧
    (∀ x : Heis (ZMod 3), x⁻¹ = x ^ 2 ∧ (x ≠ 1 → x⁻¹ ≠ x)) ∧
    (⟨1,1,0⟩ : Heis (ZMod 2)) ^ 2 = ⟨0,0,1⟩ ∧ (⟨0,0,1⟩ : Heis (ZMod 2)) ≠ 1 := by
  have h3 : ∀ x : Heis (ZMod 3), x ^ 3 = 1 := Heis.pow_prime_odd 3 Nat.prime_three (by decide)
  refine ⟨map_mul _, Heis.toMat_injective, Heis.card 3, fun x => ⟨?_, h3 x⟩,
    (Heis.noncomm).1, (Heis.noncomm).2.1, ?_, fun G _ _ p hp h => exponent_small p hp h, ?_, ?_, ?_,
    by decide, by decide⟩
  · rw [Heis.pow_eq]; ext <;> simp
  · intro h
    exact (Heis.noncomm (R := ZMod 3)).2.2 (h 3 Nat.prime_three (Heis (ZMod 3)) h3 _ _)
  · intro p hp odd
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨Heis.pow_prime_odd p hp odd, Heis.card p, fun h => (Heis.noncomm (R := ZMod p)).2.2 (h _ _)⟩
  · intro G _ h x y
    have inv (z : G) : z⁻¹ = z := inv_eq_of_mul_eq_one_left (by rw [← sq, h])
    exact ⟨(inv _).symm, mul_inv_rev _ _, by rw [inv, inv]⟩
  · intro x
    have e : x⁻¹ = x ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact h3 x)
    refine ⟨e, fun ne h => ne ?_⟩
    rw [e, sq] at h
    exact mul_left_cancel (h.trans (mul_one x).symm)

/-! ### `Φ` is not generated by `p`-th powers -/

def zc : Subgroup (Heis (ZMod 3)) where
  carrier := {x | x.a = 0 ∧ x.b = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' h k := ⟨by simp [h.1, k.1], by simp [h.2, k.2]⟩
  inv_mem' h := ⟨by simp [h.1], by simp [h.2]⟩

theorem mem_zc (x : Heis (ZMod 3)) : x ∈ zc ↔ x.a = 0 ∧ x.b = 0 := Iff.rfl

/-- `grp.pgroups.false-frattini-is-p-th-powers.witness`. -/
theorem frattini_is_pth_powers :
    Nat.card (Heis (ZMod 3)) = 27 ∧ IsPGroup 3 (Heis (ZMod 3)) ∧
    (∀ x : Heis (ZMod 3), x ^ 2 = ⟨2 * x.a, 2 * x.b, 2 * x.c + x.a * x.b⟩ ∧
      x ^ 3 = ⟨3 * x.a, 3 * x.b, 3 * x.c + 3 * (x.a * x.b)⟩ ∧ x ^ 3 = 1) ∧
    closure (Set.range fun x : Heis (ZMod 3) => x ^ 3) = ⊥ ∧
    (¬ ∀ x y : Heis (ZMod 3), x * y = y * x) ∧
    frattini (Heis (ZMod 3)) = commutator (Heis (ZMod 3)) ∧
    commutator (Heis (ZMod 3)) = center (Heis (ZMod 3)) ∧
    (∀ x, x ∈ center (Heis (ZMod 3)) ↔ x.a = 0 ∧ x.b = 0) ∧
    Nat.card (center (Heis (ZMod 3))) = 3 ∧
    frattini (Heis (ZMod 3)) ≠ closure (Set.range fun x : Heis (ZMod 3) => x ^ 3) ∧
    (∀ (α : Type) (s t : α), s ≠ t →
      ⁅FreeGroup.of s, FreeGroup.of t⁆ ∉ closure (Set.range fun w : FreeGroup α => w ^ 3)) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → IsPGroup p G →
      frattini G = closure (Set.range fun x : G => x ^ p)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : ∀ x : Heis (ZMod 3), x ^ 3 = 1 := Heis.pow_prime_odd 3 Nat.prime_three (by decide)
  have hG : IsPGroup 3 (Heis (ZMod 3)) := fun x => ⟨1, by rw [pow_one]; exact h3 x⟩
  have cubes : closure (Set.range fun x : Heis (ZMod 3) => x ^ 3) = ⊥ := by
    rw [eq_bot_iff, closure_le]
    rintro _ ⟨x, rfl⟩
    exact h3 x
  have cz : commutator (Heis (ZMod 3)) = zc := by
    apply le_antisymm
    · rw [commutator_eq_closure, closure_le]
      rintro _ ⟨x, y, rfl⟩
      rw [Heis.comm_eq]
      exact ⟨rfl, rfl⟩
    · intro z hz
      rw [commutator_eq_closure]
      refine subset_closure ⟨⟨z.c, 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
      rw [Heis.comm_eq]
      ext <;> simp [hz.1, hz.2]
  have zz : center (Heis (ZMod 3)) = zc := by
    ext z
    rw [mem_center_iff, mem_zc]
    constructor
    · intro h
      have h1 := congrArg Heis.c (h ⟨1, 0, 0⟩)
      have h2 := congrArg Heis.c (h ⟨0, 1, 0⟩)
      simp at h1 h2
      exact ⟨h2, by simpa [add_comm] using h1⟩
    · rintro ⟨ha, hb⟩ g
      ext <;> simp [ha, hb, add_comm]
  have fr : frattini (Heis (ZMod 3)) = commutator (Heis (ZMod 3)) := by
    rw [PGroups.FrattiniOfSubgroupsAndQuotients.frattini_eq_closure hG]
    apply le_antisymm
    · rw [closure_le]
      rintro _ (⟨x, rfl⟩ | ⟨x, y, rfl⟩)
      · show x ^ 3 ∈ _
        rw [h3]; exact one_mem _
      · exact commutator_mem_commutator (mem_top _) (mem_top _)
    · rw [commutator_eq_closure]
      refine closure_mono ?_
      rintro _ ⟨x, y, rfl⟩
      exact Or.inr ⟨x, y, rfl⟩
  have card3 : Nat.card zc = 3 := by
    let e : zc ≃ ZMod 3 :=
      { toFun := fun z => z.1.c
        invFun := fun c => ⟨⟨0, 0, c⟩, rfl, rfl⟩
        left_inv := fun z => by
          apply Subtype.ext
          exact Heis.ext z.2.1.symm z.2.2.symm rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_zmod]
  have ne : frattini (Heis (ZMod 3)) ≠ closure (Set.range fun x : Heis (ZMod 3) => x ^ 3) := by
    rw [cubes, fr, cz]
    intro h
    rw [h, card_bot] at card3
    exact absurd card3 (by decide)
  refine ⟨Heis.card 3, hG, fun x => ⟨?_, ?_, h3 x⟩, cubes,
    fun h => (Heis.noncomm (R := ZMod 3)).2.2 (h _ _), fr, cz.trans zz.symm,
    fun x => by rw [zz]; rfl, by rw [zz]; exact card3, ne, ?_, ?_⟩
  · rw [Heis.pow_eq]; ext <;> simp
  · rw [Heis.pow_eq]; ext <;> simp [show Nat.choose 3 2 = 3 from rfl]
  · intro α s t st mem
    classical
    let f : FreeGroup α →* Heis (ZMod 3) :=
      FreeGroup.lift fun u => if u = s then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩
    have le : closure (Set.range fun w : FreeGroup α => w ^ 3) ≤ f.ker := by
      rw [closure_le]
      rintro _ ⟨w, rfl⟩
      show f (w ^ 3) = 1
      rw [map_pow, h3]
    have h := le mem
    rw [MonoidHom.mem_ker, map_commutatorElement] at h
    simp only [f, FreeGroup.lift_apply_of, if_true, if_neg st.symm, Heis.comm_eq] at h
    have := congrArg Heis.c h
    simp at this
  · intro h
    exact ne (h (Heis (ZMod 3)) 3 Nat.prime_three hG)

/-! ### `H_2` -/

def h2 : DihedralGroup 4 → Heis (ZMod 2)
  | .r i => (⟨1,1,0⟩ : Heis (ZMod 2)) ^ i.val
  | .sr i => ⟨1,0,0⟩ * (⟨1,1,0⟩ : Heis (ZMod 2)) ^ i.val

/-- The isomorphism `D₄ ≅ H₂` with `r ↦ (1,1,0)`, `s ↦ (1,0,0)`. -/
noncomputable def h2Equiv : DihedralGroup 4 ≃* Heis (ZMod 2) :=
  MulEquiv.ofBijective (MonoidHom.mk' h2 (by decide)) (by
    show Function.Bijective h2
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by decide, by decide⟩)

theorem unitri_pow_apply (n : ℕ) (R : Type*) [Ring R] (k : ℕ) (i j : Fin n) :
    ((Matrix.of fun i j : Fin n => if j.val = i.val + 1 then (1:R) else 0) ^ k) i j
      = if j.val = i.val + k then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, Matrix.of_apply]
    by_cases h : j.val = i.val + (k + 1)
    · have lt : i.val + k < n := by have := j.isLt; omega
      rw [if_pos h, Finset.sum_eq_single (⟨i.val + k, lt⟩ : Fin n)]
      · simp [h, add_assoc]
      · intro b _ hb
        rw [if_neg, zero_mul]
        exact fun e => hb (Fin.ext e)
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases e : b.val = i.val + k
      · rw [if_neg (show ¬ j.val = b.val + 1 by omega), mul_zero]
      · rw [if_neg e, zero_mul]

/-- The unitriangular `n × n` matrix `1 + N` with `N` the superdiagonal. -/
def jordan (n p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  1 + Matrix.of fun i j : Fin n => if j.val = i.val + 1 then 1 else 0

theorem jordan_unitri (n p : ℕ) :
    (∀ i, jordan n p i i = 1) ∧ ∀ i j, j < i → jordan n p i j = 0 := by
  constructor
  · intro i
    simp [jordan]
  · intro i j h
    have h' : j.val < i.val := h
    simp [jordan, Matrix.one_apply_ne h.ne', show ¬ j.val = i.val + 1 by omega]

theorem jordan_pow (n p : ℕ) (hp : p.Prime) (h : p < n) : jordan n p ^ p ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero n := ⟨by omega⟩
  intro e
  rw [jordan, add_pow_char_of_commute p (Commute.one_left _), one_pow] at e
  have z := add_left_cancel (e.trans (add_zero (1 : Matrix (Fin n) (Fin n) (ZMod p))).symm)
  have := congrFun (congrFun z 0) ⟨p, h⟩
  rw [unitri_pow_apply] at this
  simp at this

/-- `grp.pgroups.false-heisenberg-exponent-p-for-all-p.witness`. -/
theorem heisenberg_exponent :
    (∀ p : ℕ, Function.Injective (Heis.toMat (R := ZMod p)) ∧
      Set.range (Heis.toMat (R := ZMod p)) =
        {M | (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0}) ∧
    (⟨1,1,0⟩ : Heis (ZMod 2)) ^ 2 = ⟨0,0,1⟩ ∧ (⟨0,0,1⟩ : Heis (ZMod 2)) ≠ 1 ∧
    orderOf (⟨1,1,0⟩ : Heis (ZMod 2)) = 4 ∧
    Nonempty (Heis (ZMod 2) ≃* DihedralGroup 4) ∧
    h2Equiv (.r 1) = ⟨1,1,0⟩ ∧ h2Equiv (.sr 0) = ⟨1,0,0⟩ ∧
    Monoid.exponent (Heis (ZMod 2)) = 4 ∧
    (¬ ∀ p : ℕ, p.Prime → Monoid.exponent (Heis (ZMod p)) = p) ∧
    (∀ p : ℕ, p.Prime → (p ∣ p.choose 2 ↔ Odd p)) ∧
    Nat.choose 2 2 = 1 ∧
    (∀ x : Heis (ZMod 2), (Heis.toMat x - 1) ^ 2 ≠ 0 ↔ x.a * x.b ≠ 0) ∧
    (∀ n p : ℕ, p.Prime → p < n →
      ((∀ i, jordan n p i i = 1) ∧ ∀ i j, j < i → jordan n p i j = 0) ∧ jordan n p ^ p ≠ 1) := by
  have sq2 : (⟨1,1,0⟩ : Heis (ZMod 2)) ^ 2 = ⟨0,0,1⟩ := by decide
  have ne : (⟨0,0,1⟩ : Heis (ZMod 2)) ≠ 1 := by decide
  have ex : Monoid.exponent (Heis (ZMod 2)) = 4 := by
    rw [← Monoid.exponent_eq_of_mulEquiv h2Equiv, DihedralGroup.exponent]
    rfl
  refine ⟨fun p => ⟨Heis.toMat_injective, Heis.range_toMat⟩, sq2, ne, ?_, ⟨h2Equiv.symm⟩,
    show h2 (.r 1) = _ by decide, show h2 (.sr 0) = _ by decide, ex,
    ?_, ?_, rfl, ?_, fun n p hp h => ⟨jordan_unitri n p, jordan_pow n p hp h⟩⟩
  · have := orderOf_eq_prime_pow (x := (⟨1,1,0⟩ : Heis (ZMod 2))) (p := 2) (n := 1)
      (by rw [pow_one, sq2]; exact ne) (by decide)
    simpa using this
  · intro h
    have := (h 2 Nat.prime_two).symm.trans ex
    exact absurd this (by decide)
  · intro p hp
    constructor
    · intro h
      refine hp.odd_of_ne_two ?_
      rintro rfl
      exact absurd h (by decide)
    · intro odd
      have : 2 < p := by
        rcases hp.two_le.lt_or_eq with h | h
        · exact h
        · subst h; exact absurd odd (by decide)
      exact hp.dvd_choose_self (by decide) this
  · intro x
    have e : (Heis.toMat x - 1) ^ 2 = !![0, 0, x.a * x.b; 0, 0, 0; 0, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Heis.toMat, sq, Matrix.mul_apply, Fin.sum_univ_three]
    rw [e, not_iff_not]
    constructor
    · intro h
      simpa using congrFun (congrFun h 0) 2
    · intro h
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h]

/-! ### A subgroup not meeting the centre; index `p²` -/

theorem center_D4 (z : DihedralGroup 4) :
    z ∈ center (DihedralGroup 4) ↔ z = 1 ∨ z = .r 2 := by
  rw [mem_center_iff]
  revert z
  decide

theorem mem_s (x : DihedralGroup 4) : x ∈ zpowers (.sr 0 : DihedralGroup 4) ↔ x = 1 ∨ x = .sr 0 := by
  constructor
  · intro h
    have : zpowers (.sr 0 : DihedralGroup 4) ≤
        { carrier := {x | x = 1 ∨ x = .sr 0}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro a b (rfl | rfl) (rfl | rfl) <;> decide
          inv_mem' := by
            rintro a (rfl | rfl) <;> decide } := by
      rw [zpowers_le]
      exact Or.inr rfl
    exact this h
  · rintro (rfl | rfl)
    exacts [one_mem _, mem_zpowers _]

theorem s_not_normal : ¬ (zpowers (.sr 0 : DihedralGroup 4)).Normal := by
  intro h
  have := h.conj_mem _ (mem_zpowers _) (.r 1)
  rw [mem_s] at this
  revert this
  decide

/-- `grp.pgroups.false-every-subgroup-meets-centre.witness`. -/
theorem every_subgroup_meets_centre :
    IsPGroup 2 (DihedralGroup 4) ∧
    (zpowers (.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) = {1, .sr 0} ∧
    zpowers (.sr 0 : DihedralGroup 4) ≠ ⊥ ∧
    (center (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, .r 2} ∧
    zpowers (.sr 0 : DihedralGroup 4) ⊓ center (DihedralGroup 4) = ⊥ ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → IsPGroup p G →
      ∀ H : Subgroup G, H ≠ ⊥ → H ⊓ center G ≠ ⊥) ∧
    {x : DihedralGroup 4 | IsConj (.sr 0) x} = {.sr 0, .r 2 * .sr 0} ∧
    (.r 2 * .sr 0 : DihedralGroup 4) ∉ zpowers (.sr 0 : DihedralGroup 4) ∧
    ¬ (zpowers (.sr 0 : DihedralGroup 4)).Normal ∧
    ((.sr 0 : DihedralGroup 4) ∈ zpowers (.sr 0 : DihedralGroup 4) ∧
      ((.sr 0)⁻¹ * ((.r 1)⁻¹ * .sr 0 * .r 1) : DihedralGroup 4) ∉
        zpowers (.sr 0 : DihedralGroup 4)) := by
  have hG : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl)
  have set : (zpowers (.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) = {1, .sr 0} := by
    ext x; exact mem_s x
  have ne : zpowers (.sr 0 : DihedralGroup 4) ≠ ⊥ := by
    rw [Ne, zpowers_eq_bot]; decide
  have inter : zpowers (.sr 0 : DihedralGroup 4) ⊓ center (DihedralGroup 4) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rw [mem_bot]
    rcases (mem_s x).1 h1 with rfl | rfl
    · rfl
    · rcases (center_D4 _).1 h2 with h | h
      · exact h
      · exact absurd h (by decide)
  have nm : (.r 2 * .sr 0 : DihedralGroup 4) ∉ zpowers (.sr 0 : DihedralGroup 4) := by
    rw [mem_s]; decide
  refine ⟨hG, set, ne, ?_, inter, fun h => h (DihedralGroup 4) 2 Nat.prime_two hG _ ne inter, ?_,
    nm, s_not_normal, ?_⟩
  · ext x; exact center_D4 x
  · ext x
    have key : ∀ x : DihedralGroup 4, (∃ c, c * .sr 0 * c⁻¹ = x) ↔ x = .sr 0 ∨ x = .r 2 * .sr 0 := by
      decide
    simp only [Set.mem_setOf_eq, isConj_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact key x
  · refine ⟨mem_zpowers _, ?_⟩
    rw [mem_s]; decide

/-- `grp.pgroups.false-index-p-squared-normal.witness`. -/
theorem index_p_squared_normal :
    IsPGroup 2 (DihedralGroup 4) ∧
    (zpowers (.sr 0 : DihedralGroup 4)).index = 2 ^ 2 ∧
    ¬ (zpowers (.sr 0 : DihedralGroup 4)).Normal ∧
    (.r 1 * .sr 0 * (.r 1)⁻¹ : DihedralGroup 4) = .r 2 * .sr 0 ∧
    (.r 2 * .sr 0 : DihedralGroup 4) ∉ zpowers (.sr 0 : DihedralGroup 4) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → IsPGroup p G →
      ∀ H : Subgroup G, H.index = p ^ 2 → H.Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → IsPGroup p G →
      ∀ H : Subgroup G, H.index = p ^ 2 →
        H < normalizer (H : Set G) ∧
        ((normalizer (H : Set G)).index = 1 ∨ (normalizer (H : Set G)).index = p) ∧
        (H.Normal ↔ (normalizer (H : Set G)).index = 1)) := by
  have hG : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl)
  have idx : (zpowers (.sr 0 : DihedralGroup 4)).index = 2 ^ 2 := by
    have c := (zpowers (.sr 0 : DihedralGroup 4)).card_mul_index
    rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide),
      DihedralGroup.nat_card] at c
    omega
  refine ⟨hG, idx, s_not_normal, by decide, by rw [mem_s]; decide,
    fun h => s_not_normal (h (DihedralGroup 4) 2 Nat.prime_two hG _ idx), ?_⟩
  intro G _ _ p hp hG H hH
  have : Fact p.Prime := ⟨hp⟩
  have := hG.isNilpotent
  have ne : H ≠ ⊤ := by
    rintro rfl
    rw [index_top] at hH
    have := Nat.one_lt_pow (n := 2) (by decide) hp.one_lt
    omega
  have lt : H < normalizer (H : Set G) :=
    Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.2 ne)
  refine ⟨lt, ?_, ?_⟩
  · have dvd : (normalizer (H : Set G)).index ∣ p ^ 2 := hH ▸ index_dvd_of_le lt.le
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).1 dvd
    have : k ≠ 2 := by
      rintro rfl
      have m := relIndex_mul_index lt.le
      rw [e, hH] at m
      have r1 : H.relIndex (normalizer (H : Set G)) = 1 :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (m.trans (one_mul _).symm)
      exact absurd (relIndex_eq_one.1 r1) (not_le_of_gt lt)
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl (by simpa using e)
    · exact Or.inr (by simpa using e)
  · rw [index_eq_one, normalizer_eq_top_iff]

/-! ### `Φ` of a subgroup -/

/-- A subgroup of prime index is maximal. -/
theorem coatom_of_index_prime {G : Type*} [Group G] {M : Subgroup G} (h : M.index.Prime) :
    IsCoatom M := by
  refine ⟨fun e => ?_, fun K lt => ?_⟩
  · rw [e, index_top] at h
    exact Nat.not_prime_one h
  · rcases h.eq_one_or_self_of_dvd _ (index_dvd_of_le lt.le) with e | e
    · exact index_eq_one.1 e
    · have m := relIndex_mul_index lt.le
      rw [e] at m
      have r1 : M.relIndex K = 1 :=
        Nat.eq_of_mul_eq_mul_right h.pos (m.trans (one_mul _).symm)
      exact absurd (relIndex_eq_one.1 r1) (not_le_of_gt lt)

theorem stab_coatom (i : Fin 4) : IsCoatom (MulAction.stabilizer (Equiv.Perm (Fin 4)) i) := by
  refine ⟨fun e => ?_, fun K lt => ?_⟩
  · have h : ∀ i : Fin 4, ∃ g : Equiv.Perm (Fin 4), g i ≠ i := by decide
    obtain ⟨g, hg⟩ := h i
    have : g ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) i := by rw [e]; exact mem_top g
    exact hg this
  · obtain ⟨g, gK, gn⟩ := Set.exists_of_ssubset lt
    have gi : g i ≠ i := fun h => gn h
    rw [eq_top_iff]
    intro h _
    by_cases hi : h i = i
    · exact lt.le hi
    · have sK : Equiv.swap (g i) (h i) ∈ K :=
        lt.le (MulAction.mem_stabilizer_iff.2 (Equiv.swap_apply_of_ne_of_ne gi.symm (Ne.symm hi)))
      have tK : (Equiv.swap (g i) (h i) * g)⁻¹ * h ∈ K := by
        apply lt.le
        rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
        show h i = (Equiv.swap (g i) (h i) * g) i
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      have := mul_mem (mul_mem sK gK) tK
      rwa [mul_inv_cancel_left] at this

theorem stab_index (i : Fin 4) : (MulAction.stabilizer (Equiv.Perm (Fin 4)) i).index = 4 := by
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]

theorem stab_S3 (i : Fin 4) :
    Nonempty (MulAction.stabilizer (Equiv.Perm (Fin 4)) i ≃* Equiv.Perm (Fin 3)) := by
  classical
  let f : Equiv.Perm {x : Fin 4 // x ≠ i} →* Equiv.Perm (Fin 4) := Equiv.Perm.ofSubtype
  have r : f.range = MulAction.stabilizer (Equiv.Perm (Fin 4)) i := by
    ext g
    constructor
    · rintro ⟨h, rfl⟩
      exact Equiv.Perm.ofSubtype_apply_of_not_mem h (by simp)
    · intro hg
      have gi : g i = i := hg
      have inv : ∀ x, g x ≠ i ↔ x ≠ i := fun x => by
        conv_lhs => rw [← gi]
        exact g.injective.ne_iff
      refine ⟨g.subtypePerm inv, Equiv.Perm.ofSubtype_subtypePerm inv fun x hx h => ?_⟩
      exact hx (h ▸ gi)
  have c : Fintype.card {x : Fin 4 // x ≠ i} = 3 := by
    rw [Fintype.card_subtype_compl]; simp
  exact ⟨((MulEquiv.subgroupCongr r.symm).trans
    (MonoidHom.ofInjective (f := f) Equiv.Perm.ofSubtype_injective).symm).trans
    (Fintype.equivFinOfCardEq c).permCongrHom⟩

/-- The dihedral subgroup `⟨(1 2 3 4), (1 3)⟩`, on the letters `0..3`. -/
def D : Subgroup (Equiv.Perm (Fin 4)) := closure {finRotate 4, Equiv.swap 0 2}

def z : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

def dh : DihedralGroup 4 → Equiv.Perm (Fin 4)
  | .r i => finRotate 4 ^ i.val
  | .sr i => Equiv.swap 0 2 * finRotate 4 ^ i.val

def dhHom : DihedralGroup 4 →* Equiv.Perm (Fin 4) := MonoidHom.mk' dh (by decide)

theorem range_dh : dhHom.range = D := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have a : finRotate 4 ∈ D := subset_closure (Or.inl rfl)
    have b : Equiv.swap (0 : Fin 4) 2 ∈ D := subset_closure (Or.inr rfl)
    cases x with
    | r i => exact pow_mem a _
    | sr i => exact mul_mem b (pow_mem a _)
  · rw [D, closure_le]
    rintro x (rfl | rfl)
    · exact ⟨.r 1, by decide⟩
    · exact ⟨.sr 0, by decide⟩

theorem card_D : Nat.card D = 8 := by
  have inj : Function.Injective dhHom := by
    show Function.Injective dh
    decide
  rw [← range_dh, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, DihedralGroup.nat_card]

theorem D_elem (x : D) : ∃ a : DihedralGroup 4, dh a = x.1 := by
  have : x.1 ∈ dhHom.range := by rw [range_dh]; exact x.2
  exact this

theorem frattini_D : (frattini D).map D.subtype = zpowers z ∧ Nat.card (frattini D) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hD : IsPGroup 2 D := IsPGroup.of_card (n := 3) card_D
  have zD : z ∈ D := range_dh ▸ (⟨.r 2, by decide⟩ : z ∈ dhHom.range)
  have sqz : ∀ a : DihedralGroup 4, dh a ^ 2 = 1 ∨ dh a ^ 2 = z := by decide
  have comz : ∀ a b : DihedralGroup 4, ⁅dh a, dh b⁆ = 1 ∨ ⁅dh a, dh b⁆ = z := by decide
  have e : (frattini D).map D.subtype = zpowers z := by
    rw [PGroups.FrattiniOfSubgroupsAndQuotients.frattini_eq_closure hD, MonoidHom.map_closure]
    apply le_antisymm
    · rw [closure_le]
      rintro _ ⟨_, ⟨x, rfl⟩ | ⟨x, y, rfl⟩, rfl⟩
      · obtain ⟨a, ha⟩ := D_elem x
        show (x.1) ^ 2 ∈ zpowers z
        rcases sqz a with h | h <;> rw [ha] at h <;> rw [h]
        exacts [one_mem _, mem_zpowers _]
      · obtain ⟨a, ha⟩ := D_elem x
        obtain ⟨b, hb⟩ := D_elem y
        show ⁅x.1, y.1⁆ ∈ zpowers z
        rcases comz a b with h | h <;> rw [ha, hb] at h <;> rw [h]
        exacts [one_mem _, mem_zpowers _]
    · rw [zpowers_le]
      have rD : finRotate 4 ∈ D := subset_closure (Or.inl rfl)
      refine subset_closure ⟨⟨finRotate 4, rD⟩ ^ 2, Or.inl ⟨_, rfl⟩, ?_⟩
      show finRotate 4 ^ 2 = z
      decide
  refine ⟨e, ?_⟩
  have c : Nat.card (zpowers z) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
  rw [← e] at c
  rwa [Nat.card_congr ((frattini D).equivMapOfInjective D.subtype D.subtype_injective).toEquiv]

/-- The maps `x ↦ a x + b` of `F₅` with `a ≠ 0`. -/
def F20 : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := {g | ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, g x = a * x + b}
  one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨a, b, ha, hg⟩ ⟨c, d, hc, hh⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun x => by
      rw [Equiv.Perm.mul_apply, hh, hg]; ring⟩
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun x => ?_⟩
    apply g.injective
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x, hg]
    field_simp
    ring

instance : DecidablePred (· ∈ F20) := fun g =>
  inferInstanceAs (Decidable (∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, g x = a * x + b))

/-- `x ↦ 2x`. -/
def dbl : Equiv.Perm (ZMod 5) := ⟨fun x => 2 * x, fun x => 3 * x, by decide, by decide⟩

/-- `x ↦ x + 1`. -/
def tr : Equiv.Perm (ZMod 5) := Equiv.addRight 1

theorem dbl_mem : dbl ∈ F20 := by decide
theorem tr_mem : tr ∈ F20 := by decide

def u : F20 := ⟨dbl, dbl_mem⟩
def t : F20 := ⟨tr, tr_mem⟩

def stab (c : ZMod 5) : Subgroup F20 := MulAction.stabilizer F20 c

theorem mem_stab (c : ZMod 5) (g : F20) : g ∈ stab c ↔ g.1 c = c := Iff.rfl

theorem card_F20 : Nat.card F20 = 20 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem card_stab (c : ZMod 5) : Nat.card (stab c) = 4 := by
  have : MulAction.IsPretransitive F20 (ZMod 5) := by
    constructor
    intro x y
    have h : Equiv.addRight (y - x) ∈ F20 := ⟨1, y - x, by decide, fun z => by simp⟩
    refine ⟨⟨_, h⟩, ?_⟩
    show x + (y - x) = y
    ring
  have i : (stab c).index = 5 := by
    rw [stab, MulAction.index_stabilizer_of_transitive, Nat.card_zmod]
  have m := (stab c).card_mul_index
  rw [i, card_F20] at m
  omega

theorem stab_maps (c : ZMod 5) (g : Equiv.Perm (ZMod 5)) :
    (g ∈ F20 ∧ g c = c) ↔ ∃ a : ZMod 5, a ≠ 0 ∧ ∀ x, g x = a * (x - c) + c := by
  constructor
  · rintro ⟨⟨a, b, ha, h⟩, hc⟩
    refine ⟨a, ha, fun x => ?_⟩
    rw [h] at hc
    rw [h]
    linear_combination hc
  · rintro ⟨a, ha, h⟩
    refine ⟨⟨a, c - a * c, ha, fun x => by rw [h]; ring⟩, ?_⟩
    rw [h]; ring

theorem stab_cyclic (c : ZMod 5) : IsCyclic (stab c) := by
  have gen : ∀ c : ZMod 5, ∃ g : F20, g.1 c = c ∧ g ^ 2 ≠ 1 ∧ g ^ 4 = 1 := by
    intro c
    refine ⟨t ^ c.val * u * (t ^ c.val)⁻¹, ?_⟩
    revert c
    decide +kernel
  obtain ⟨g, gc, g2, g4⟩ := gen c
  have o : orderOf (⟨g, gc⟩ : stab c) = 4 := by
    rw [← orderOf_injective (stab c).subtype (stab c).subtype_injective]
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using g2) (by simpa using g4)
  exact isCyclic_of_orderOf_eq_card _ (o.trans (card_stab c).symm)

theorem stab_coatom20 (c : ZMod 5) : IsCoatom (stab c) := by
  apply coatom_of_index_prime
  have m := (stab c).card_mul_index
  rw [card_stab, card_F20] at m
  have : (stab c).index = 5 := by omega
  rw [this]
  norm_num

theorem frattini_F20 : frattini F20 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  have h : ∀ c, g ∈ stab c := by
    intro c
    simp only [frattini, Order.radical, mem_iInf] at hg
    exact hg _ (stab_coatom20 c)
  rw [mem_bot]
  apply Subtype.ext
  exact Equiv.ext fun c => h c

def C4 : Subgroup F20 := zpowers u

theorem card_C4 : Nat.card C4 = 4 := by
  rw [C4, Nat.card_zpowers]
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide +kernel) (by decide +kernel)

theorem frattini_C4 : (frattini C4).map C4.subtype = zpowers (u ^ 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : IsPGroup 2 C4 := IsPGroup.of_card (n := 2) card_C4
  have : IsCyclic C4 := by unfold C4; infer_instance
  let := IsCyclic.commGroup (α := C4)
  rw [PGroups.FrattiniOfSubgroupsAndQuotients.frattini_eq_closure h, MonoidHom.map_closure]
  apply le_antisymm
  · rw [closure_le]
    rintro _ ⟨_, ⟨x, rfl⟩ | ⟨x, y, rfl⟩, rfl⟩
    · obtain ⟨k, hk⟩ := mem_zpowers_iff.1 x.2
      show x.1 ^ 2 ∈ zpowers (u ^ 2)
      refine mem_zpowers_iff.2 ⟨k, ?_⟩
      rw [← hk, ← zpow_natCast (u ^ k), ← zpow_mul, ← zpow_natCast u, ← zpow_mul, mul_comm]
    · have : ⁅x, y⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 (@mul_comm C4 _ x y)
      show C4.subtype ⁅x, y⁆ ∈ zpowers (u ^ 2)
      rw [this, map_one]; exact one_mem _
  · rw [zpowers_le]
    exact subset_closure ⟨⟨u, mem_zpowers u⟩ ^ 2, Or.inl ⟨_, rfl⟩, rfl⟩

/-- `grp.pgroups.false-frattini-of-subgroup-in-general.witness`. -/
theorem frattini_of_subgroup :
    (∀ i : Fin 4, Nonempty (MulAction.stabilizer (Equiv.Perm (Fin 4)) i ≃* Equiv.Perm (Fin 3)) ∧
      (MulAction.stabilizer (Equiv.Perm (Fin 4)) i).index = 4 ∧
      IsCoatom (MulAction.stabilizer (Equiv.Perm (Fin 4)) i)) ∧
    (∀ g : Equiv.Perm (Fin 4), (∀ i : Fin 4, g ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) i) → g = 1) ∧
    frattini (Equiv.Perm (Fin 4)) = ⊥ ∧
    Nat.card D = 8 ∧ Nonempty (DihedralGroup 4 ≃* D) ∧
    (frattini D).map D.subtype = zpowers z ∧ Nat.card (frattini D) = 2 ∧
    finRotate 4 ^ 2 = z ∧ z ∉ MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4) ∧
    ¬ D.Normal ∧
    ¬ ((frattini D).map D.subtype ≤ frattini (Equiv.Perm (Fin 4))) ∧
    Nat.card F20 = 20 ∧
    (∀ c : ZMod 5, Nat.card (stab c) = 4 ∧
      (∀ g : Equiv.Perm (ZMod 5), (g ∈ F20 ∧ g c = c) ↔
        ∃ a : ZMod 5, a ≠ 0 ∧ ∀ x, g x = a * (x - c) + c) ∧
      IsCyclic (stab c) ∧ (stab c).index = 5 ∧ IsCoatom (stab c)) ∧
    (∀ g : F20, (∀ x : ZMod 5, g.1 x = x) → g = 1) ∧
    frattini F20 = ⊥ ∧
    (∀ x, u.1 x = 2 * x) ∧ Nat.card C4 = 4 ∧
    (frattini C4).map C4.subtype = zpowers (u ^ 2) ∧
    (∀ x, (u ^ 2).1 x = 4 * x) ∧
    (zpowers (u ^ 2) : Set F20) = {1, u ^ 2} ∧ u ^ 2 ≠ 1 ∧
    ¬ ((frattini C4).map C4.subtype ≤ frattini F20) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
      (frattini H).map H.subtype ≤ frattini G) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → IsPGroup p G → ∀ H : Subgroup G,
      frattini H = closure (PGroups.FrattiniOfSubgroupsAndQuotients.gens p H) ∧
      frattini G = closure (PGroups.FrattiniOfSubgroupsAndQuotients.gens p G) ∧
      H.subtype '' PGroups.FrattiniOfSubgroupsAndQuotients.gens p H ⊆ PGroups.FrattiniOfSubgroupsAndQuotients.gens p G) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G), N.Normal →
      (frattini N).map N.subtype ≤ frattini G) := by
  have inter : ∀ g : Equiv.Perm (Fin 4),
      (∀ i : Fin 4, g ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) i) → g = 1 :=
    fun g h => Equiv.ext fun i => h i
  have fS : frattini (Equiv.Perm (Fin 4)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    simp only [frattini, Order.radical, mem_iInf] at hg
    exact inter g fun i => hg _ (stab_coatom i)
  have zn : z ≠ 1 := by decide
  have notle : ¬ ((frattini D).map D.subtype ≤ frattini (Equiv.Perm (Fin 4))) := by
    rw [frattini_D.1, fS, zpowers_le, mem_bot]
    exact zn
  have inj : Function.Injective dhHom := by
    show Function.Injective dh
    decide
  have u2 : u ^ 2 ≠ 1 := by decide +kernel
  have u4 : u ^ 4 = 1 := by decide +kernel
  have nn : ¬ D.Normal := by
    intro h
    have sD : Equiv.swap (0 : Fin 4) 2 ∈ D := subset_closure (Or.inr rfl)
    have := h.conj_mem _ sD (Equiv.swap 0 1)
    rw [← range_dh] at this
    obtain ⟨a, ha⟩ := this
    have no : ∀ a : DihedralGroup 4,
        dh a ≠ Equiv.swap 0 1 * Equiv.swap 0 2 * (Equiv.swap 0 1)⁻¹ := by decide
    exact no a ha
  refine ⟨fun i => ⟨stab_S3 i, stab_index i, stab_coatom i⟩, inter, fS, card_D,
    ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr range_dh)⟩, frattini_D.1,
    frattini_D.2, by decide, (show z (0 : Fin 4) ≠ 0 by decide), nn, notle, card_F20,
    fun c => ⟨card_stab c, stab_maps c, stab_cyclic c, ?_, stab_coatom20 c⟩, ?_, frattini_F20,
    fun _ => rfl, card_C4, frattini_C4, ?_, ?_, u2, ?_, ?_, ?_, ?_⟩
  · have m := (stab c).card_mul_index
    rw [card_stab, card_F20] at m
    omega
  · intro g h
    exact Subtype.ext (Equiv.ext h)
  · decide +kernel
  · ext x
    constructor
    · intro hx
      have o : orderOf (u ^ 2) = 2 :=
        orderOf_eq_prime (by rw [← pow_mul]; exact u4) u2
      have c : Nat.card (zpowers (u ^ 2)) = 2 := by rw [Nat.card_zpowers, o]
      obtain ⟨y, hy⟩ := (Nat.card_eq_two_iff' (1 : zpowers (u ^ 2))).1 c
      by_cases h1 : x = 1
      · exact Or.inl h1
      · right
        have a := hy.2 ⟨x, hx⟩ (fun e => h1 (congrArg Subtype.val e))
        have b := hy.2 ⟨u ^ 2, mem_zpowers _⟩ (fun e => u2 (congrArg Subtype.val e))
        exact congrArg Subtype.val (a.trans b.symm)
    · rintro (rfl | rfl)
      exacts [one_mem _, mem_zpowers _]
  · rw [frattini_C4, frattini_F20, zpowers_le, mem_bot]
    exact u2
  · intro h
    exact notle (h (Equiv.Perm (Fin 4)) D)
  · intro G _ _ p hp hG H
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨PGroups.FrattiniOfSubgroupsAndQuotients.frattini_eq_closure (hG.to_subgroup H),
      PGroups.FrattiniOfSubgroupsAndQuotients.frattini_eq_closure hG, ?_⟩
    rintro _ ⟨_, ⟨x, rfl⟩ | ⟨x, y, rfl⟩, rfl⟩
    · exact Or.inl ⟨x.1, rfl⟩
    · exact Or.inr ⟨x.1, y.1, rfl⟩
  · intro G _ _ N _
    exact Nilpotent.FrattiniOfNormalSubgroups.frattini_normal_le N

/-! ### Hamming code -/

open PGroups.HammingCodes

/-- Change the letter at the position that the syndrome names (none if the syndrome is `0`). -/
def decode (v : Word 7) : Word 7 :=
  fun m => v m + if syndrome 3 v = binary 3 (m.val + 1) then 1 else 0

/-- The position whose number is the binary sum of the numbers of `i` and `j`. -/
def third (i j : Fin 7) : Fin 7 := ⟨(((i.val + 1) ^^^ (j.val + 1)) - 1) % 7, Nat.mod_lt _ (by decide)⟩

theorem third_spec : ∀ i j : Fin 7, i ≠ j →
    (third i j).val + 1 = (i.val + 1) ^^^ (j.val + 1) ∧
    (i.val + 1) ^^^ (j.val + 1) ≠ 0 ∧ third i j ≠ i ∧ third i j ≠ j := by decide

theorem binary_add : ∀ i j : Fin 7, i ≠ j →
    binary 3 (i.val + 1) + binary 3 (j.val + 1) = binary 3 ((third i j).val + 1) := by decide

theorem binary_inj7 : ∀ l m : Fin 7, binary 3 (l.val + 1) = binary 3 (m.val + 1) ↔ m = l := by decide

theorem two_errors (c : Word 7) (hc : c ∈ H 3) (i j : Fin 7) (h : i ≠ j) :
    syndrome 3 (c + eps i + eps j) = binary 3 ((third i j).val + 1) ∧
    decode (c + eps i + eps j) = c + eps i + eps j + eps (third i j) ∧
    c + eps i + eps j + eps (third i j) ∈ H 3 ∧
    hammingDist c (c + eps i + eps j + eps (third i j)) = 3 ∧
    hammingDist (c + eps i + eps j) (c + eps i + eps j + eps (third i j)) = 1 := by
  have s : syndrome 3 (c + eps i + eps j) = binary 3 ((third i j).val + 1) := by
    rw [syndrome_add, syndrome_add, mem_H.1 hc, zero_add]
    erw [syndrome_eps, syndrome_eps]
    exact binary_add i j h
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · funext m
    show (c + eps i + eps j) m + (if syndrome 3 (c + eps i + eps j) = binary 3 (m.val + 1) then 1 else 0)
      = (c + eps i + eps j) m + (eps (third i j) : Word 7) m
    rw [s]
    simp only [binary_inj7, eps, Pi.single_apply]
  · rw [mem_H, syndrome_add, s]
    erw [syndrome_eps]
    exact add_self _
  · rw [dist_eq]
    have e : c + (c + eps i + eps j + eps (third i j)) = eps i + eps j + eps (third i j) := by
      rw [add_assoc c, add_assoc c, ← add_assoc c c, add_self, zero_add]
    rw [e]
    have w : ∀ i j : Fin 7, i ≠ j →
        hammingNorm (eps i + eps j + eps (third i j) : Word 7) = 3 := by decide
    exact w i j h
  · rw [dist_eq]
    have e : (c + eps i + eps j) + (c + eps i + eps j + eps (third i j)) = eps (third i j) := by
      rw [← add_assoc, add_self, zero_add]
    rw [e]
    have w : ∀ l : Fin 7, hammingNorm (eps l : Word 7) = 1 := by decide
    exact w _

/-- Balls of radius `t` are disjoint only if the distance is at least `2t + 1`. -/
theorem balls {n : ℕ} (t : ℕ) (u v : Word n) (h : hammingDist u v ≤ 2 * t) :
    ∃ w, hammingDist u w ≤ t ∧ hammingDist v w ≤ t := by
  classical
  let S := Finset.univ.filter fun i => u i ≠ v i
  have hS : S.card ≤ 2 * t := h
  obtain ⟨T, TS, cT⟩ := Finset.exists_subset_card_eq (min_le_right t S.card)
  refine ⟨fun i => if i ∈ T then v i else u i, ?_, ?_⟩
  · refine le_trans (Finset.card_le_card (t := T) fun i hi => ?_) (cT ▸ min_le_left _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra c
    exact hi (by simp [c])
  · refine le_trans (Finset.card_le_card (t := S \ T) fun i hi => ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases c : i ∈ T
      · exact absurd (by simp [c]) hi
      · simp only [c, if_false] at hi
        simp [S, c, Ne.symm hi]
    · rw [Finset.card_sdiff_of_subset TS, cT]
      omega

/-- `grp.pgroups.false-hamming-corrects-two-errors.witness`. -/
theorem hamming_two_errors :
    (0 : Word 7) ∈ H 3 ∧
    ((0 : Word 7) + eps 0 + eps 1 = ![1,1,0,0,0,0,0]) ∧
    syndrome 3 ![1,1,0,0,0,0,0] = ![0,0,1] + ![0,1,0] ∧
    syndrome 3 ![1,1,0,0,0,0,0] = ![0,1,1] ∧
    syndrome 3 ![1,1,0,0,0,0,0] = binary 3 3 ∧
    decode ![1,1,0,0,0,0,0] = ![1,1,1,0,0,0,0] ∧
    (![1,1,1,0,0,0,0] : Word 7) ∈ H 3 ∧
    (![0,0,1] : Word 3) + ![0,1,0] + ![0,1,1] = 0 ∧
    (![1,1,1,0,0,0,0] : Word 7) ≠ 0 ∧
    (¬ ∀ c ∈ H 3, ∀ v : Word 7, hammingDist c v ≤ 2 → decode v = c) ∧
    (∀ c ∈ H 3, ∀ i j : Fin 7, i ≠ j →
      (third i j).val + 1 = (i.val + 1) ^^^ (j.val + 1) ∧
      (i.val + 1) ^^^ (j.val + 1) ≠ 0 ∧ third i j ≠ i ∧ third i j ≠ j ∧
      syndrome 3 (c + eps i + eps j) = binary 3 ((third i j).val + 1) ∧
      decode (c + eps i + eps j) = c + eps i + eps j + eps (third i j) ∧
      c + eps i + eps j + eps (third i j) ∈ H 3 ∧
      hammingDist c (c + eps i + eps j + eps (third i j)) = 3 ∧
      hammingDist (c + eps i + eps j) (c + eps i + eps j + eps (third i j)) = 1) ∧
    (∀ (n t : ℕ) (C : Set (Word n)) (f : Word n → Word n),
      (∀ c ∈ C, ∀ w, hammingDist c w ≤ t → f w = c) →
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
        (∀ w, ¬ (hammingDist a w ≤ t ∧ hammingDist b w ≤ t)) ∧ 2 * t + 1 ≤ hammingDist a b) ∧
    minDist (H 3 : Set (Word 7)) = 3 ∧
    (∀ t : ℕ, (∃ f : Word 7 → Word 7, ∀ c ∈ H 3, ∀ w, hammingDist c w ≤ t → f w = c) → t ≤ 1) ∧
    (∀ v : Word 7, ∃! c, c ∈ H 3 ∧ hammingDist v c ≤ 1) := by
  have z0 : (0 : Word 7) ∈ H 3 := zero_mem _
  have e0 : (0 : Word 7) + eps 0 + eps 1 = ![1,1,0,0,0,0,0] := by decide
  have dec : decode ![1,1,0,0,0,0,0] = ![1,1,1,0,0,0,0] := by decide
  have gen : ∀ (n t : ℕ) (C : Set (Word n)) (f : Word n → Word n),
      (∀ c ∈ C, ∀ w, hammingDist c w ≤ t → f w = c) →
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
        (∀ w, ¬ (hammingDist a w ≤ t ∧ hammingDist b w ≤ t)) ∧ 2 * t + 1 ≤ hammingDist a b := by
    intro n t C f hf a ha b hb ab
    have d : ∀ w, ¬ (hammingDist a w ≤ t ∧ hammingDist b w ≤ t) := fun w h =>
      ab ((hf a ha w h.1).symm.trans (hf b hb w h.2))
    refine ⟨d, ?_⟩
    by_contra c
    obtain ⟨w, hw⟩ := balls t a b (by omega)
    exact d w hw
  have md : minDist (H 3 : Set (Word 7)) = 3 := minDist_H (r := 3) (by decide)
  refine ⟨z0, e0, by decide, by decide, by decide, dec, mem_H.2 (by decide), by decide, by decide,
    ?_, fun c hc i j h => ?_, gen, md, ?_, fun v => perfect (r := 3) v⟩
  · intro h
    have := h 0 z0 ![1,1,0,0,0,0,0] (by decide)
    rw [dec] at this
    exact absurd this (by decide)
  · obtain ⟨a, b, c', d⟩ := third_spec i j h
    exact ⟨a, b, c', d, two_errors c hc i j h⟩
  · rintro t ⟨f, hf⟩
    have a : (![1,1,1,0,0,0,0] : Word 7) ∈ H 3 := mem_H.2 (by decide)
    have := (gen 7 t (H 3 : Set (Word 7)) f hf 0 z0 _ a (by decide)).2
    have d : hammingDist (0 : Word 7) ![1,1,1,0,0,0,0] = 3 := by decide
    omega

/-! ### Four families at order 8 -/

theorem recognise_D4 (G : Type*) [Group G] (card : Nat.card G = 8) (x y : G)
    (ox : orderOf x = 4) (hy : y ∉ zpowers x) (y2 : y ^ 2 = 1) (act : y * x * y⁻¹ = x ^ 3) :
    Nonempty (DihedralGroup 4 ≃* G) := by
  have x4 : x ^ 4 = 1 := ox ▸ pow_orderOf_eq_one x
  have pm (i j : ZMod 4) : x ^ (i + j).val = x ^ i.val * x ^ j.val := by
    rw [← pow_add, pow_eq_pow_iff_modEq, ox, ZMod.val_add]
    exact Nat.mod_modEq _ _
  have yy : y * y = 1 := by rw [← sq, y2]
  have yinv : y⁻¹ = y := inv_eq_of_mul_eq_one_left yy
  have conj (n : ℕ) : y * x ^ n * y = x ^ (3 * n) := by
    have := conj_pow (i := n) (a := y) (b := x)
    rw [act, yinv, ← pow_mul] at this
    exact this.symm
  have key (i : ZMod 4) : x ^ i.val * y = y * x ^ (-i).val := by
    have e : x ^ (3 * i.val) = x ^ (-i).val := by
      rw [pow_eq_pow_iff_modEq, ox, ← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have : (3 : ZMod 4) = -1 := by decide
      rw [this, neg_one_mul]
    rw [← e, ← conj, ← mul_assoc, ← mul_assoc, yy, one_mul]
  let f : DihedralGroup 4 → G := fun a => match a with
    | .r i => x ^ i.val
    | .sr i => y * x ^ i.val
  have mul (a b : DihedralGroup 4) : f (a * b) = f a * f b := by
    cases a with
    | r i =>
      cases b with
      | r j => simp only [DihedralGroup.r_mul_r, f]; exact pm i j
      | sr j =>
        simp only [DihedralGroup.r_mul_sr, f]
        rw [← mul_assoc, key, mul_assoc, ← pm, neg_add_eq_sub]
    | sr i =>
      cases b with
      | r j => simp only [DihedralGroup.sr_mul_r, f]; rw [pm, mul_assoc]
      | sr j =>
        simp only [DihedralGroup.sr_mul_sr, f]
        rw [mul_assoc, ← mul_assoc (x ^ i.val), key, mul_assoc, ← mul_assoc y y, yy, one_mul,
          ← pm, neg_add_eq_sub]
  have pz (i : ZMod 4) : x ^ i.val ∈ zpowers x := pow_mem (mem_zpowers x) _
  have pinj (i j : ZMod 4) (h : x ^ i.val = x ^ j.val) : i = j := by
    rw [pow_eq_pow_iff_modEq, ox, ← ZMod.natCast_eq_natCast_iff] at h
    simpa using h
  have mix (i j : ZMod 4) (h : x ^ i.val = y * x ^ j.val) : False := by
    apply hy
    have : y = x ^ i.val * (x ^ j.val)⁻¹ := by rw [h, mul_inv_cancel_right]
    rw [this]
    exact mul_mem (pz i) (inv_mem (pz j))
  have inj : Function.Injective f := by
    intro a b h
    cases a with
    | r i =>
      cases b with
      | r j => rw [pinj i j h]
      | sr j => exact (mix i j h).elim
    | sr i =>
      cases b with
      | r j => exact (mix j i h.symm).elim
      | sr j => rw [pinj i j (mul_left_cancel h)]
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have bij : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).2 ⟨inj, by rw [DihedralGroup.nat_card, card]⟩
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' f mul) bij⟩

theorem recognise_abelian (G : Type*) [Group G] (card : Nat.card G = 8) (x y : G)
    (ox : orderOf x = 4) (hy : y ∉ zpowers x) (y2 : y ^ 2 = 1) (act : y * x * y⁻¹ = x) :
    Nonempty (Multiplicative (ZMod 4 × ZMod 2) ≃* G) ∧ ∀ a b : G, a * b = b * a := by
  have x4 : x ^ 4 = 1 := ox ▸ pow_orderOf_eq_one x
  have comm : Commute x y := by
    have h := congrArg (· * y) act
    simp only [inv_mul_cancel_right] at h
    exact h.symm
  have pm (i j : ZMod 4) : x ^ (i + j).val = x ^ i.val * x ^ j.val := by
    rw [← pow_add, pow_eq_pow_iff_modEq, ox, ZMod.val_add]
    exact Nat.mod_modEq _ _
  have pm2 (i j : ZMod 2) : y ^ (i + j).val = y ^ i.val * y ^ j.val := by
    rw [← pow_add, ZMod.val_add]
    exact (pow_eq_pow_mod _ y2).symm
  let f : Multiplicative (ZMod 4 × ZMod 2) → G := fun a => x ^ a.toAdd.1.val * y ^ a.toAdd.2.val
  have mul (a b) : f (a * b) = f a * f b := by
    simp only [f, toAdd_mul, Prod.fst_add, Prod.snd_add, pm, pm2]
    have c : Commute (y ^ a.toAdd.2.val) (x ^ b.toAdd.1.val) := comm.symm.pow_pow _ _
    rw [mul_assoc, mul_assoc, ← mul_assoc (x ^ b.toAdd.1.val), ← c.eq]
    simp only [mul_assoc]
  have pz (i : ZMod 4) : x ^ i.val ∈ zpowers x := pow_mem (mem_zpowers x) _
  have inj : Function.Injective (MonoidHom.mk' f mul) := by
    rw [injective_iff_map_eq_one]
    intro a h
    obtain ⟨⟨i, j⟩, rfl⟩ := Multiplicative.ofAdd.surjective a
    change x ^ i.val * y ^ j.val = 1 at h
    have two : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    have j2 : j = 0 ∨ j = 1 := two j
    rcases j2 with rfl | rfl
    · rw [ZMod.val_zero, pow_zero, mul_one] at h
      have : i = 0 := by
        rw [← ZMod.val_eq_zero]
        have d := orderOf_dvd_of_pow_eq_one h
        rw [ox] at d
        exact Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt i)
      rw [this]; rfl
    · exfalso
      apply hy
      rw [show (1 : ZMod 2).val = 1 from rfl, pow_one] at h
      rw [eq_inv_of_mul_eq_one_right h]
      exact inv_mem (pz i)
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have bij : Function.Bijective (MonoidHom.mk' f mul) :=
    (Nat.bijective_iff_injective_and_card _).2 ⟨inj, by
      rw [card, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]⟩
  let e := MulEquiv.ofBijective _ bij
  refine ⟨⟨e⟩, fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := e.surjective a
  obtain ⟨b', rfl⟩ := e.surjective b
  rw [← map_mul, mul_comm, map_mul]

theorem residues (n : ℕ) (hn : 2 ≤ n) :
    [(-1 : ZMod (2 ^ (n - 1))), 1 + 2 ^ (n - 2), -1 + 2 ^ (n - 2), 1].Nodup ↔ 4 ≤ n := by
  constructor
  · intro h
    by_contra c
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl <;> revert h <;> decide
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have e1 : k + 2 - 1 = k + 1 := by omega
    have e2 : k + 2 - 2 = k := by omega
    rw [e1, e2]
    have m4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have N : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have a : (-1 : ZMod (2 ^ (k+1))) = ((2 ^ (k+1) - 1 : ℕ) : ZMod (2 ^ (k+1))) := by
      rw [Nat.cast_sub Nat.one_le_two_pow, ZMod.natCast_self]; simp
    have b : (1 : ZMod (2 ^ (k+1))) + 2 ^ k = ((1 + 2 ^ k : ℕ) : ZMod (2 ^ (k+1))) := by
      push_cast; ring
    have c : (-1 : ZMod (2 ^ (k+1))) + 2 ^ k = ((2 ^ k - 1 : ℕ) : ZMod (2 ^ (k+1))) := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    have d : (1 : ZMod (2 ^ (k+1))) = ((1 : ℕ) : ZMod (2 ^ (k+1))) := by simp
    have cast (s t : ℕ) (hs : s < 2 ^ (k+1)) (ht : t < 2 ^ (k+1)) (ne : s ≠ t) :
        (s : ZMod (2 ^ (k+1))) ≠ t := by
      intro e
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] at this
      exact ne this
    rw [b, c, a, d]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> apply cast <;> omega

/-- `grp.pgroups.false-four-families-at-order-8.witness`. -/
theorem four_families :
    (∀ (G : Type) [Group G], Nat.card G = 8 → (¬ ∀ a b : G, a * b = b * a) →
      Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2)) ∧
    Nat.card (DihedralGroup 4) = 8 ∧ Nat.card (QuaternionGroup 2) = 8 ∧
    (¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
    (¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
    ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) ∧
    ((3 : ZMod 4) = 1 + 2 ∧ (3 : ZMod 4) = -1 ∧ (-1 + 2 : ZMod 4) = 1) ∧
    (∀ (G : Type) [Group G], Nat.card G = 8 → ∀ x y : G, orderOf x = 4 → y ∉ zpowers x →
      y ^ 2 = 1 → y * x * y⁻¹ = x ^ 3 → x ^ 3 = x⁻¹ ∧ Nonempty (DihedralGroup 4 ≃* G)) ∧
    (orderOf (.r 1 : DihedralGroup 4) = 4 ∧ (.sr 0 : DihedralGroup 4) ∉ zpowers (.r 1) ∧
      (.sr 0 : DihedralGroup 4) ^ 2 = 1 ∧
      (.sr 0 * .r 1 * (.sr 0)⁻¹ : DihedralGroup 4) = (.r 1) ^ 3) ∧
    (∀ (G : Type) [Group G], Nat.card G = 8 → ∀ x y : G, orderOf x = 4 → y ∉ zpowers x →
      y ^ 2 = 1 → y * x * y⁻¹ = x →
      Nonempty (Multiplicative (ZMod 4 × ZMod 2) ≃* G) ∧ ∀ a b : G, a * b = b * a) ∧
    (orderOf (Multiplicative.ofAdd ((1, 0) : ZMod 4 × ZMod 2)) = 4 ∧
      Multiplicative.ofAdd ((0, 1) : ZMod 4 × ZMod 2) ∉
        zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 4 × ZMod 2)) ∧
      Multiplicative.ofAdd ((0, 1) : ZMod 4 × ZMod 2) ^ 2 = 1 ∧
      Multiplicative.ofAdd ((0, 1) : ZMod 4 × ZMod 2) * .ofAdd (1, 0) *
        (Multiplicative.ofAdd ((0, 1) : ZMod 4 × ZMod 2))⁻¹ = .ofAdd (1, 0)) ∧
    (¬ ∃ G : Fin 4 → GrpCat.{0}, (∀ i, Nat.card (G i) = 8 ∧ ¬ ∀ a b : G i, a * b = b * a) ∧
      ∀ i j, Nonempty (G i ≃* G j) → i = j) ∧
    (∀ n : ℕ, 2 ≤ n →
      ([(-1 : ZMod (2 ^ (n - 1))), 1 + 2 ^ (n - 2), -1 + 2 ^ (n - 2), 1].Nodup ↔ 4 ≤ n)) ∧
    (∀ a : ZMod 4, orderOf a = 2 ↔ a = -1) := by
  have pair : ∀ (G : Type) [Group G], Nat.card G = 8 → (¬ ∀ a b : G, a * b = b * a) →
      Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := fun G _ c n =>
    Astra.PgroupsOrderPCubed1.Eight.pair_case c n
  have cd : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have cert := Astra.PgroupsOrderPCubed1.Eight.certificate cd
  have sep := cert.1.separate₄
  have ox : orderOf (.r 1 : DihedralGroup 4) = 4 := DihedralGroup.orderOf_r_one
  refine ⟨pair, cd, by rw [Nat.card_eq_fintype_card]; rfl, cert.1.noncomm.1, cert.1.noncomm.2, sep,
    by decide, ?_, ⟨ox, ?_, by decide, by decide⟩,
    fun G _ c x y h1 h2 h3 h4 => recognise_abelian G c x y h1 h2 h3 h4, ?_, ?_, residues,
    fun a => ?_⟩
  · intro G _ c x y h1 h2 h3 h4
    refine ⟨?_, recognise_D4 G c x y h1 h2 h3 h4⟩
    refine (inv_eq_of_mul_eq_one_left ?_).symm
    show x ^ 3 * x = 1
    rw [← pow_succ, show 3 + 1 = orderOf x by omega]; exact pow_orderOf_eq_one x
  · intro h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h
    rw [DihedralGroup.r_one_zpow] at hk
    cases hk
  · refine ⟨?_, ?_, by decide, by decide⟩
    · exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    · intro h
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h
      have := congrArg (fun a => a.toAdd.2) hk
      simp at this
  · rintro ⟨G, h, d⟩
    have : ∀ i, Nonempty (G i ≃* DihedralGroup 4) ∨ Nonempty (G i ≃* QuaternionGroup 2) :=
      fun i => pair (G i) (h i).1 (h i).2
    classical
    let f : Fin 4 → Bool := fun i => decide (Nonempty (G i ≃* DihedralGroup 4))
    obtain ⟨i, j, ij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    apply ij
    apply d
    have e' : Nonempty (G i ≃* DihedralGroup 4) ↔ Nonempty (G j ≃* DihedralGroup 4) := by
      simpa [f] using e
    by_cases hi : Nonempty (G i ≃* DihedralGroup 4)
    · obtain ⟨a⟩ := hi
      obtain ⟨b⟩ := e'.1 ⟨a⟩
      exact ⟨a.trans b.symm⟩
    · obtain ⟨a⟩ := (this i).resolve_left hi
      obtain ⟨b⟩ := (this j).resolve_left (fun h => hi (e'.2 h))
      exact ⟨a.trans b.symm⟩
  · have key : ∀ a : ZMod 4, (a ^ 2 = 1 ∧ a ≠ 1) ↔ a = -1 := by decide
    rw [← key]
    constructor
    · intro h
      refine ⟨h ▸ pow_orderOf_eq_one a, fun e => ?_⟩
      rw [e, orderOf_one] at h
      exact absurd h (by decide)
    · exact fun h => orderOf_eq_prime h.1 h.2

/-! ### Index two, order `2m` with `m = 15` -/

abbrev C15 := Multiplicative (ZMod 15)
abbrev C2 := Multiplicative (ZMod 2)

/-- `x ↦ x⁴`. -/
def α : MulAut C15 :=
  { toFun := fun a => a ^ 4
    invFun := fun a => a ^ 4
    left_inv := by decide
    right_inv := by decide
    map_mul' := fun a b => mul_pow a b 4 }

theorem α2 : α ^ 2 = 1 := by
  apply MulEquiv.ext
  show ∀ a : C15, (a ^ 4) ^ 4 = a
  decide

def φ : C2 →* MulAut C15 where
  toFun t := α ^ t.toAdd.val
  map_one' := rfl
  map_mul' a b := by
    rw [← pow_add, toAdd_mul, ZMod.val_add]
    exact (pow_eq_pow_mod _ α2).symm

abbrev G30 := C15 ⋊[φ] C2

instance : DecidableEq G30 := SemidirectProduct.equivProd.decidableEq
instance : Fintype G30 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

def gx : G30 := SemidirectProduct.inl (.ofAdd 1)
def gy : G30 := SemidirectProduct.inr (.ofAdd 1)

theorem card_G30 : Nat.card G30 = 30 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `grp.pgroups.false-index-two-cyclic-outside-2-groups.witness`. -/
theorem index_two_cyclic :
    (4 : ZMod 15) ^ 2 = 1 ∧ (16 : ZMod 15) = 1 ∧ (∀ a : C15, α a = a ^ 4) ∧ orderOf α = 2 ∧
    orderOf gx = 15 ∧ orderOf gy = 2 ∧ gy * gx * gy⁻¹ = gx ^ 4 ∧
    (zpowers gx).index = 2 ∧
    (¬ ∀ a b : G30, a * b = b * a) ∧ Nat.card G30 = 30 ∧
    (∀ a : Fin 15, gx ^ a.val * gy = gy * gx ^ a.val ↔ 5 ∣ a.val) ∧
    gx ^ 5 ∈ center G30 ∧ orderOf (gx ^ 5) = 3 ∧
    (.sr 0 * .r 1 * (.sr 0)⁻¹ : DihedralGroup 15) = (.r 1)⁻¹ ∧
    (∀ a : ZMod 15, (.r a : DihedralGroup 15) ∈ center (DihedralGroup 15) ↔ a = 0) ∧
    (∀ a : ZMod 15, -2 * a = 0 ↔ a = 0) ∧
    (∀ a : ZMod 15, (.sr a : DihedralGroup 15) * .r 1 ≠ .r 1 * .sr a) ∧
    center (DihedralGroup 15) = ⊥ ∧
    ¬ Nonempty (G30 ≃* DihedralGroup 15) ∧
    (∀ a : Fin 15, (gx ^ a.val * gy) ^ 2 = gx ^ (5 * a.val)) ∧
    Nat.card {g : G30 // orderOf g = 2} = 5 ∧
    Nat.card {g : DihedralGroup 15 // orderOf g = 2} = 15 ∧
    (∀ a : ZMod 15, (a ^ 2 = 1 ∧ a ≠ 1) ↔ a = 4 ∨ a = 11 ∨ a = 14) ∧ (14 : ZMod 15) = -1 ∧
    ¬ IsCyclic (ZMod 15)ˣ ∧
    (¬ ∀ m : ℕ, 3 ≤ m → Odd m → ∀ (G : Type) [Group G], Nat.card G = 2 * m →
      (¬ ∀ a b : G, a * b = b * a) → (∃ H : Subgroup G, IsCyclic H ∧ H.index = 2) →
      Nonempty (G ≃* DihedralGroup m)) := by
  have ox : orderOf gx = 15 := by
    rw [gx, orderOf_injective _ SemidirectProduct.inl_injective, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_one]
  have oy : orderOf gy = 2 := orderOf_eq_prime (by decide) (by decide)
  have nc : ¬ ∀ a b : G30, a * b = b * a := fun h => absurd (h gy gx) (by decide)
  have idx : (zpowers gx).index = 2 := by
    have m := (zpowers gx).card_mul_index
    rw [Nat.card_zpowers, ox, card_G30] at m
    omega
  have x5 : gx ^ 5 ∈ center G30 := by
    rw [mem_center_iff]; decide
  have zD : center (DihedralGroup 15) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [mem_center_iff] at hg
    rw [mem_bot]
    revert g
    decide
  have o53 : orderOf (gx ^ 5) = 3 := orderOf_eq_prime (by decide) (by decide)
  have noiso : ¬ Nonempty (G30 ≃* DihedralGroup 15) := by
    rintro ⟨e⟩
    have : e (gx ^ 5) ∈ center (DihedralGroup 15) := by
      rw [mem_center_iff]
      intro h
      obtain ⟨k, rfl⟩ := e.surjective h
      rw [← map_mul, ← map_mul, mem_center_iff.1 x5 k]
    rw [zD, mem_bot, map_eq_one_iff e e.injective] at this
    exact absurd this (by decide)
  have inv2 (M : Type) [Monoid M] (g : M) : orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 := by
    constructor
    · intro h
      refine ⟨h ▸ pow_orderOf_eq_one g, fun e => ?_⟩
      rw [e, orderOf_one] at h
      exact absurd h (by decide)
    · exact fun h => orderOf_eq_prime h.1 h.2
  refine ⟨by decide, by decide, fun _ => rfl, ?_, ox, oy, by decide, idx, nc, card_G30, by decide,
    x5, o53, by decide, ?_, by decide, by decide, zD, noiso, by decide, ?_, ?_, by decide,
    by decide, ?_, ?_⟩
  · refine orderOf_eq_prime α2 fun h => ?_
    have := DFunLike.congr_fun h (.ofAdd 1)
    exact absurd this (by decide)
  · intro a
    rw [zD, mem_bot, DihedralGroup.one_def]
    exact ⟨fun h => DihedralGroup.r.inj h, fun h => h ▸ rfl⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (inv2 G30)), Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (inv2 (DihedralGroup 15))),
      Nat.card_eq_fintype_card]
    decide
  · rw [isCyclic_iff_exists_orderOf_eq_natCard]
    rintro ⟨g, hg⟩
    have c : Nat.card (ZMod 15)ˣ = 8 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
    have h4 : ∀ g : (ZMod 15)ˣ, g ^ 4 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (h4 g)
    rw [hg, c] at this
    exact absurd this (by decide)
  · intro h
    exact noiso (h 15 (by decide) (by decide) G30 card_G30 nc ⟨zpowers gx, inferInstance, idx⟩)

end Arche.Lessons.Sol.L5.C19
