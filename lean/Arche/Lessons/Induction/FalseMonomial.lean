import Arche.Lessons.Induction.Support
import Mathlib.Analysis.Quaternion
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup

/-!
# Twenty-four quaternions (`grp.induction.false-monomial`)

A quaternion `(a + bi + cj + dk)/2` with integers `a, b, c, d` is written as `(a, b, c, d)`.
-/
noncomputable section
namespace Arche.Lessons.Induction.FalseMonomial
open Representation Module Support Quaternion
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

abbrev Q4 := ℤ × ℤ × ℤ × ℤ

/-- The quaternion `(a + bi + cj + dk)/2`. -/
def half (x : Q4) : ℍ[ℝ] := ⟨x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2 / 2⟩

/-- `±1, ±i, ±j, ±k`. -/
def eight : List Q4 := [(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
  (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2)]

/-- `(-1 ± i ± j ± k)/2`. -/
def omegas : List Q4 := [(-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
  (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)]

def neg4 (x : Q4) : Q4 := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
def star4 (x : Q4) : Q4 := (x.1, -x.2.1, -x.2.2.1, -x.2.2.2)

/-- All twenty-four. -/
def all : List Q4 := eight ++ omegas ++ omegas.map neg4

/-- Four times the product of the quaternions, in coordinates; it is twice an element. -/
def mul4 (x y : Q4) : Q4 :=
  (x.1 * y.1 - x.2.1 * y.2.1 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1,
   x.1 * y.2.2.1 - x.2.1 * y.2.2.2 + x.2.2.1 * y.1 + x.2.2.2 * y.2.1,
   x.1 * y.2.2.2 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1 + x.2.2.2 * y.1)

def dbl (x : Q4) : Q4 := (2 * x.1, 2 * x.2.1, 2 * x.2.2.1, 2 * x.2.2.2)

lemma half_mul {x y z : Q4} (h : mul4 x y = dbl z) : half x * half y = half z := by
  simp only [mul4, dbl, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1' := congrArg (Int.cast : ℤ → ℝ) h1
  have h2' := congrArg (Int.cast : ℤ → ℝ) h2
  have h3' := congrArg (Int.cast : ℤ → ℝ) h3
  have h4' := congrArg (Int.cast : ℤ → ℝ) h4
  push_cast at h1' h2' h3' h4'
  ext <;> simp only [half, re_mul, imI_mul, imJ_mul, imK_mul] <;> linarith

lemma half_injective : Function.Injective half := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp only [half] at h1 h2 h3 h4
  have e {u v : ℤ} (q : (u : ℝ) / 2 = v / 2) : u = v := by
    have : (u : ℝ) = v := by linarith
    exact_mod_cast this
  rw [e h1, e h2, e h3, e h4]

lemma half_one : half (2, 0, 0, 0) = 1 := by ext <;> simp [half]

lemma closed : ∀ x ∈ all, ∀ y ∈ all, ∃ z ∈ all, mul4 x y = dbl z := by decide +kernel
lemma inverse : ∀ x ∈ all, star4 x ∈ all ∧ mul4 x (star4 x) = dbl (2, 0, 0, 0) ∧
    mul4 (star4 x) x = dbl (2, 0, 0, 0) := by decide +kernel
lemma closed_eight : ∀ x ∈ eight, ∀ y ∈ eight, ∃ z ∈ eight, mul4 x y = dbl z := by decide +kernel
lemma inverse_eight : ∀ x ∈ eight, star4 x ∈ eight := by decide +kernel
lemma conj_eight : ∀ g ∈ all, ∀ x ∈ eight, ∃ y ∈ all, ∃ z ∈ eight,
    mul4 g x = dbl y ∧ mul4 y (star4 g) = dbl z := by decide +kernel

/-- The twenty-four quaternions form a group. -/
def G : Subgroup (ℍ[ℝ])ˣ where
  carrier := {u | ∃ x ∈ all, u.1 = half x}
  one_mem' := ⟨(2, 0, 0, 0), by decide, half_one.symm⟩
  mul_mem' := by
    rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    obtain ⟨z, hz, h⟩ := closed x hx y hy
    exact ⟨z, hz, by rw [Units.val_mul, ha, hb, half_mul h]⟩
  inv_mem' := by
    rintro a ⟨x, hx, ha⟩
    obtain ⟨h1, h2, _⟩ := inverse x hx
    refine ⟨star4 x, h1, ?_⟩
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [ha, half_mul h2, half_one]

/-- The element of `G` with given coordinates. -/
def el (x : Q4) (hx : x ∈ all) : G :=
  ⟨⟨half x, half (star4 x), by rw [half_mul (inverse x hx).2.1, half_one],
    by rw [half_mul (inverse x hx).2.2, half_one]⟩, x, hx, rfl⟩

lemma el_val (x : Q4) (hx : x ∈ all) : (el x hx).1.1 = half x := rfl

/-- `G` has exactly the listed elements. -/
def equiv : {x // x ∈ all} ≃ G :=
  Equiv.ofBijective (fun x => el x.1 x.2) ⟨fun x y h =>
    Subtype.ext (half_injective (congrArg (fun g : G => g.1.1) h)), by
    rintro ⟨u, x, hx, hu⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (Units.ext hu.symm)⟩⟩

instance : Finite G := Finite.of_equiv _ equiv

lemma card_list (l : List Q4) (h : l.Nodup) : Nat.card {x // x ∈ l} = l.length := by
  rw [← List.toFinset_card_of_nodup h]
  exact Nat.subtype_card l.toFinset (by simp)

lemma card_G : Nat.card G = 24 := by
  rw [← Nat.card_congr equiv, card_list all (by decide +kernel)]
  rfl

/-- The first eight elements. -/
def Q : Subgroup G where
  carrier := {u | ∃ x ∈ eight, u.1.1 = half x}
  one_mem' := ⟨(2, 0, 0, 0), by decide, half_one.symm⟩
  mul_mem' := by
    rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    obtain ⟨z, hz, h⟩ := closed_eight x hx y hy
    exact ⟨z, hz, by rw [Subgroup.coe_mul, Units.val_mul, ha, hb, half_mul h]⟩
  inv_mem' := by
    rintro a ⟨x, hx, ha⟩
    have hx' : x ∈ all := List.mem_append_left _ (List.mem_append_left _ hx)
    refine ⟨star4 x, inverse_eight x hx, ?_⟩
    rw [Subgroup.coe_inv, Units.inv_eq_of_mul_eq_one_right]
    rw [ha, half_mul (inverse x hx').2.1, half_one]

instance : Q.Normal := ⟨by
  rintro n ⟨x, hx, hn⟩ ⟨g, a, ha, hg⟩
  obtain ⟨y, hy, z, hz, h1, h2⟩ := conj_eight a ha x hx
  refine ⟨z, hz, ?_⟩
  have hi : (g⁻¹ : (ℍ[ℝ])ˣ).1 = half (star4 a) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hg, half_mul (inverse a ha).2.1, half_one]
  change g.1 * n.1.1 * (g⁻¹ : (ℍ[ℝ])ˣ).1 = _
  rw [hi, hg, hn, half_mul h1, half_mul h2]⟩

lemma card_Q : Nat.card Q = 8 := by
  have sub (x : Q4) (hx : x ∈ eight) : x ∈ all :=
    List.mem_append_left _ (List.mem_append_left _ hx)
  let f : {x // x ∈ eight} → Q := fun x => ⟨el x.1 (sub x.1 x.2), x.1, x.2, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨fun x y h => Subtype.ext (half_injective
    (congrArg (fun g : Q => g.1.1.1) h)), by
      rintro ⟨u, x, hx, hu⟩
      exact ⟨⟨x, hx⟩, Subtype.ext (Subtype.ext (Units.ext hu.symm))⟩⟩),
    card_list eight (by decide +kernel)]
  rfl

/-- `G/Q` has three elements. -/
lemma card_quotient : Nat.card (G ⧸ Q) = 3 := by
  have := Q.card_eq_card_quotient_mul_card_subgroup
  rw [card_G, card_Q] at this
  omega

/-- `G` is solvable. -/
instance solvable : Group.IsSolvable G := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have pQ : IsPGroup 2 Q := IsPGroup.of_card (n := 3) (by rw [card_Q]; norm_num)
  have : Group.IsNilpotent Q := pQ.isNilpotent
  have : IsCyclic (G ⧸ Q) := isCyclic_of_prime_card card_quotient
  have : Group.IsSolvable (G ⧸ Q) := Group.isSolvable_of_comm (IsCyclic.commGroup (α := G ⧸ Q)).mul_comm
  exact Group.isSolvable_of_subgroup_quotient Q

/-- The quaternions, with complex numbers multiplying from the right. -/
def S : Type := ℍ[ℝ]
instance : AddCommGroup S := inferInstanceAs (AddCommGroup ℍ[ℝ])

/-- The quaternion itself. -/
def qu (w : S) : ℍ[ℝ] := w

instance : SMul ℂ S := ⟨fun z w => qu w * (z : ℍ[ℝ])⟩

lemma smul_def (z : ℂ) (w : S) : qu (z • w) = qu w * (z : ℍ[ℝ]) := rfl
lemma add_def (v w : S) : qu (v + w) = qu v + qu w := rfl
lemma zero_def : qu 0 = 0 := rfl
lemma qu_inj {v w : S} (h : qu v = qu w) : v = w := h

instance : Module ℂ S where
  one_smul w := qu_inj (by rw [smul_def, coeComplex_one, mul_one])
  mul_smul a b w := qu_inj (by
    rw [smul_def, smul_def, smul_def, mul_comm a b, coeComplex_mul, mul_assoc])
  smul_zero a := qu_inj (by rw [smul_def, zero_def, zero_mul])
  smul_add a v w := qu_inj (by rw [smul_def, add_def, add_def, smul_def, smul_def, add_mul])
  add_smul a b w := qu_inj (by rw [smul_def, add_def, smul_def, smul_def, coeComplex_add, mul_add])
  zero_smul w := qu_inj (by rw [smul_def, zero_def, coeComplex_zero, mul_zero])

/-- The quaternion `z + jw`. -/
def pairing (p : ℂ × ℂ) : ℍ[ℝ] := ⟨p.1.re, p.1.im, p.2.re, -p.2.im⟩

/-- `S` has the complex dimension `2`: each quaternion is `z + jw`. -/
def coords : (ℂ × ℂ) ≃ₗ[ℂ] S where
  toFun p := pairing p
  invFun q := (⟨(qu q).re, (qu q).imI⟩, ⟨(qu q).imJ, -(qu q).imK⟩)
  left_inv p := by ext <;> simp [qu, pairing]
  right_inv q := by
    change pairing _ = qu q
    ext <;> simp [pairing]
  map_add' p q := by
    change pairing (p + q) = pairing p + pairing q
    ext <;> simp [pairing]
    ring
  map_smul' z p := by
    change pairing (z • p) = pairing p * (z : ℍ[ℝ])
    ext <;> simp [pairing] <;> ring

instance : FiniteDimensional ℂ S := Module.Finite.equiv coords

lemma dim_S : finrank ℂ S = 2 := by
  rw [← coords.finrank_eq, finrank_prod, finrank_self]

/-- `G` acts by multiplication from the left. -/
def ρ : Representation ℂ G S where
  toFun g :=
    { toFun := fun w => (g.1.1 * qu w : ℍ[ℝ])
      map_add' := fun v w => qu_inj (mul_add g.1.1 (qu v) (qu w))
      map_smul' := fun z w => qu_inj (mul_assoc g.1.1 (qu w) (z : ℍ[ℝ])).symm }
  map_one' := LinearMap.ext fun w => qu_inj (one_mul (qu w))
  map_mul' g h := LinearMap.ext fun w => qu_inj (mul_assoc g.1.1 h.1.1 (qu w))

lemma rho_apply (g : G) (w : S) : qu (ρ g w) = g.1.1 * qu w := rfl

/-- The representation is irreducible: on an invariant line `i` and `j` would commute. -/
instance irreducible : Representation.IsIrreducible ρ := by
  have nS : Nontrivial S := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [dim_S]; norm_num)
  have nt : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun h =>
    (bot_ne_top : (⊥ : Submodule ℂ S) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)⟩
  refine { eq_bot_or_eq_top := fun A => ?_ }
  by_contra! hA
  have h0 : A.toSubmodule ≠ ⊥ := fun h => hA.1 (Subrepresentation.toSubmodule_injective h)
  have h1 : A.toSubmodule ≠ ⊤ := fun h => hA.2 (Subrepresentation.toSubmodule_injective h)
  have d0 : 0 < finrank ℂ A.toSubmodule := by
    rw [Module.finrank_pos_iff]; exact Submodule.nontrivial_iff_ne_bot.mpr h0
  have d1 := Submodule.finrank_lt h1
  rw [dim_S] at d1
  have d : finrank ℂ A.toSubmodule = 1 := by omega
  let i : G := el (0, 2, 0, 0) (by decide)
  let j : G := el (0, 0, 2, 0) (by decide)
  obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d (A.toRepresentation i)
  obtain ⟨b, hb, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d (A.toRepresentation j)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have comm : A.toRepresentation i (A.toRepresentation j ⟨v, hv⟩) =
      A.toRepresentation j (A.toRepresentation i ⟨v, hv⟩) := by
    rw [ha, hb]
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    exact smul_comm _ _ _
  have comm' : (half (0, 2, 0, 0) * (half (0, 0, 2, 0) * qu v) : ℍ[ℝ]) =
      half (0, 0, 2, 0) * (half (0, 2, 0, 0) * qu v) := congrArg Subtype.val comm
  rw [← mul_assoc, ← mul_assoc, half_mul (z := (0, 0, 0, 2)) (by decide),
    half_mul (z := (0, 0, 0, -2)) (by decide), ← sub_eq_zero, ← sub_mul] at comm'
  rcases mul_eq_zero.mp comm' with h | h
  · have := half_injective (sub_eq_zero.mp h)
    revert this; decide
  · exact hv0 h

lemma omega_square : ∀ x ∈ omegas, ∃ y ∈ omegas, mul4 y y = dbl x := by decide +kernel
lemma neg_omega : ∀ x ∈ omegas, mul4 (-2, 0, 0, 0) x = dbl (neg4 x) := by decide +kernel

/-- The seventeen elements `1`, `w`, `-w`. -/
def seventeen : List Q4 := (2, 0, 0, 0) :: (omegas ++ omegas.map neg4)

/-- There is no subgroup of index `2`: it would contain `17` elements. -/
lemma no_index_two (H : Subgroup G) : H.index ≠ 2 := by
  intro h
  have sq (x y : Q4) (hx : x ∈ all) (hy : y ∈ all) (e : mul4 y y = dbl x) : el x hx ∈ H := by
    have := Subgroup.mul_self_mem_of_index_two h (el y hy)
    rwa [show el y hy * el y hy = el x hx from
      Subtype.ext (Units.ext (half_mul e))] at this
  have sub (x : Q4) (hx : x ∈ omegas) : x ∈ all := by simp [all, hx]
  have sub' (x : Q4) (hx : x ∈ omegas) : neg4 x ∈ all :=
    List.mem_append_right _ (List.mem_map_of_mem hx)
  have hw (x : Q4) (hx : x ∈ omegas) : el x (sub x hx) ∈ H := by
    obtain ⟨y, hy, e⟩ := omega_square x hx
    exact sq x y _ (sub y hy) e
  have hm : el (-2, 0, 0, 0) (by decide) ∈ H :=
    sq (-2, 0, 0, 0) (0, 2, 0, 0) _ (by decide) (by decide)
  have mem (x : Q4) (hx : x ∈ seventeen) : ∃ hx' : x ∈ all, el x hx' ∈ H := by
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨by decide, ?_⟩
      convert! H.one_mem
      exact Subtype.ext (Units.ext half_one)
    · rcases List.mem_append.mp hx with hx | hx
      · exact ⟨sub x hx, hw x hx⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        refine ⟨sub' y hy, ?_⟩
        have := H.mul_mem hm (hw y hy)
        rwa [show el (-2, 0, 0, 0) (by decide) * el y (sub y hy) = el (neg4 y) (sub' y hy) from
          Subtype.ext (Units.ext (half_mul (neg_omega y hy)))] at this
  have card : Nat.card H = 12 := by
    have := H.card_mul_index
    rw [h, card_G] at this
    omega
  let f : {x // x ∈ seventeen} → H := fun x => ⟨el x.1 (mem x.1 x.2).1, (mem x.1 x.2).2⟩
  have inj : Function.Injective f := fun x y h => Subtype.ext (half_injective
    (congrArg (fun g : H => g.1.1.1) h))
  have := Nat.card_le_card_of_injective f inj
  rw [card, card_list seventeen (by decide +kernel)] at this
  revert this; decide

/-- `grp.induction.false-monomial.witness`. The group of the twenty-four quaternions is solvable,
its representation on the quaternions is irreducible of degree `2`, and it is not induced from a
representation of degree `1` of a subgroup. -/
theorem witness : Nat.card G = 24 ∧ Group.IsSolvable G ∧ Representation.IsIrreducible ρ ∧ finrank ℂ S = 2 ∧
    ∀ (H : Subgroup G) (L : Representation ℂ H ℂ), IsEmpty (ρ.Equiv (coind H.subtype L)) := by
  refine ⟨card_G, solvable, irreducible, dim_S, fun H L => ⟨fun e => no_index_two H ?_⟩⟩
  have h1 := congrFun (char_iso e) 1
  rw [char_one, dim_S, coind_character, ind_one _ H.subtype_injective, char_one, finrank_self,
    ← H.card_mul_index] at h1
  have hc : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  push_cast at h1
  rw [inv_mul_cancel_left₀ hc, mul_one] at h1
  exact_mod_cast h1.symm

/-- `grp.induction.false-monomial` is false: not every irreducible representation of a finite
solvable group is induced from a representation of degree `1`. -/
theorem refuted : ¬ ∀ (Γ : Type) [Group Γ] [Finite Γ] [Group.IsSolvable Γ] (V : Type) [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (σ : Representation ℂ Γ V) [IsIrreducible σ],
    ∃ (H : Subgroup Γ) (L : Representation ℂ H ℂ), Nonempty (σ.Equiv (coind H.subtype L)) := by
  intro h
  obtain ⟨H, L, ⟨e⟩⟩ := h G S ρ
  exact (witness.2.2.2.2 H L).false e

end Arche.Lessons.Induction.FalseMonomial
