import Mathlib
noncomputable section
namespace Arche.Lessons.Cohomology.Multiplier

abbrev U := ℂˣ
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

def Z (G : Type*) [Group G] : Subgroup (G → G → U) where
  carrier := {a | ∀ g h k, a g h * a (g*h) k = a h k * a g (h*k)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb g h k
    simp only [Pi.mul_apply]
    rw [mul_mul_mul_comm, ha g h k, hb g h k, mul_mul_mul_comm]
  inv_mem' := by
    intro a ha g h k
    simp only [Pi.inv_apply, ← mul_inv, ha g h k]

def d : (G → U) →* Z G where
  toFun c := ⟨fun g h => c g * c h / c (g*h), by
    intro g h k
    simp only [mul_assoc g h k]
    apply Units.ext; simp; field_simp⟩
  map_one' := by ext; simp
  map_mul' := by intros; apply Subtype.ext; funext g h; apply Units.ext; simp; field_simp

abbrev H (G : Type*) [Group G] := Z G ⧸ (d (G := G)).range
abbrev q := QuotientGroup.mk' (d (G := G)).range

def factor (r : G → V →ₗ[ℂ] V) (a : G → G → U) :=
  ∀ g h v, r g (r h v) = (a g h : ℂ) • r (g*h) v

/-- grp.cohomology.multiplier.proof (a), associativity. -/
theorem assoc [Nontrivial V] {r : G → V →ₗ[ℂ] V} (hr : ∀ g, Function.Bijective (r g))
    {a : G → G → U} (h : factor r a) : a ∈ Z G := by
  intro x y z
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨w,rw'⟩ := (hr (x*(y*z))).surjective v
  have e : r x (r y (r z w)) = r x (r y (r z w)) := rfl
  apply Units.ext
  apply smul_left_injective ℂ hv
  simp only [Units.val_mul, mul_smul]
  conv_lhs at e => rw [h x y, h, mul_assoc, rw']
  conv_rhs at e => rw [h y z, map_smul, h, rw']
  exact e

def regular (a : G → G → U) (x : G) : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun v y := a x (x⁻¹*y) * v (x⁻¹*y)
  map_add' := by intros; funext; simp [mul_add]
  map_smul' := by intros; funext; simp; ring

/-- grp.cohomology.multiplier.proof (a), twisted left translation. -/
theorem realization (a : Z G) :
    (∀ g, Function.Bijective (regular a.val g)) ∧ factor (regular a.val) a.val := by
  constructor
  · intro g
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun v y => v (g*y) / (a.val g y : ℂ), ?_, ?_⟩
    · intro v; funext y; simp [regular]
    · intro v; funext y; simp [regular]; field_simp
  · intro x y v
    funext z
    obtain ⟨k,rfl⟩ := (Equiv.mulLeft (x*y)).surjective z
    have e := congrArg Units.val (a.property x y k)
    simp only [Units.val_mul] at e
    simp [regular, mul_assoc]
    linear_combination -v k * e

def scale (c : G → U) (r : G → V →ₗ[ℂ] V) (x : G) := (c x : ℂ) • r x

lemma changeFactor {r : G → V →ₗ[ℂ] V} {a : Z G} (h : factor r a.val) (c : G → U) :
    factor (scale c r) (d c * a).val := by
  intro x y v
  simp [scale, d, h x y, smul_smul]
  congr 1
  field_simp

/-- grp.cohomology.multiplier.proof (a), obstruction to rescaling. -/
theorem rescale [Nontrivial V] {r : G → V →ₗ[ℂ] V} (hr : ∀ g, Function.Bijective (r g))
    {a : Z G} (h : factor r a.val) :
    (∃ c, factor (scale c r) 1) ↔ q a = 1 := by
  rw [show q a = 1 ↔ a ∈ d.range from QuotientGroup.eq_one_iff _]
  constructor
  · rintro ⟨c,hc⟩
    have e : d c * a = 1 := by
      apply Subtype.ext
      funext x y
      obtain ⟨v,hv⟩ := exists_ne (0 : V)
      obtain ⟨w,hw⟩ := (hr (x*y)).surjective v
      apply Units.ext
      have nz : scale c r (x*y) w ≠ 0 := by simp [scale, hw, hv]
      apply smul_left_injective ℂ nz
      exact (changeFactor h c x y w).symm.trans (hc x y w)
    exact ⟨c⁻¹, by rw [map_inv, inv_eq_of_mul_eq_one_right e]⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c⁻¹, by simpa using changeFactor h c⁻¹⟩

variable [Fintype G]
lemma power (a : Z G) : ∃ c : G → U, a ^ Fintype.card G = d c := by
  refine ⟨fun g => ∏ k, a.val g k, ?_⟩
  apply Subtype.ext
  funext g h
  change a.val g h ^ Fintype.card G = _ * _ / _
  apply (eq_div_iff_mul_eq').mpr
  have t := Finset.prod_congr (s₁ := Finset.univ) rfl (fun k _ => a.property g h k)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at t
  have e : (∏ x, a.val g (h*x)) = ∏ x, a.val g x := Equiv.prod_comp (Equiv.mulLeft h) (a.val g)
  rw [e] at t
  exact t.trans (mul_comm ..)

lemma roots (x : U) {n : ℕ} (hn : 0 < n) : ∃ y : U, y^n = x := by
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hn
  have hz : z ≠ 0 := by
    intro e
    rw [e, zero_pow hn.ne'] at h
    exact x.ne_zero h.symm
  exact ⟨Units.mk0 z hz, Units.ext (by simpa using h)⟩

/-- grp.cohomology.multiplier.proof (b), reduction to roots of unity. -/
theorem finiteClasses (G : Type*) [Group G] [Fintype G] :
    (∀ x : H G, ∃ a : Z G, q a = x ∧ ∀ g h, a.val g h ^ Fintype.card G = 1) ∧
    Finite (H G) := by
  suffices r : ∀ x : H G, ∃ a : Z G, q a = x ∧ ∀ g h, a.val g h ^ Fintype.card G = 1 by
    refine ⟨r, ?_⟩
    choose a ha hr using r
    let j : H G → G → G → rootsOfUnity (Fintype.card G) ℂ :=
      fun x g h => ⟨(a x).val g h, (mem_rootsOfUnity ..).mpr (hr x g h)⟩
    apply Finite.of_injective j
    intro x y e
    have t : a x = a y := Subtype.ext (funext fun g => funext fun h =>
      congrArg Subtype.val (congrFun (congrFun e g) h))
    exact (ha x).symm.trans ((congrArg q t).trans (ha y))
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨c,hc⟩ := power a
  choose b hb using fun g => roots (c g) (Fintype.card_pos (α := G))
  refine ⟨a / d b, ?_, ?_⟩
  · have e : q (d b) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
    rw [map_div,e,div_one]
  · have e : (a / d b)^Fintype.card G = 1 := by
      rw [div_pow, hc, ← map_pow, show b ^ Fintype.card G = c from funext hb, div_self']
    exact fun g h => congrArg (fun z : Z G => z.val g h) e

abbrev K := Multiplicative (ZMod 2 × ZMod 2)
abbrev X : K := .ofAdd (1,0)
abbrev Y : K := .ofAdd (0,1)

def pauli (g : K) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v :=
    let w := if g.toAdd.2 = 0 then v.2 else -v.2
    if g.toAdd.1 = 0 then (v.1,w) else (w,v.1)
  map_add' := by intros; simp only; split_ifs <;> ext <;> simp [add_comm]
  map_smul' := by intros; simp only; split_ifs <;> ext <;> simp

def sign (g h : K) : U := if g.toAdd.2 = 1 ∧ h.toAdd.1 = 1 then -1 else 1

lemma four : ∀ g : K, g = 1 ∨ g = X ∨ g = Y ∨ g = X*Y := by decide

lemma projective : factor pauli sign := by
  intro g h v
  rcases four g with rfl|rfl|rfl|rfl <;> rcases four h with rfl|rfl|rfl|rfl <;>
    simp [pauli, sign, X, Y, show (1 : ZMod 2) + 1 = 0 by decide]
  rfl

lemma invertible (g : K) : Function.Bijective (pauli g) := by
  have e : ∀ v, pauli g (pauli g v) = (sign g g : ℂ) • v := by
    intro v
    rw [projective g g, show g*g = 1 from (by revert g; decide)]
    rfl
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun v => (sign g g : ℂ)⁻¹ • pauli g v, ?_, ?_⟩
  · intro v; simp [e, smul_smul]
  · intro v; simp [map_smul, e, smul_smul]

/-- grp.cohomology.multiplier.proof (c), the two generators anticommute,
whereas any coboundary on this group is symmetric. -/
theorem pauliClass : Nontrivial (H K) := by
  let a : Z K := ⟨sign, assoc invertible projective⟩
  refine ⟨q a, 1, fun h => ?_⟩
  obtain ⟨c,hc⟩ := (QuotientGroup.eq_one_iff (N := (d (G := K)).range) a).mp h
  have e : sign X Y = sign Y X := by
    change a.val X Y = a.val Y X
    rw [← hc]
    simp [d, mul_comm X Y, mul_comm (c X) (c Y)]
  have t := congrArg Units.val e
  norm_num [sign,X,Y] at t

/-- grp.cohomology.multiplier.proof. Factor sets, their obstruction,
finite root-valued representatives and the nontrivial Pauli class. -/
theorem multiplier (G : Type*) [Group G] [Fintype G] :
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
      (r : G → V →ₗ[ℂ] V), (∀ g, Function.Bijective (r g)) →
      ∀ a, factor r a → a ∈ Z G) ∧
    (∀ a : Z G, (∀ g, Function.Bijective (regular a.val g)) ∧
      factor (regular a.val) a.val) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
      (r : G → V →ₗ[ℂ] V), (∀ g, Function.Bijective (r g)) →
      ∀ a : Z G, factor r a.val →
      (∀ c, factor (scale c r) (d c * a).val) ∧
      ((∃ c, factor (scale c r) 1) ↔ q a = 1)) ∧
    ((∀ x : H G, ∃ a : Z G, q a = x ∧ ∀ g h, a.val g h ^ Fintype.card G = 1) ∧
      Finite (H G)) ∧ Nontrivial (H K) := by
  refine ⟨?_,realization,?_,finiteClasses G,pauliClass⟩
  · intro V _ _ _ r hr a h
    exact assoc hr h
  · intro V _ _ _ r hr a h
    exact ⟨changeFactor h,rescale hr h⟩
