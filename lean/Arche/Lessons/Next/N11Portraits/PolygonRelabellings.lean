import Arche.Lessons.Next.N11Portraits.PolygonGroup

/-!
# The relabellings of a polygon
-/

namespace Arche.Lessons.Next.N11Portraits.PolygonRelabellings

open Equiv Arche.Lessons.Next.N11Portraits.PolygonGroup

variable {n : ℕ}

/-- A relabelling: `π D_n π⁻¹ = D_n`. -/
def Relabelling (π : Perm (ZMod n)) : Prop :=
  (polygonGroup n).map (MulAut.conj π).toMonoidHom = polygonGroup n

/-- The automorphism `g ↦ π g π⁻¹` that a relabelling gives. -/
def autOf (π : {π : Perm (ZMod n) // Relabelling π}) : MulAut (polygonGroup n) :=
  ((MulAut.conj π.1).subgroupMap (polygonGroup n)).trans (MulEquiv.subgroupCongr π.2)

theorem autOf_apply (π : {π : Perm (ZMod n) // Relabelling π}) (g : polygonGroup n) :
    (autOf π g : Perm (ZMod n)) = π.1 * g * π.1⁻¹ := rfl

/-- The map `x ↦ ax + b` for a unit `a`. -/
def affine (a : (ZMod n)ˣ) (b : ZMod n) : Perm (ZMod n) where
  toFun x := a * x + b
  invFun y := ↑a⁻¹ * (y - b)
  left_inv x := by simp
  right_inv y := by simp

@[simp] theorem affine_apply (a : (ZMod n)ˣ) (b x : ZMod n) : affine a b x = a * x + b := rfl

theorem affine_injective :
    Function.Injective fun p : (ZMod n)ˣ × ZMod n => affine p.1 p.2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h0 := Equiv.congr_fun h 0
  have h1 := Equiv.congr_fun h 1
  simp only [affine_apply, mul_zero, zero_add, mul_one] at h0 h1
  exact Prod.ext (Units.ext (by linear_combination h1 - h0)) h0

/-- Step 1, the calculation, for `x ↦ x + c`. -/
theorem conj_turn (a : (ZMod n)ˣ) (b c : ZMod n) :
    affine a b * turn c * (affine a b)⁻¹ = turn ((a : ZMod n) * c) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun x => ?_
  simp only [Perm.mul_apply, turn_apply, affine_apply]; ring

/-- Step 1, the calculation, for `x ↦ -x + c`. -/
theorem conj_reflect (a : (ZMod n)ˣ) (b c : ZMod n) :
    affine a b * reflect c * (affine a b)⁻¹ = reflect ((a : ZMod n) * c + 2 * b) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun x => ?_
  simp only [Perm.mul_apply, reflect_apply, affine_apply]; ring

/-- Step 1: the maps `x ↦ ax + b` are relabellings. -/
theorem relabelling_affine (hn : 3 ≤ n) (a : (ZMod n)ˣ) (b : ZMod n) :
    Relabelling (affine a b) := by
  have : NeZero n := ⟨by omega⟩
  refine Subgroup.eq_of_le_of_card_ge ?_ (le_of_eq ?_)
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨c, rfl | rfl⟩ := mem_iff.mp hg
    · change affine a b * turn c * (affine a b)⁻¹ ∈ _
      rw [conj_turn]; exact turn_mem _
    · change affine a b * reflect c * (affine a b)⁻¹ ∈ _
      rw [conj_reflect]; exact reflect_mem _
  · exact Nat.card_congr ((polygonGroup n).equivMapOfInjective _
      (MulAut.conj (affine a b)).injective).toEquiv

/-- A turn of order `n` is the turn by a unit. -/
theorem isUnit_of_orderOf (hn : 3 ≤ n) {a : ZMod n} (h : orderOf (turn a) = n) : IsUnit a := by
  have : NeZero n := ⟨by omega⟩
  have hinj : Function.Injective fun x : ZMod n => a * x := by
    refine (injective_iff_map_eq_zero (AddMonoidHom.mulLeft a)).mpr fun x hx => ?_
    have hx : a * x = 0 := hx
    have h1 : turn a ^ x.val = 1 := by
      rw [turn_pow, ZMod.natCast_zmod_val, mul_comm, hx, turn_zero]
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [h] at h2
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h2
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj 1
  exact IsUnit.of_mul_eq_one x hx

/-- Step 2: there are no other relabellings. -/
theorem eq_affine (hn : 3 ≤ n) {π : Perm (ZMod n)} (h : Relabelling π) :
    ∃ a b, π = affine a b := by
  have : NeZero n := ⟨by omega⟩
  have hmem : π * turn 1 * π⁻¹ ∈ polygonGroup n := by
    have : MulAut.conj π (turn 1) ∈ (polygonGroup n).map (MulAut.conj π).toMonoidHom :=
      ⟨turn 1, turn_mem 1, rfl⟩
    rw [h] at this
    exact this
  have hord : orderOf (π * turn 1 * π⁻¹) = n :=
    (MulEquiv.orderOf_eq (MulAut.conj π) (turn 1)).trans orderOf_turn_one
  obtain ⟨a, ha | ha⟩ := mem_iff.mp hmem
  · rw [ha] at hord
    obtain ⟨u, rfl⟩ := isUnit_of_orderOf hn hord
    have step : ∀ x, π (x + 1) = π x + u := fun x => by
      simpa using Equiv.congr_fun (mul_inv_eq_iff_eq_mul.mp ha) x
    refine ⟨u, π 0, Equiv.ext fun x => ?_⟩
    have all : ∀ k : ℕ, π k = u * k + π 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, step, ih]; ring
    simpa using all x.val
  · rw [ha, orderOf_reflect hn] at hord
    omega

theorem relabelling_iff (hn : 3 ≤ n) (π : Perm (ZMod n)) :
    Relabelling π ↔ ∃ (a : (ZMod n)ˣ) (b : ZMod n), ∀ x, π x = a * x + b :=
  ⟨fun h => by obtain ⟨a, b, rfl⟩ := eq_affine hn h; exact ⟨a, b, fun _ => rfl⟩,
   fun ⟨a, b, h⟩ => by
    rw [show π = affine a b from Equiv.ext h]; exact relabelling_affine hn a b⟩

/-- Step 3: `π` and `π'` give the same automorphism exactly if `π⁻¹π'` is `x ↦ x + b`
with `2b = 0`. -/
theorem autOf_eq_iff (hn : 3 ≤ n) (π π' : {π : Perm (ZMod n) // Relabelling π}) :
    autOf π = autOf π' ↔ ∃ b : ZMod n, π.1⁻¹ * π'.1 = turn b ∧ b + b = 0 := by
  have : NeZero n := ⟨by omega⟩
  -- the same automorphism exactly if `π⁻¹π'` commutes with every element of the group
  have hcomm : autOf π = autOf π' ↔
      ∀ g ∈ polygonGroup n, (π.1⁻¹ * π'.1) * g = g * (π.1⁻¹ * π'.1) := by
    constructor
    · intro h g hg
      have h1 : π.1 * g * π.1⁻¹ = π'.1 * g * π'.1⁻¹ :=
        congrArg Subtype.val (DFunLike.congr_fun h (⟨g, hg⟩ : polygonGroup n))
      calc π.1⁻¹ * π'.1 * g = π.1⁻¹ * (π'.1 * g * π'.1⁻¹) * π'.1 := by group
        _ = g * (π.1⁻¹ * π'.1) := by rw [← h1]; group
    · intro h
      refine MulEquiv.ext fun g => Subtype.ext ?_
      rw [autOf_apply, autOf_apply]
      calc π.1 * g * π.1⁻¹ = π.1 * (g * (π.1⁻¹ * π'.1)) * π'.1⁻¹ := by group
        _ = π'.1 * g * π'.1⁻¹ := by rw [← h g g.2]; group
  rw [hcomm]
  constructor
  · intro h
    -- it is a relabelling, so it has the form `x ↦ ax + b`
    obtain ⟨a, b, hab⟩ : ∃ a b, π.1⁻¹ * π'.1 = affine a b := by
      obtain ⟨a, b, h1⟩ := eq_affine hn π.2
      obtain ⟨c, d, h2⟩ := eq_affine hn π'.2
      refine ⟨a⁻¹ * c, ↑a⁻¹ * (d - b), ?_⟩
      rw [inv_mul_eq_iff_eq_mul, h1, h2]
      refine Equiv.ext fun x => ?_
      simp only [Perm.mul_apply, affine_apply, Units.val_mul]
      linear_combination (-(c : ZMod n) * x - d + b) * a.mul_inv
    rw [hab] at h ⊢
    have h1 := Equiv.congr_fun (h _ (turn_mem 1)) 0
    have h2 := Equiv.congr_fun (h _ (reflect_mem 0)) 0
    simp only [Perm.mul_apply, turn_apply, reflect_apply, affine_apply] at h1 h2
    have ha : (a : ZMod n) = 1 := by linear_combination h1
    refine ⟨b, Equiv.ext fun x => ?_, by linear_combination h2⟩
    rw [affine_apply, turn_apply, ha, one_mul]
  · rintro ⟨b, hb, h2⟩ g hg
    rw [hb]
    obtain ⟨c, rfl | rfl⟩ := mem_iff.mp hg
    · rw [turn_mul_turn, turn_mul_turn, add_comm]
    · rw [turn_mul_reflect, reflect_mul_turn]
      congr 1; linear_combination h2

/-- Step 3 for odd `n`. -/
theorem autOf_injective (hn : 3 ≤ n) (ho : Odd n) : Function.Injective (autOf (n := n)) := by
  intro π π' h
  obtain ⟨b, hb, h2⟩ := (autOf_eq_iff hn π π').mp h
  rw [eq_zero_of_add_self_odd ho h2, turn_zero] at hb
  exact Subtype.ext (inv_mul_eq_one.mp hb)

/-- Step 3 for even `n`: exactly two relabellings give one automorphism. -/
theorem fibre_even (hn : 3 ≤ n) (he : Even n) (π : {π : Perm (ZMod n) // Relabelling π}) :
    {π' | autOf π' = autOf π}.ncard = 2 := by
  have hrel : Relabelling (π.1 * turn ((n / 2 : ℕ) : ZMod n)) := by
    obtain ⟨a, b, h⟩ := eq_affine hn π.2
    rw [h, show affine a b * turn ((n / 2 : ℕ) : ZMod n) =
      affine a (a * (n / 2 : ℕ) + b) from Equiv.ext fun x => by
        simp only [Perm.mul_apply, turn_apply, affine_apply]; ring]
    exact relabelling_affine hn _ _
  have hne : π ≠ ⟨_, hrel⟩ := fun h => by
    have h := congrArg Subtype.val h
    rw [left_eq_mul, ← turn_zero] at h
    exact half_ne_zero hn (turn_injective h)
  rw [← Set.ncard_pair hne]
  congr 1
  ext π'
  rw [Set.mem_ofPred_eq, eq_comm, autOf_eq_iff hn, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb, h2⟩
    rcases (add_self_eq_zero_even hn he b).mp h2 with rfl | rfl
    · left; rw [turn_zero] at hb; exact (Subtype.ext (inv_mul_eq_one.mp hb)).symm
    · right; exact Subtype.ext (inv_mul_eq_iff_eq_mul.mp hb)
  · rintro (rfl | rfl)
    · exact ⟨0, by rw [inv_mul_cancel, turn_zero], add_zero 0⟩
    · exact ⟨_, inv_mul_cancel_left _ _, half_add_half he⟩

/-- Step 4: there are `n φ(n)` relabellings. -/
theorem card_relabelling (hn : 3 ≤ n) :
    Nat.card {π : Perm (ZMod n) // Relabelling π} = n * n.totient := by
  rw [← card_units_prod hn, Nat.card_congr (Equiv.ofInjective _ affine_injective)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun π => ?_)
  constructor
  · intro h; obtain ⟨a, b, rfl⟩ := eq_affine hn h; exact ⟨(a, b), rfl⟩
  · rintro ⟨p, rfl⟩; exact relabelling_affine hn _ _

/-- Step 4: every element of `D_n` is a relabelling, with `a = ±1`. -/
theorem relabelling_of_mem (hn : 3 ≤ n) {π : Perm (ZMod n)} (h : π ∈ polygonGroup n) :
    Relabelling π := by
  obtain ⟨b, h | h⟩ := h
  · exact (relabelling_iff hn π).mpr ⟨1, b, fun x => by rw [h]; simp⟩
  · exact (relabelling_iff hn π).mpr ⟨-1, b, fun x => by rw [h]; simp⟩

/-- Certifies `grp.portrait.polygon-relabellings.proof`. -/
theorem polygon_relabellings (hn : 3 ≤ n) :
    -- (a)
    (∀ π : Perm (ZMod n), Relabelling π ↔
      ∃ (a : (ZMod n)ˣ) (b : ZMod n), ∀ x, π x = a * x + b) ∧
    {π : Perm (ZMod n) | Relabelling π}.ncard = n * n.totient ∧
    {π : Perm (ZMod n) | Relabelling π ∧ π ∈ polygonGroup n}.ncard = 2 * n ∧
    -- (b)
    (Odd n → Function.Bijective (autOf (n := n)) ∧
      (Set.range (autOf (n := n))).ncard = n * n.totient) ∧
    -- (c)
    (Even n → (∀ α ∈ Set.range (autOf (n := n)), {π | autOf π = α}.ncard = 2) ∧
      2 * (Set.range (autOf (n := n))).ncard = n * n.totient ∧
      2 * (Set.range (autOf (n := n))).ncard = Nat.card (MulAut (polygonGroup n))) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨relabelling_iff hn, card_relabelling hn, ?_, fun ho => ?_, fun he => ?_⟩
  · rw [← card_polygonGroup hn]
    congr 1
    ext π
    exact ⟨fun h => h.2, fun h => ⟨relabelling_of_mem hn h, h⟩⟩
  · have hb : Function.Bijective (autOf (n := n)) :=
      (Nat.bijective_iff_injective_and_card _).mpr
        ⟨autOf_injective hn ho, by rw [card_relabelling hn, card_aut hn]⟩
    refine ⟨hb, ?_⟩
    rw [hb.surjective.range_eq, Set.ncard_univ, card_aut hn]
  · have h2 := card_eq_two_mul _ (fibre_even hn he)
    rw [card_relabelling hn] at h2
    refine ⟨?_, h2.symm, by rw [card_aut hn, h2]⟩
    rintro _ ⟨π, rfl⟩
    exact fibre_even hn he π

end Arche.Lessons.Next.N11Portraits.PolygonRelabellings
