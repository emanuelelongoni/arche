import Mathlib

namespace Arche.Lessons.Cosets.ProductFormulaOrbit

open scoped Pointwise

variable {G : Type*} [Group G] {H K : Subgroup G}

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k`, step 1. -/
@[instance_reducible]
def productAction (H K : Subgroup G) : MulAction (H × K) G where
  smul p g := (p.1 : G) * g * (p.2 : G)⁻¹
  one_smul g := by change 1 * g * (1 : G)⁻¹ = g; simp
  mul_smul p q g := by
    change ((p.1 : G) * q.1) * g * ((p.2 : G) * q.2)⁻¹ =
      (p.1 : G) * ((q.1 : G) * g * (q.2 : G)⁻¹) * (p.2 : G)⁻¹
    group

attribute [local instance] productAction

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k`, step 2. -/
theorem orbitOne (H K : Subgroup G) :
    MulAction.orbit (H × K) (1 : G) = (H : Set G) * (K : Set G) := by
  ext g
  constructor
  · rintro ⟨p, hp⟩
    change (p.1 : G) * 1 * (p.2 : G)⁻¹ = g at hp
    exact Set.mem_mul.mpr ⟨p.1, p.1.property, (p.2 : G)⁻¹, K.inv_mem p.2.property,
      by simpa only [mul_one] using hp⟩
  · intro hg
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hg
    refine ⟨(⟨h, hh⟩, (⟨k, hk⟩ : K)⁻¹), ?_⟩
    change h * 1 * k⁻¹⁻¹ = h * k
    simp

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k`, step 3. -/
def diagonal (x : ↥(H ⊓ K)) : H × K :=
  (⟨x, x.property.1⟩, ⟨x, x.property.2⟩)

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k`, step 3. -/
theorem memStabilizer (p : H × K) :
    p ∈ MulAction.stabilizer (H × K) (1 : G) ↔ (p.1 : G) = p.2 := by
  change (p.1 : G) * 1 * (p.2 : G)⁻¹ = 1 ↔ _
  rw [mul_one, mul_inv_eq_one]

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k`, step 3. -/
def stabilizerEquiv (H K : Subgroup G) :
    ↥(H ⊓ K) ≃ ↥(MulAction.stabilizer (H × K) (1 : G)) where
  toFun x := ⟨diagonal x, (memStabilizer _).mpr rfl⟩
  invFun p := ⟨p.val.1, p.val.1.property, ((memStabilizer _).mp p.property).symm ▸ p.val.2.property⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext ((memStabilizer _).mp p.property)))

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k`, step 3 as a set equality. -/
theorem stabilizerDiagonal (H K : Subgroup G) :
    (MulAction.stabilizer (H × K) (1 : G) : Set (H × K)) = Set.range (diagonal (H := H) (K := K)) := by
  ext p
  constructor
  · intro hp
    let q : ↥(MulAction.stabilizer (H × K) (1 : G)) := ⟨p, hp⟩
    exact ⟨(stabilizerEquiv H K).symm q,
      congrArg Subtype.val ((stabilizerEquiv H K).apply_symm_apply q)⟩
  · rintro ⟨x, rfl⟩
    exact ((stabilizerEquiv H K) x).property

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k`, steps 1–4.
Uses the cross-multiplied form of the final count. -/
theorem productCard (H K : Subgroup G) [Finite H] [Finite K] :
    Nat.card ↥((H : Set G) * (K : Set G)) * Nat.card ↥(H ⊓ K) =
      Nat.card H * Nat.card K := by
  classical
  let : Fintype (H × K) := Fintype.ofFinite _
  let : Finite ↥(MulAction.orbit (H × K) (1 : G)) :=
    Finite.of_surjective (fun p : H × K => (⟨p • (1 : G), p, rfl⟩ :
      ↥(MulAction.orbit (H × K) (1 : G)))) (fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩)
  let : Fintype ↥(MulAction.orbit (H × K) (1 : G)) := Fintype.ofFinite _
  let : Fintype ↥(MulAction.stabilizer (H × K) (1 : G)) := Fintype.ofFinite _
  rw [← orbitOne H K, Nat.card_congr (stabilizerEquiv H K)]
  simpa only [← Nat.card_eq_fintype_card, Nat.card_prod] using
    (MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := H × K) (1 : G))

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison`. -/
def mu (p : H × K) : G := (p.1 : G) * p.2

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison`. -/
def pi (p : H × K) : G := p • (1 : G)

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison`. -/
def J : H × K ≃ H × K where
  toFun p := (p.1, p.2⁻¹)
  invFun p := (p.1, p.2⁻¹)
  left_inv _ := Prod.ext rfl (inv_inv _)
  right_inv _ := Prod.ext rfl (inv_inv _)

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison`. -/
theorem muComp : (mu : H × K → G) = pi ∘ J := by
  funext p
  change (p.1 : G) * p.2 = p.1 * 1 * ((p.2 : G)⁻¹)⁻¹
  simp

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison`.
Transport the fibre via J and solve for the stabiliser element by left division. -/
theorem imageFibre (p : H × K) :
    J '' {q | mu q = mu p} =
      (fun d : H × K => J p * d) '' (MulAction.stabilizer (H × K) (1 : G) : Set (H × K)) := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    change mu r = mu p at hr
    rw [muComp] at hr
    refine ⟨(J p)⁻¹ * J r, ?_, by simp⟩
    change ((J p)⁻¹ * J r) • (1 : G) = 1
    rw [mul_smul]
    change (J p)⁻¹ • pi (J r) = 1
    rw [show pi (J r) = pi (J p) from hr]
    exact inv_smul_smul _ _
  · rintro ⟨d, hd, rfl⟩
    refine ⟨J.symm (J p * d), ?_, J.apply_symm_apply _⟩
    change mu (J.symm (J p * d)) = mu p
    rw [muComp]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    change (J p * d) • (1 : G) = J p • (1 : G)
    rw [mul_smul, show d • (1 : G) = 1 from hd]

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison`. -/
theorem unitFibreClosed (H K : Subgroup G) :
    (∀ p q : H × K, mu p = 1 → mu q = 1 → mu (p * q) = 1) ↔
      ∀ x y : ↥(H ⊓ K), Commute x y := by
  have unit (p : H × K) : mu p = 1 ↔ (p.2 : G) = (p.1 : G)⁻¹ :=
    ⟨fun h => eq_inv_of_mul_eq_one_right h, fun h => by simp [mu, h]⟩
  constructor
  · intro closed x y
    let a : H × K := ((diagonal x).1, (diagonal x).2⁻¹)
    let b : H × K := ((diagonal y).1, (diagonal y).2⁻¹)
    have eq := (unit _).mp (closed a b ((unit a).mpr rfl) ((unit b).mpr rfl))
    change (x : G)⁻¹ * (y : G)⁻¹ = ((x : G) * y)⁻¹ at eq
    rw [← mul_inv_rev] at eq
    exact Subtype.ext (inv_injective eq).symm
  · intro comm p q hp hq
    have ep := (unit p).mp hp
    have eq := (unit q).mp hq
    let x : ↥(H ⊓ K) := ⟨p.1, p.1.property, by rw [← inv_inv (p.1 : G), ← ep]; exact K.inv_mem p.2.property⟩
    let y : ↥(H ⊓ K) := ⟨q.1, q.1.property, by rw [← inv_inv (q.1 : G), ← eq]; exact K.inv_mem q.2.property⟩
    have xy : (p.1 : G) * q.1 = q.1 * p.1 := congrArg Subtype.val (comm x y).eq
    apply (unit _).mpr
    change (p.2 : G) * q.2 = ((p.1 : G) * q.1)⁻¹
    rw [ep, eq, xy, mul_inv_rev]

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison`.
J preserves identity by definition, so multiplicativity characterises being a homomorphism. -/
theorem JMultiplicative (H K : Subgroup G) :
    (∀ p q : H × K, J (p * q) = J p * J q) ↔ ∀ x y : K, Commute x y := by
  constructor
  · intro h x y
    have eq := congrArg Prod.snd (h (1, x) (1, y))
    change (x * y)⁻¹ = x⁻¹ * y⁻¹ at eq
    rw [← mul_inv_rev] at eq
    exact inv_injective eq
  · intro h p q
    refine Prod.ext ?_ ?_
    · rfl
    · change (p.2 * q.2)⁻¹ = p.2⁻¹ * q.2⁻¹
      rw [(h p.2 q.2).eq, mul_inv_rev]

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k.comparison`, all four claims. -/
theorem comparison (H K : Subgroup G) :
    (mu : H × K → G) = pi ∘ J ∧
    (∀ p : H × K, J '' {q | mu q = mu p} =
      (fun d : H × K => J p * d) '' (MulAction.stabilizer (H × K) (1 : G) : Set (H × K))) ∧
    ((∀ p q : H × K, mu p = 1 → mu q = 1 → mu (p * q) = 1) ↔
      ∀ x y : ↥(H ⊓ K), Commute x y) ∧
    ((∀ p q : H × K, J (p * q) = J p * J q) ↔ ∀ x y : K, Commute x y) :=
  ⟨muComp, imageFibre, unitFibreClosed H K, JMultiplicative H K⟩

/-- `grp.cosets.product-formula.proof-orbit-of-h-times-k`.
The division formula and its trivial-intersection consequence. -/
theorem finiteCount (H K : Subgroup G) [Finite H] [Finite K] :
    Nat.card ↥((H : Set G) * (K : Set G)) =
      (Nat.card H * Nat.card K) / Nat.card ↥(H ⊓ K) ∧
    (H ⊓ K = ⊥ → Nat.card ↥((H : Set G) * (K : Set G)) = Nat.card H * Nat.card K) := by
  let : Finite ↥(H ⊓ K) := Finite.of_injective
    (fun x => (⟨x, x.property.1⟩ : H)) (fun _ _ h => Subtype.ext (congrArg (fun z : H => (z : G)) h))
  have card := productCard H K
  constructor
  · rw [← card, Nat.mul_div_cancel _ Nat.card_pos]
  · intro trivial
    simpa [trivial] using card


end Arche.Lessons.Cosets.ProductFormulaOrbit
