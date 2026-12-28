import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Problems

theorem exponentThree (G : Type*) [Group G] [Finite G] (h : ∀ x : G, x ^ 3 = 1) :
    ∃ k : ℕ, Nat.card G = 3 ^ k := by
  have hp : IsPGroup 3 G := fun x => ⟨1, by simpa using h x⟩
  exact hp.exists_card_eq

private theorem alike (G : Type*) [Group G] [Finite G] (hg : 1 < Nat.card G)
    (n : ℕ) (h : ∀ x : G, x ≠ 1 → orderOf x = n) :
    n.Prime ∧ ∃ k : ℕ, Nat.card G = n ^ k := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have he : p = n := hx.symm.trans (h x (orderOf_eq_prime_iff.mp hx).2)
  subst n
  refine ⟨hp, IsPGroup.iff_card.mp ?_⟩
  intro y
  refine ⟨1, ?_⟩
  by_cases e : y = 1
  · simp [e]
  rw [pow_one, ← h y e, pow_orderOf_eq_one]

/-- An alternating central term makes powers componentwise multiples. -/
@[ext] structure Triple (p : ℕ) where
  x : ZMod p
  y : ZMod p
  z : ZMod p

namespace Triple
variable {p : ℕ}

instance : One (Triple p) := ⟨⟨0, 0, 0⟩⟩
instance : Mul (Triple p) :=
  ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + (a.x*b.y - a.y*b.x)⟩⟩
instance : Inv (Triple p) := ⟨fun a => ⟨-a.x, -a.y, -a.z⟩⟩

lemma one_def : (1 : Triple p) = ⟨0, 0, 0⟩ := rfl
lemma inv_def (a : Triple p) : a⁻¹ = ⟨-a.x, -a.y, -a.z⟩ := rfl
lemma mul_def (a b : Triple p) :
    a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + (a.x*b.y - a.y*b.x)⟩ := rfl

instance : Group (Triple p) where
  mul_assoc a b c := by ext <;> simp only [mul_def] <;> ring
  one_mul a := by ext <;> simp [mul_def, one_def]
  mul_one a := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel a := by ext <;> simp only [mul_def, inv_def, one_def] <;> ring

lemma power (a : Triple p) (n : ℕ) :
    a ^ n = ⟨n*a.x, n*a.y, n*a.z⟩ := by
  induction n with
  | zero => rw [pow_zero]; simp; rfl
  | succ n ih =>
    rw [pow_succ, ih]
    change Triple.mk (_ + _) (_ + _) (_ + _ + (_ - _)) = _
    ext <;> dsimp <;> push_cast <;> ring

def equiv (p : ℕ) : Triple p ≃ ZMod p × ZMod p × ZMod p where
  toFun a := (a.x, a.y, a.z)
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Triple

def Example (p : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ Nat.card G = p ^ 3 ∧
    (∃ x y : G, x * y ≠ y * x) ∧ ∀ x : G, x ≠ 1 → orderOf x = p

private theorem oddExample (p : ℕ) (hp : p.Prime) (ho : Odd p) : Example p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Triple p, inferInstance, Finite.of_equiv _ (Triple.equiv p).symm, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (Triple.equiv p), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
    ring
  · refine ⟨⟨1,0,0⟩, ⟨0,1,0⟩, fun h => ?_⟩
    have hz := congrArg Triple.z h
    change (0:ZMod p) + 0 + (1*1 - 0*0) = 0 + 0 + (0*0 - 1*1) at hz
    have he : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hz
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp he)
    have ht := hp.two_le
    have heq : p = 2 := by omega
    obtain ⟨k, hk⟩ := ho
    omega
  · intro x hx
    apply orderOf_eq_prime _ hx
    rw [Triple.power]
    simp
    rfl

private theorem powerMap (G : Type*) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) :
    Function.Injective (fun x : G => x ^ p) ↔ ¬ p ∣ Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hi hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨hx1, hx2⟩ := orderOf_eq_prime_iff.mp hx
    exact hx2 (hi (hx1.trans (one_pow p).symm))
  · intro hd
    exact (powCoprime (hp.coprime_iff_not_dvd.mpr hd).symm).injective

theorem problems :
    (∀ (G : Type*) [Group G] [Finite G], 1 < Nat.card G → ∀ n : ℕ,
      (∀ x : G, x ≠ 1 → orderOf x = n) → n.Prime ∧ ∃ k : ℕ, Nat.card G = n ^ k) ∧
    (∀ p : ℕ, p.Prime → Odd p → Example p) ∧
    (∀ (G : Type*) [Group G] [Finite G], ∀ p : ℕ, p.Prime →
      (Function.Injective (fun x : G => x ^ p) ↔ ¬ p ∣ Nat.card G)) :=
  ⟨alike, oddExample, powerMap⟩

end Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Problems
