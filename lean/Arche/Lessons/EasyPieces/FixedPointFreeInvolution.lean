import Mathlib

/-! Certificate of `x.grp.homs.homomorphisms.16.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.FixedPointFreeInvolution

universe u

/-- Step 1: the map `x ↦ x⁻¹ * α x` is injective. -/
private lemma phi_injective {G : Type u} [Group G] (α : MulAut G)
    (hfix : ∀ x : G, α x = x → x = 1) :
    Function.Injective (fun x : G => x⁻¹ * α x) := by
  intro x y hxy
  change x⁻¹ * α x = y⁻¹ * α y at hxy
  have h : y * x⁻¹ = α (y * x⁻¹) := by
    have h1 : y * x⁻¹ = α y * (α x)⁻¹ := by
      calc
        y * x⁻¹ = y * (x⁻¹ * α x) * (α x)⁻¹ := by group
        _ = y * (y⁻¹ * α y) * (α x)⁻¹ := by rw [hxy]
        _ = α y * (α x)⁻¹ := by group
    calc
      y * x⁻¹ = α y * (α x)⁻¹ := h1
      _ = α y * α x⁻¹ := by rw [← α.map_inv x]
      _ = α (y * x⁻¹) := by rw [α.map_mul]
  have h1 : y * x⁻¹ = 1 := hfix _ h.symm
  have hyx : y = x := by
    calc
      y = y * x⁻¹ * x := by group
      _ = 1 * x := by rw [h1]
      _ = x := one_mul x
  exact hyx.symm

/-- Step 2: the map `x ↦ x⁻¹ * α x` is surjective. -/
private lemma phi_surjective {G : Type u} [Group G] [Finite G] (α : MulAut G)
    (hfix : ∀ x : G, α x = x → x = 1) :
    Function.Surjective (fun x : G => x⁻¹ * α x) :=
  Finite.injective_iff_surjective.mp (phi_injective α hfix)

/-- Step 3: `α` is inversion. -/
private lemma alpha_eq_inv {G : Type u} [Group G] [Finite G] (α : MulAut G)
    (hα2 : ∀ x : G, α (α x) = x)
    (hfix : ∀ x : G, α x = x → x = 1) :
    ∀ g : G, α g = g⁻¹ := by
  intro g
  obtain ⟨x, hx⟩ := phi_surjective α hfix g
  rw [← hx]
  calc
    α (x⁻¹ * α x) = α x⁻¹ * α (α x) := by rw [α.map_mul]
    _ = (α x)⁻¹ * x := by rw [α.map_inv, hα2 x]
    _ = (x⁻¹ * α x)⁻¹ := by group

/-- Step 4: `α` being a homomorphism and inversion forces commutativity. -/
private lemma isMulCommutative_of_alpha {G : Type u} [Group G] [Finite G]
    (α : MulAut G) (hα2 : ∀ x : G, α (α x) = x)
    (hfix : ∀ x : G, α x = x → x = 1) :
    IsMulCommutative G := by
  apply IsMulCommutative.of_comm
  intro x y
  have hinv := alpha_eq_inv α hα2 hfix
  have h : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
    have h1 : α (x * y) = α x * α y := by rw [α.map_mul]
    rwa [hinv (x * y), hinv x, hinv y] at h1
  have h' : (x * y)⁻¹ = (y * x)⁻¹ := by
    rw [h]
    group
  exact inv_injective h'

/-- Step 5: `G` has odd order. -/
private lemma odd_card_of_alpha {G : Type u} [Group G] [Finite G] (α : MulAut G)
    (hα2 : ∀ x : G, α (α x) = x)
    (hfix : ∀ x : G, α x = x → x = 1) :
    Odd (Nat.card G) := by
  rw [← Nat.not_even_iff_odd]
  intro heven
  have hdvd : 2 ∣ Nat.card G := even_iff_two_dvd.mp heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  have hpow : g ^ 2 = 1 := by
    rw [← hg]
    exact pow_orderOf_eq_one g
  have hgg : g * g = 1 := by simpa [sq] using hpow
  have hg_inv : g⁻¹ = g := (eq_inv_of_mul_eq_one_right hgg).symm
  have hfixed : α g = g := by
    rw [alpha_eq_inv α hα2 hfix g, hg_inv]
  have hg1 : g = 1 := hfix g hfixed
  have horder : orderOf g = 1 := by rw [hg1, orderOf_one]
  rw [hg] at horder
  exact absurd horder (by norm_num)

theorem main (G : Type u) [Group G] [Finite G] (α : MulAut G)
    (hα2 : ∀ x : G, α (α x) = x)
    (hfix : ∀ x : G, α x = x → x = 1) :
    (∀ x : G, α x = x⁻¹) ∧ IsMulCommutative G ∧ Odd (Nat.card G) :=
  ⟨alpha_eq_inv α hα2 hfix,
    isMulCommutative_of_alpha α hα2 hfix,
    odd_card_of_alpha α hα2 hfix⟩

end Arche.Lessons.EasyPieces.FixedPointFreeInvolution
