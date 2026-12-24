import Arche.Lessons.HyperbolicGroups.Words

/-! `grp.hyperbolic.torsion`: finite subgroups of a hyperbolic group are small. -/

namespace Arche.Lessons.HyperbolicGroups.Torsion

open Arche.Lessons.HyperbolicGroups Words

variable {G I : Type*} [Group G] (S : Group.Generators G I)

/-- `r(x)`, the greatest distance from `x` to a point of `H`. -/
noncomputable def far (H : Finset G) (x : G) : ℕ := H.sup fun h => S.wordLength (x⁻¹ * h)

/-- The centres of `H` are the points where `r(x)` is least. -/
def Centre (H : Finset G) (x : G) : Prop := ∀ y, far S H x ≤ far S H y

lemma le_far {H : Finset G} (x : G) {h : G} (hh : h ∈ H) :
    S.wordLength (x⁻¹ * h) ≤ far S H x := Finset.le_sup (f := fun h => S.wordLength (x⁻¹ * h)) hh

/-- The values are natural numbers, so there is a least one. -/
lemma exists_centre (H : Finset G) : ∃ x, Centre S H x := by
  obtain ⟨x, _, hx⟩ := WellFounded.has_min (measure (far S H)).wf Set.univ ⟨1, trivial⟩
  exact ⟨x, fun y => not_lt.mp (hx y trivial)⟩

/-- Step 1: two centres have a distance of at most `4δ+1`. -/
theorem close {δ : ℝ} (hyp : Hyp (WordSpace S) δ) {H : Finset G} (ne : H.Nonempty) {x y : G}
    (hx : Centre S H x) (hy : Centre S H y) : (S.wordLength (x⁻¹ * y) : ℝ) ≤ 4 * δ + 1 := by
  set l := S.wordLength (x⁻¹ * y) with hl
  obtain ⟨u, w, uw, hu, hw⟩ := split S (x⁻¹ * y) (i := l / 2) (by omega)
  -- The point `m = xu` in the middle.
  have a : S.wordLength (x⁻¹ * (x * u)) = l / 2 := by rw [inv_mul_cancel_left, hu]
  have b : S.wordLength (y⁻¹ * (x * u)) = l - l / 2 := by
    rw [Words.flip, hl, ← hw]
    congr 1
    rw [mul_inv_rev, mul_assoc, ← uw]
    group
  obtain ⟨h, hh, e⟩ := Finset.exists_mem_eq_sup H ne fun h => S.wordLength ((x * u)⁻¹ * h)
  have c : far S H x ≤ S.wordLength ((x * u)⁻¹ * h) := (hx (x * u)).trans e.le
  have d := le_far S x hh
  have f := (le_far S y hh).trans (hy x)
  have i := four S hyp x y (x * u) h
  rw [a, b, ← hl] at i
  have p : 2 * ((l / 2 : ℕ) : ℝ) ≤ l + 1 := by norm_cast; omega
  have q : 2 * ((l - l / 2 : ℕ) : ℝ) ≤ l + 1 := by norm_cast; omega
  have m : max (((l / 2 : ℕ) : ℝ) + S.wordLength (y⁻¹ * h))
      (((l - l / 2 : ℕ) : ℝ) + S.wordLength (x⁻¹ * h)) ≤ (l + 1) / 2 + far S H x := by
    have d' : (S.wordLength (x⁻¹ * h) : ℝ) ≤ far S H x := Nat.cast_le.mpr d
    have f' : (S.wordLength (y⁻¹ * h) : ℝ) ≤ far S H x := Nat.cast_le.mpr f
    apply max_le <;> linarith
  have c' : (far S H x : ℝ) ≤ S.wordLength ((x * u)⁻¹ * h) := Nat.cast_le.mpr c
  linarith

/-- Step 2: a finite subgroup is conjugate to one in the ball of radius `4δ+1`. -/
theorem conjugate {δ : ℝ} (hyp : Hyp (WordSpace S) δ) (H : Subgroup G) [Finite H] :
    ∃ x : G, ∀ h ∈ H, (S.wordLength (x⁻¹ * h * x) : ℝ) ≤ 4 * δ + 1 := by
  classical
  have fin : (H : Set G).Finite := Set.toFinite _
  obtain ⟨x, hx⟩ := exists_centre S fin.toFinset
  refine ⟨x, fun h hh => ?_⟩
  -- `h` permutes `H`, so `hx` is a centre too.
  have same : far S fin.toFinset (h * x) ≤ far S fin.toFinset x := by
    refine Finset.sup_le fun k hk => ?_
    have hk : k ∈ H := by simpa using hk
    have : h⁻¹ * k ∈ fin.toFinset := by simpa using H.mul_mem (H.inv_mem hh) hk
    have := le_far S x this
    rwa [← mul_assoc, ← mul_inv_rev] at this
  have := close S hyp ⟨1, by simp⟩ hx fun y => same.trans (hx y)
  rwa [← mul_assoc] at this

/-- `x⁻¹Hx`. -/
def conj (x : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj x⁻¹).toMonoidHom

lemma mem_conj {x k : G} {H : Subgroup G} : k ∈ conj x H ↔ ∃ h ∈ H, x⁻¹ * h * x = k := by
  simp [conj]

/-- grp.hyperbolic.torsion.proof -/
theorem torsion [Finite I] {δ : ℝ} (hyp : Hyp (WordSpace S) δ) :
    (∀ H : Subgroup G, Finite H →
      ∃ x : G, ∀ k ∈ conj x H, (S.wordLength k : ℝ) ≤ 4 * δ + 1) ∧
    (∃ F : Set (Subgroup G), F.Finite ∧ (∀ K ∈ F, Finite K) ∧
      ∀ H : Subgroup G, Finite H → ∃ x, conj x H ∈ F) ∧
    (∀ H : Subgroup G, Finite H → Nat.card H ≤ size S (4 * δ + 1)) ∧
    {c : ConjClasses G | ∃ g, IsOfFinOrder g ∧ ConjClasses.mk g = c}.Finite := by
  have fin := ball_finite S (4 * δ + 1)
  have a (H : Subgroup G) (_ : Finite H) :
      ∃ x : G, ∀ k ∈ conj x H, (S.wordLength k : ℝ) ≤ 4 * δ + 1 := by
    obtain ⟨x, hx⟩ := conjugate S hyp H
    refine ⟨x, fun k hk => ?_⟩
    obtain ⟨h, hh, rfl⟩ := mem_conj.mp hk
    exact hx h hh
  refine ⟨a, ⟨{K | (K : Set G) ⊆ ball S (4 * δ + 1)}, ?_, fun K hK => fin.subset hK,
    fun H hH => a H hH⟩, fun H hH => ?_, ?_⟩
  · exact fin.powerset.preimage SetLike.coe_injective.injOn
  · obtain ⟨x, hx⟩ := a H hH
    have e : Nat.card (conj x H) = Nat.card H :=
      Subgroup.card_map_of_injective (MulAut.conj x⁻¹).injective
    rw [← e]
    exact Set.ncard_le_ncard (s := (conj x H : Set G)) hx fin
  · refine (fin.image ConjClasses.mk).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    have : Finite (Subgroup.zpowers g) := Set.finite_coe_iff.mpr (finite_zpowers.mpr hg)
    obtain ⟨x, hx⟩ := conjugate S hyp (Subgroup.zpowers g)
    refine ⟨x⁻¹ * g * x, hx g (Subgroup.mem_zpowers g), ?_⟩
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨x, by group⟩

end Arche.Lessons.HyperbolicGroups.Torsion

