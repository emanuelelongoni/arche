import Mathlib

namespace Arche.Lessons.Permutations.RegularNormalSubgroup

open Function

variable {X : Type*} (G : Subgroup (Equiv.Perm X)) (N : Subgroup G) [N.Normal]

/-- Source: grp.permutations.regular-normal-subgroup. Direct tuple definition.
An injection from Fin k witnesses at least k points, and the same injections
are exactly the ordered k-tuples of distinct points in the prose. -/
def TransitiveOnTuples (k : ℕ) : Prop :=
  Nonempty (Fin k ↪ X) ∧ ∀ u v : Fin k → X, Injective u → Injective v →
    ∃ h : G, ∀ i, h.val (u i) = v i

/-- Source: grp.permutations.regular-normal-subgroup. Evaluation at the base point. -/
def theta (x : X) (a : N) : X := a.val.val x

/-- Source: grp.permutations.regular-normal-subgroup. Conjugation restricted to N. -/
def conjugate (h : G) : MulAut N :=
  N.normalizerMonoidHom ⟨h, by rw [N.normalizer_eq_top]; exact Subgroup.mem_top _⟩

variable {G N}

/-- Source: grp.permutations.regular-normal-subgroup.proof-identify-n-with-the-points.
Normality makes the conjugate a label, and the stabiliser fixes the base point. -/
private theorem equivariance (x : X) (h : G) (hx : h.val x = x) (a : N) :
    theta G N x (conjugate G N h a) = h.val (theta G N x a) := by
  change h.val (a.val.val (h.val.symm x)) = h.val (a.val.val x)
  rw [show h.val.symm x = x from h.val.symm_apply_eq.mpr hx.symm]

/-- Source: grp.permutations.regular-normal-subgroup.proof-identify-n-with-the-points.
Transport tuples starting at the identity through the bijection. -/
private theorem transport {x : X} (bij : Bijective (theta G N x))
    {k : ℕ} (ht : TransitiveOnTuples G (k + 1)) (u v : Fin (k + 1) → N)
    (hu : Injective u) (hv : Injective v) (u0 : u 0 = 1) (v0 : v 0 = 1) :
    ∃ h : G, h.val x = x ∧ ∀ i, conjugate G N h (u i) = v i := by
  obtain ⟨h, hh⟩ := ht.2 _ _ (bij.1.comp hu) (bij.1.comp hv)
  simp only [comp_apply] at hh
  have hx := hh 0
  rw [u0, v0] at hx
  change h.val x = x at hx
  exact ⟨h, hx, fun i => bij.1 ((equivariance x h hx (u i)).trans (hh i))⟩

/-- Source: grp.permutations.regular-normal-subgroup.proof-identify-n-with-the-points.
With four labels there is one outside any given triple, even with repetitions. -/
private theorem outside {A : Type*} (f : Fin 4 ↪ A) (a b c : A) :
    ∃ d : A, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  by_contra! h
  have cover : Surjective (![a,b,c] : Fin 3 → A) := by
    intro d
    by_cases e : d = a
    · exact ⟨0, e.symm⟩
    by_cases k : d = b
    · exact ⟨1, k.symm⟩
    exact ⟨2, (h d e k).symm⟩
  have inj := (injective_surjInv cover).comp f.injective
  simpa using Fintype.card_le_of_injective _ inj

/-- Source: grp.permutations.regular-normal-subgroup.proof-identify-n-with-the-points.
A non-involution and its inverse exhaust the nonidentity labels. -/
private theorem three {x : X} (bij : Bijective (theta G N x))
    (ht : TransitiveOnTuples G 3) : Nat.card N = 3 ∨ ∀ a : N, a ^ 2 = 1 := by
  classical
  by_cases hs : ∀ a : N, a ^ 2 = 1
  · exact Or.inr hs
  left
  push Not at hs
  obtain ⟨a, ha⟩ := hs
  have an : a ≠ 1 := by rintro rfl; simp at ha
  have ai : a⁻¹ ≠ a := by
    intro e
    exact ha (by rw [sq, mul_eq_one_iff_inv_eq, e])
  have tuple (b : N) (hb : b ≠ 1) (hba : b ≠ a) :
      Injective (![1,a,b] : Fin 3 → N) := by
    simp only [Matrix.vecCons, Fin.cons_injective_iff]
    simp [an.symm, hb.symm, hba.symm, Function.Injective, eq_iff_true_of_subsingleton]
  have hi := tuple a⁻¹ (inv_ne_one.mpr an) ai
  have onto : Surjective (![1,a,a⁻¹] : Fin 3 → N) := by
    intro b
    by_cases h : b = 1
    · exact ⟨0, h.symm⟩
    by_cases k : b = a
    · exact ⟨1, k.symm⟩
    obtain ⟨g, _, hg⟩ := transport bij ht _ _ hi (tuple b h k) rfl rfl
    have e : conjugate G N g a = a := hg 1
    have d : conjugate G N g a⁻¹ = b := hg 2
    exact ⟨2, by rw [map_inv, e] at d; exact d⟩
  simpa using Nat.card_congr (Equiv.ofBijective _ ⟨hi, onto⟩).symm

/-- Source: grp.permutations.regular-normal-subgroup.proof-identify-n-with-the-points.
Instead of reducing to part 3, choose b outside 1, a and a⁻¹ directly.
As in part 3 we prove that the displayed tuple exhausts the labels. -/
private theorem four {x : X} (bij : Bijective (theta G N x))
    (ht : TransitiveOnTuples G 4) : Nat.card N = 4 ∧ Nat.card X = 4 := by
  classical
  let e := Equiv.ofBijective _ bij
  obtain ⟨f⟩ := ht.1
  let j := f.trans e.symm.toEmbedding
  obtain ⟨a, ha, _, _⟩ := outside j 1 1 1
  obtain ⟨b, hb, hba, hbi⟩ := outside j 1 a a⁻¹
  have tuple (c : N) (hc : c ≠ 1) (hca : c ≠ a) (hcb : c ≠ b) :
      Injective (![1,a,b,c] : Fin 4 → N) := by
    simp only [Matrix.vecCons, Fin.cons_injective_iff]
    simp [ha.symm, hb.symm, hba.symm, hc.symm, hca.symm, hcb.symm,
      Function.Injective, eq_iff_true_of_subsingleton]
  have hi := tuple (a*b) (mt mul_eq_one_iff_eq_inv'.mp hbi)
    (by simpa using hb) (by simpa using ha)
  have onto : Surjective (![1,a,b,a*b] : Fin 4 → N) := by
    intro c
    by_cases h : c = 1
    · exact ⟨0, h.symm⟩
    by_cases k : c = a
    · exact ⟨1, k.symm⟩
    by_cases l : c = b
    · exact ⟨2, l.symm⟩
    obtain ⟨g, _, hg⟩ := transport bij ht _ _ hi (tuple c h k l) rfl rfl
    have ga : conjugate G N g a = a := hg 1
    have gb : conjugate G N g b = b := hg 2
    have gc : conjugate G N g (a*b) = c := hg 3
    rw [map_mul, ga, gb] at gc
    exact ⟨3, gc⟩
  have card : Nat.card N = 4 := by
    simpa using Nat.card_congr (Equiv.ofBijective _ ⟨hi, onto⟩).symm
  exact ⟨card, (Nat.card_congr e.symm).trans card⟩

/-- Source: grp.permutations.regular-normal-subgroup, parts 1–4.
The point x witnesses nonemptiness. Positive Nat.card conclusions imply
finiteness since Nat.card is zero for infinite types. -/
theorem regularNormalSubgroup (G : Subgroup (Equiv.Perm X)) (N : Subgroup G) [N.Normal]
    (x : X) (trans : ∀ y z : X, ∃ a : N, a.val.val y = z)
    (free : ∀ (a : N) (y : X), a.val.val y = y → a = 1) :
    Bijective (theta G N x) ∧ theta G N x 1 = x ∧
    (∀ h : G, h.val x = x → ∀ a : N,
      theta G N x (conjugate G N h a) = h.val (theta G N x a)) ∧
    (TransitiveOnTuples G 2 → ∀ a b : N, a ≠ 1 → b ≠ 1 →
      ∃ h : G, h.val x = x ∧ conjugate G N h a = b ∧ orderOf a = orderOf b) ∧
    (TransitiveOnTuples G 3 → Nat.card N = 3 ∨ ∀ a : N, a ^ 2 = 1) ∧
    (TransitiveOnTuples G 4 → Nat.card N = 4 ∧ Nat.card X = 4) := by
  have bij : Bijective (theta G N x) := by
    refine ⟨?_, trans x⟩
    intro a b hab
    apply (inv_mul_eq_one.mp (free (b⁻¹ * a) x ?_)).symm
    change b.val.val.symm (a.val.val x) = x
    exact b.val.val.symm_apply_eq.mpr hab
  refine ⟨bij, rfl, equivariance x, ?_, three bij, four bij⟩
  intro ht a b ha hb
  have tuple (c : N) (hc : c ≠ 1) : Injective (![1,c] : Fin 2 → N) := by
    simp only [Matrix.vecCons, Fin.cons_injective_iff]
    simp [hc.symm, Function.Injective, eq_iff_true_of_subsingleton]
  obtain ⟨h, hx, hh⟩ := transport bij ht _ _ (tuple a ha) (tuple b hb) rfl rfl
  have he : conjugate G N h a = b := hh 1
  exact ⟨h, hx, he, by rw [← he, MulEquiv.orderOf_eq]⟩

end Arche.Lessons.Permutations.RegularNormalSubgroup
