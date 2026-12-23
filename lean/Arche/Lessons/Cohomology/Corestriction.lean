import Mathlib
import Arche.Lessons.Cohomology.Complex

import Arche.Lessons.Cohomology.Shapiro
open Arche.Lessons.Cohomology.Shapiro
namespace Arche.Lessons.Cohomology.Corestriction
open Arche.Lessons.Cohomology.Complex Fin
noncomputable section
variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A] {n : ℕ}

variable (H : Subgroup G)
def term (F : C G A n) (t : G) : C G A n :=
  fun v => t • F ((t⁻¹ * ·) ∘ v)

lemma independent {F : C G A n} (h : equivH H F) (s t : G)
    (e : (↑s : G ⧸ H) = ↑t) : term F s = term F t := by
  let a : H := ⟨s⁻¹*t, QuotientGroup.eq.mp e⟩
  have b : t = s * a.val := by simp [a]
  rw [b]; funext v
  unfold term
  rw [mul_inv_rev, mul_smul]
  have c := h a⁻¹ ((s⁻¹ * ·) ∘ v)
  change F ((a.val⁻¹ * ·) ∘ _) = a.val⁻¹ • _ at c
  simp only [Function.comp_def, mul_assoc] at c ⊢
  rw [c, smul_inv_smul]

variable [Fintype (G ⧸ H)]
def cor (F : C G A n) : C G A n := ∑ q : G ⧸ H, term F (rep H q)

lemma acts {F : C G A n} (h : equivH H F) : cor H F ∈ E G A n := by
  intro g v
  unfold cor
  rw [Finset.sum_apply, Finset.sum_apply, Finset.smul_sum,
    ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H))]
  apply Finset.sum_congr rfl
  intro q _
  have e : (↑(rep H (g • q)) : G ⧸ H) = ↑(g * rep H q) := by
    rw [rep_eq]
    change g • q = g • (↑(rep H q) : G ⧸ H)
    rw [rep_eq]
  change term F (rep H (g • q)) _ = _
  rw [independent H h _ _ e]
  simp [term, mul_smul, Function.comp_def, mul_assoc]

omit [Group G] [DistribMulAction G A] in
lemma dsum {I : Type*} (s : Finset I) (f : I → C G A n) :
    d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d0]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    have t := dsub (f i + ∑ j ∈ s, f j) (∑ j ∈ s, f j)
    rw [add_sub_cancel_right] at t
    exact (eq_sub_iff_add_eq.mp t).symm

/-- grp.cohomology.corestriction.proof (a), on the Shapiro complex. -/
theorem corestriction :
    (∀ F : C G A n, equivH H F → cor H F ∈ E G A n) ∧
    (∀ F J : C G A n, cor H (F-J) = cor H F - cor H J) ∧
    (∀ F : C G A n, d (cor H F) = cor H (d F)) ∧
    (∀ F ∈ E G A n, cor H F = Fintype.card (G ⧸ H) • F) := by
  refine ⟨fun _ h => acts H h, ?_, ?_, ?_⟩
  · intro F J
    unfold cor; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _; ext; simp [term, smul_sub]
  · intro F
    unfold cor; rw [dsum]; apply Finset.sum_congr rfl
    intro q _; funext v
    let t := rep H q
    exact natural (t⁻¹ * ·) (show A →+ A from ⟨⟨(t • ·), smul_zero _⟩, smul_add _⟩) F v
  · intro F h
    have e (q : G ⧸ H) : term F (rep H q) = F := by
      funext v; unfold term; rw [h, smul_inv_smul]
    simp [cor,e]


def factor (g : G) (q : G ⧸ H) : H :=
  ⟨(rep H (g • q))⁻¹ * (g * rep H q), QuotientGroup.eq.mp (by
    rw [rep_eq]
    change g • q = g • (↑(rep H q) : G ⧸ H)
    rw [rep_eq])⟩

omit [Fintype (G ⧸ H)] in
lemma rhoRep (q : G ⧸ H) : rho H (rep H q)⁻¹ = 1 := by
  apply Subtype.ext; simp [rho, rep_eq]

omit [Fintype (G ⧸ H)] in
lemma permute (g : G) (q : G ⧸ H) :
    rho H ((rep H (g • q))⁻¹ * g) = factor H g q := by
  have t : (rep H (g • q))⁻¹ * g = (factor H g q : G) * (rep H q)⁻¹ := by
    simp [factor, mul_assoc]
  rw [t, commute, rhoRep, mul_one]

def transfer (g : G) : Group.Abelianization H :=
  ∏ q : G ⧸ H, Group.Abelianization.of (factor H g q)

def liftOne (φ : Group.Abelianization H →* Multiplicative A) : C G A 2 :=
  fun v => (φ (Group.Abelianization.of ((rho H (v 0))⁻¹ * rho H (v 1)))).toAdd

/-- grp.cohomology.corestriction.proof (b). Evaluate the transferred representative. -/
theorem degreeOne (ht : ∀ (g : G) (a : A), g • a = a)
    (φ : Group.Abelianization H →* Multiplicative A) (g : G) :
    cor H (liftOne H φ) ![1,g] = (φ (transfer H g)).toAdd := by
  unfold cor transfer
  rw [Finset.sum_apply, ← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H)),
    map_prod]
  apply Multiplicative.ofAdd.injective
  simp only [ofAdd_sum]
  apply Finset.prod_congr rfl
  intro q _
  simp [term, ht, liftOne, rhoRep, permute]

omit [Fintype (G ⧸ H)] in
/-- grp.cohomology.corestriction.proof (b), the representative in D¹. -/
theorem represents (ht : ∀ (g : G) (a : A), g • a = a)
    (φ : Group.Abelianization H →* Multiplicative A) :
    equivH H (liftOne H φ) ∧ d (liftOne H φ) = 0 ∧
    ∀ h : H, liftOne H φ ![1,(h : G)] = (φ (Group.Abelianization.of h)).toAdd := by
  refine ⟨?_,?_,?_⟩
  · intro h v
    change _ = h.val • liftOne H φ v
    rw [ht]
    simp [liftOne, commute]
  · funext v
    let x := v 0
    let y := tail v 0
    let z := tail (tail v) 0
    have e : v = ![x,y,z] := by ext i; fin_cases i <;> rfl
    rw [e]
    let f := liftOne H φ
    change f ![y,z] - (f ![x,z] - f ![x,y]) = (0 : A)
    simp [f,liftOne]; abel
  · intro h
    have e : rho H 1 = 1 := retract H 1
    simp [liftOne,e,retract]

/-- grp.cohomology.corestriction.proof, collected representative statements. -/
theorem certificate :
    ((∀ F : C G A n, equivH H F → cor H F ∈ E G A n) ∧
    (∀ F J : C G A n, cor H (F-J) = cor H F - cor H J) ∧
    (∀ F : C G A n, d (cor H F) = cor H (d F)) ∧
    (∀ F ∈ E G A n, cor H F = Fintype.card (G ⧸ H) • F)) ∧
    (∀ (_ht : ∀ (g : G) (a : A), g • a = a)
    (φ : Group.Abelianization H →* Multiplicative A),
      equivH H (liftOne H φ) ∧ d (liftOne H φ) = 0 ∧
    ∀ h : H, liftOne H φ ![1,(h : G)] = (φ (Group.Abelianization.of h)).toAdd) ∧
    (∀ (_ht : ∀ (g : G) (a : A), g • a = a)
    (φ : Group.Abelianization H →* Multiplicative A) (g : G),
      cor H (liftOne H φ) ![1,g] = (φ (transfer H g)).toAdd) :=
  ⟨corestriction H, represents H, degreeOne H⟩

