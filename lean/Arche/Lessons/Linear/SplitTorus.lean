import Mathlib
import Arche.Lessons.Linear.ConjugacyInGL2
import Arche.Lessons.Cosets.Statements.CentraliserOfConjugate

namespace Arche.Lessons.Linear.SplitTorus

open Matrix Subgroup
open Arche.Lessons.Cosets.Statements.CentraliserOfConjugate
noncomputable section

variable {F : Type*} [Field F]
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "G" => (Matrix (Fin 2) (Fin 2) F)ˣ

def columns (v w : Fin 2 → F) : M := of fun i => ![v i, w i]

-- basis: exclude a multiple, then eliminate the two coefficients in turn.
theorem basis (g : G) {a b : F} {v w : Fin 2 → F} (hab : a ≠ b)
    (hv : v ≠ 0) (hw : w ≠ 0) (ha : g.val *ᵥ v = a • v) (hb : g.val *ᵥ w = b • w) :
    IsUnit (columns v w) := by
  have noMultiple : ∀ c : F, c • w ≠ v := by
    intro c h
    have he : a • v = b • v := by
      rw [← ha, ← h, mulVec_smul, hb, smul_comm]
    exact (smul_ne_zero (sub_ne_zero.mpr hab) hv) (by rw [sub_smul, he, sub_self])
  apply linearIndependent_col_iff_isUnit.mp
  apply Fintype.linearIndependent_iff.mpr
  intro f rel
  rw [Fin.sum_univ_two] at rel
  change f 0 • v + f 1 • w = 0 at rel
  have h₀ : f 0 = 0 := by
    by_contra ne
    apply noMultiple (-(f 1 / f 0))
    rw [neg_smul, div_eq_inv_mul, ← smul_smul, ← smul_neg,
      ← eq_neg_of_add_eq_zero_left rel, inv_smul_smul₀ ne]
  rw [h₀, zero_smul, zero_add] at rel
  exact Fin.forall_fin_two.mpr ⟨h₀,(smul_eq_zero.mp rel).resolve_right hw⟩

-- diagonalise: the forward and reverse column comparisons also serve Step 5.
theorem byColumns (x : M) (v w : Fin 2 → F) (a b : F) :
    x * columns v w = columns v w * diagonal ![a,b] ↔
      x *ᵥ v = a • v ∧ x *ᵥ w = b • w := by
  have entry (A B : M) : A = B ↔ ∀ i j, A i j = B i j :=
    ⟨fun h => by rw [h]; simp, Matrix.ext⟩
  rw [entry]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    columns, of_apply, diagonal_apply, funext_iff, mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul]
  simp [mul_comm, and_assoc, and_left_comm]

theorem diagonalise (g P : G) {v w : Fin 2 → F} {a b : F} (hp : P.val = columns v w)
    (ha : g.val *ᵥ v = a • v) (hb : g.val *ᵥ w = b • w) :
    (P⁻¹ * g * P).val = diagonal ![a,b] := by
  have h : g.val * P.val = P.val * diagonal ![a,b] := by
    rw [hp, byColumns]
    exact ⟨ha,hb⟩
  change (P⁻¹).val * g.val * P.val = _
  rw [mul_assoc, h, ← mul_assoc, show (P⁻¹).val * P.val = 1 from P.inv_val, one_mul]

-- The diagonal subgroup is parametrised by its two unit entries.
def diagPair : Fˣ × Fˣ →* G where
  toFun t := ⟨diagonal ![t.1.val,t.2.val], diagonal ![(t.1⁻¹).val,(t.2⁻¹).val],
    by rw [diagonal_mul_diagonal, diagonal_eq_one]; funext i; fin_cases i <;> simp,
    by rw [diagonal_mul_diagonal, diagonal_eq_one]; funext i; fin_cases i <;> simp⟩
  map_one' := by
    apply Units.ext
    change diagonal ![(1 : Fˣ).val,(1 : Fˣ).val] = (1 : M)
    rw [diagonal_eq_one]; funext i; fin_cases i <;> rfl
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_mul, Prod.fst_mul, Prod.snd_mul, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> rfl

theorem memDiag (x : G) :
    x ∈ diagPair.range ↔ ∃ d : Fin 2 → F, x.val = diagonal d := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨d,h⟩
    have hu := isUnit_iff_ne_zero.mp (x.val.isUnit_iff_isUnit_det.mp x.isUnit)
    rw [h, det_fin_two] at hu
    simp only [diagonal_apply_eq, diagonal_apply_ne d (by decide : (0 : Fin 2) ≠ 1),
      zero_mul, sub_zero] at hu
    obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp hu
    refine ⟨(Units.mk0 _ h₀, Units.mk0 _ h₁), Units.ext ?_⟩
    change diagonal ![d 0,d 1] = x.val
    rw [h]
    congr 1
    funext i
    fin_cases i <;> rfl

-- centraliser-of-diagonal
theorem diagonalCentraliser (d : G) {a b : F} (hab : a ≠ b)
    (hd : d.val = diagonal ![a,b]) : centralizer {d} = diagPair.range := by
  ext x
  rw [mem_centralizer_singleton_iff, memDiag]
  change x * d = d * x ↔ _
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, hd]
  exact ConjugacyInGL2.commuteWithDistinctDiagonal _ _ _ hab

-- transport: grp.cosets.centraliser-of-conjugate, singleton clause.
theorem transport (g P : G) {a b : F} (hab : a ≠ b)
    (hd : (P⁻¹ * g * P).val = diagonal ![a,b]) :
    centralizer {g} = diagPair.range.map (MulAut.conj P).toMonoidHom := by
  have h := (centraliserOfConjugate P (P⁻¹ * g * P) ∅).1
  rw [diagonalCentraliser _ hab hd, MulAut.conj_apply] at h
  simpa [mul_assoc] using h

-- eigenvectors: apply the conjugate to the two columns, in both directions.
theorem eigenvectors (g P : G) {v w : Fin 2 → F} (hp : P.val = columns v w)
    (hc : centralizer {g} = diagPair.range.map (MulAut.conj P).toMonoidHom) (x : G) :
    x ∈ centralizer {g} ↔ ∃ l m : F, x.val *ᵥ v = l • v ∧ x.val *ᵥ w = m • w := by
  rw [hc, mem_map_equiv, MulAut.conj_symm_apply, memDiag]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d 0, d 1, (byColumns ..).mp ?_⟩
    have e : ![d 0,d 1] = d := by funext i; fin_cases i <;> rfl
    rw [← hp, e, ← hd, ← Units.val_mul, ← Units.val_mul]
    simp [mul_assoc]
  · rintro ⟨l,m,hl,hm⟩
    have hd := diagonalise x P hp hl hm
    have detEq : l * m = x.val.det := by
      have h := (byColumns ..).mpr ⟨hl,hm⟩
      rw [← hp] at h
      have e := congrArg Matrix.det h
      rw [det_mul, det_mul, mul_comm x.val.det] at e
      have hp' := isUnit_iff_ne_zero.mp (P.val.isUnit_iff_isUnit_det.mp P.isUnit)
      simpa [det_fin_two] using (mul_left_cancel₀ hp' e).symm
    have hn := detEq.symm ▸ isUnit_iff_ne_zero.mp (x.val.isUnit_iff_isUnit_det.mp x.isUnit)
    obtain ⟨hl',hm'⟩ := mul_ne_zero_iff.mp (show l * m ≠ 0 from hn)
    exact (memDiag _).mp ⟨(Units.mk0 _ hl', Units.mk0 _ hm'), Units.ext hd.symm⟩

-- product-and-order
theorem productAndOrder (g P : G)
    (hc : centralizer {g} = diagPair.range.map (MulAut.conj P).toMonoidHom) :
    Nonempty (centralizer {g} ≃* Fˣ × Fˣ) ∧
    (Finite F → Nat.card (centralizer {g}) = (Nat.card F - 1)^2) := by
  have inj : Function.Injective (diagPair (F := F)) := by
    intro x y h
    apply Prod.ext
    · apply Units.ext
      simpa [diagPair] using congrArg (fun t : G => t.val 0 0) h
    · apply Units.ext
      simpa [diagPair] using congrArg (fun t : G => t.val 1 1) h
  rw [hc]
  let e := ((MonoidHom.ofInjective inj).trans ((MulAut.conj P).subgroupMap _)).symm
  refine ⟨⟨e⟩, fun _ => ?_⟩
  refine (Nat.card_congr e.toEquiv).trans ?_
  rw [Nat.card_prod, Nat.card_units, pow_two]

/-- grp.linear.split-torus-of-gl2.proof-diagonalise-and-compare-entries -/
theorem splitTorus (g : G) {a b : F} {v w : Fin 2 → F} (hab : a ≠ b)
    (hv : v ≠ 0) (hw : w ≠ 0) (ha : g.val *ᵥ v = a • v) (hb : g.val *ᵥ w = b • w) :
    ∃ P : G, P.val = columns v w ∧ (P⁻¹ * g * P).val = diagonal ![a,b] ∧
      centralizer {g} = diagPair.range.map (MulAut.conj P).toMonoidHom ∧
      (∀ x : G, x ∈ centralizer {g} ↔ ∃ l m : F, x.val *ᵥ v = l • v ∧ x.val *ᵥ w = m • w) ∧
      Nonempty (centralizer {g} ≃* Fˣ × Fˣ) ∧
      (Finite F → Nat.card (centralizer {g}) = (Nat.card F - 1)^2) := by
  obtain ⟨P,hp⟩ := basis g hab hv hw ha hb
  have hd := diagonalise g P hp ha hb
  have hc := transport g P hab hd
  exact ⟨P,hp,hd,hc,eigenvectors g P hp hc,productAndOrder g P hc⟩

end
end Arche.Lessons.Linear.SplitTorus
