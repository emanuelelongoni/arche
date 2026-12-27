import Arche.Lessons.Astra.LinearProjectiveSpace1.Frames
import Arche.Lessons.Linear.OrderedBases

/-! Count frames before proving transitivity. The two independent choices are
the first n spanning lines and a last line off all n coordinate hyperplanes. -/

namespace Arche.Lessons.Astra.LinearProjectiveSpace2.Frames
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix Classical
open Matrix Projectivization Module Submodule
open Arche.Lessons.Astra.LinearProjectiveSpace1.Frames
open Arche.Lessons.Linear.OrderedBases

noncomputable section
variable {F : Type*} [Field F] {n : ℕ}
local notation "V" => (Fin n → F)
local notation "P" => ℙ F V
local notation "Tup" => ((Fin n → P) × P)
local notation "B" => Basis (Fin n) F V
local notation "G" => GL (Fin n) F
local notation "Q" => PGL(Fin n,F)
local notation "Lists" => {x : Fin n → P // spans x}
local notation "Frames₀" => {x : Tup // frame x}
local notation "U" => (Fin n → Fˣ)

def reps (x : Lists) : B :=
  basisOfTopLeSpanOfCardEqFinrank (fun i => (x.val i).rep)
    ((span_rep x.val).mp x.property).ge (by simp)

@[simp] lemma reps_apply (x : Lists) (i : Fin n) : reps x i = (x.val i).rep := by
  simp [reps]

lemma point_scaled (x : P) (u : Fˣ) (hu : u • x.rep ≠ 0) :
    Projectivization.mk F _ hu = x := by
  exact ((mk_eq_mk_iff F _ _ hu (rep_ne_zero x)).mpr ⟨u, rfl⟩).trans (mk_rep x)

/-- Every list of spanning lines has one basis per choice of n units. -/
lemma list_fibres :
    Function.Bijective (fun z : Lists × U => (reps z.1).unitsSMul z.2) := by
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    have eq (i : Fin n) : u i • (x.val i).rep = v i • (y.val i).rep := by
      simpa only [Basis.unitsSMul_apply, reps_apply] using congrArg (fun b : B => b i) h
    have xy : x = y := by
      apply Subtype.ext
      funext i
      have hu : u i • (x.val i).rep ≠ 0 := by
        rw [Units.smul_def]; exact smul_ne_zero (u i).ne_zero (rep_ne_zero _)
      have hv : v i • (y.val i).rep ≠ 0 := by rwa [← eq]
      exact (point_scaled _ _ hu).symm.trans (((mk_eq_mk_iff F _ _ hu hv).mpr
        ⟨1,by rw [one_smul,eq]⟩).trans (point_scaled _ _ hv))
    subst y
    exact Prod.ext rfl (funext fun i => Units.ext (smul_left_injective F
      (rep_ne_zero (x.val i)) (eq i)))
  · intro b
    let x : Lists := ⟨fun i => Projectivization.mk F _ (b.ne_zero i), by
      simp only [spans, submodule_mk, ← span_range_eq_iSup, b.span_eq]⟩
    have ex (i : Fin n) : ∃ a : Fˣ, a • (x.val i).rep = b i :=
      (mk_eq_mk_iff F _ _ (b.ne_zero i) (rep_ne_zero _)).mp (mk_rep (x.val i)).symm
    choose a ha using ex
    refine ⟨(x,a), ?_⟩
    ext i : 1
    simpa only [Basis.unitsSMul_apply, reps_apply] using ha i

/-- Replacing the jth line by the line of w preserves spanning precisely
when the jth coordinate of w is nonzero. -/
lemma replace_iff (x : Lists) (w : V) (hw : w ≠ 0) (j : Fin n) :
    spans (Function.update x.val j (Projectivization.mk F w hw)) ↔
      (reps x).repr w j ≠ 0 := by
  let b := reps x
  let y := Function.update x.val j (Projectivization.mk F w hw)
  let W := ⨆ i, (y i).submodule
  change W = ⊤ ↔ b.repr w j ≠ 0
  have line (i : Fin n) (hi : i ≠ j) : (y i).submodule = F ∙ b i := by
    simp only [y, Function.update_of_ne hi, b, reps_apply]
    rw [← submodule_mk _ (rep_ne_zero (x.val i)), mk_rep]
  have last : (y j).submodule = F ∙ w := by simp [y,submodule_mk]
  constructor
  · intro ht hz
    have ker : W ≤ LinearMap.ker (b.coord j) := by
      apply iSup_le
      intro i
      by_cases hi : i = j
      · subst i
        rw [last, span_singleton_le_iff_mem, LinearMap.mem_ker, Basis.coord_apply]
        exact hz
      · rw [line i hi, span_singleton_le_iff_mem, LinearMap.mem_ker,
          Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hi)]
    rw [ht] at ker
    have := LinearMap.mem_ker.mp (ker (show b j ∈ (⊤ : Submodule F V) from trivial))
    simp at this
  · intro hj
    have other (i : Fin n) (hi : i ≠ j) : b i ∈ W := by
      apply mem_iSup_of_mem i
      rw [line i hi]
      exact mem_span_singleton_self _
    have total : w ∈ W := by
      apply mem_iSup_of_mem j
      rw [last]
      exact mem_span_singleton_self _
    apply top_unique
    rw [← b.span_eq, span_le]
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = j
    · subst i
      have rest : ∑ i ∈ Finset.univ.erase j, b.repr w i • b i ∈ W :=
        W.sum_mem fun i hi => W.smul_mem _ (other i (Finset.mem_erase.mp hi).1)
      have full := b.sum_repr w
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at full
      exact (W.smul_mem_iff hj).mp (by
        rw [eq_sub_of_add_eq full]
        exact W.sub_mem total rest)
    exact other i hi

abbrev Last (x : Lists) := {y : P // frame (x.val, y)}

abbrev Good (x : Lists) := {w : V // ∀ j, (reps x).repr w j ≠ 0}

lemma good_card (x : Lists) : Nat.card (Good x) = Nat.card U := by
  let e := (reps x).equivFun
  let f : U → Good x := fun a => ⟨e.symm (fun i => (a i).val), fun j => by
    change e (e.symm _) j ≠ 0
    rw [LinearEquiv.apply_symm_apply]
    exact (a j).ne_zero⟩
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro a b h
    have eq := e.symm.injective (congrArg Subtype.val h)
    exact funext fun i => Units.ext (congrFun eq i)
  · rintro ⟨w, hw⟩
    refine ⟨fun i => Units.mk0 _ (hw i), Subtype.ext ?_⟩
    exact e.symm_apply_apply w

variable [Nonempty (Fin n)]

lemma last_card (x : Lists) : Nat.card (Last x) * Nat.card Fˣ = Nat.card U := by
  let f : Last x × Fˣ → Good x := fun z => by
    let w := z.2 • z.1.val.rep
    have hw : w ≠ 0 := smul_ne_zero z.2.ne_zero (rep_ne_zero _)
    refine ⟨w, fun j => (replace_iff x w hw j).mp ?_⟩
    rw [point_scaled _ _ hw]
    exact z.1.property.2 j
  rw [← Nat.card_prod, ← good_card x]
  apply Nat.card_eq_of_bijective f
  constructor
  · rintro ⟨y,u⟩ ⟨z,v⟩ h
    have eq : u • y.val.rep = v • z.val.rep := congrArg Subtype.val h
    have yz : y = z := by
      apply Subtype.ext
      refine (mk_rep y.val).symm.trans (Eq.trans ?_ (mk_rep z.val))
      rw [mk_eq_mk_iff]
      exact ⟨u⁻¹ * v, by rw [mul_smul, ← eq, inv_smul_smul]⟩
    subst z
    exact Prod.ext rfl (Units.ext (smul_left_injective F (rep_ne_zero y.val) eq))
  · rintro ⟨w, hw⟩
    have ne : w ≠ 0 := by
      obtain ⟨j⟩ := ‹Nonempty (Fin n)›
      rintro rfl
      exact hw j (by simp)
    let y := Projectivization.mk F w ne
    have hy : frame (x.val,y) := ⟨x.property,fun j => (replace_iff x w ne j).mpr (hw j)⟩
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff F _ _ ne (rep_ne_zero y)).mp (mk_rep y).symm
    exact ⟨(⟨y,hy⟩,a),Subtype.ext ha⟩

/-- The standard frame has trivial projective stabilizer. The common-scalar
lemma compares the n basis lines and then the line of their sum. -/
lemma standard_fix (b : B) (q : Q) (h : q • tuple b = tuple b) : q = 1 := by
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective q
  rw [Arche.Lessons.Astra.LinearProjectiveSpace1.Frames.image] at h
  obtain ⟨a, ha⟩ := Arche.Lessons.Astra.LinearProjectiveSpace1.Frames.unique _ _ h
  have hg : g = GeneralLinearGroup.scalar (Fin n) a := by
    apply GeneralLinearGroup.toLin.injective
    apply Units.ext
    apply b.ext
    intro i
    change (GeneralLinearGroup.toLin g).toLinearEquiv (b i) =
      (Matrix.scalar (Fin n) a.val) *ᵥ b i
    rw [show (Matrix.scalar (Fin n) a.val) *ᵥ b i = a.val • b i by simp]
    exact ha i
  rw [hg, ProjGenLinGroup.mk_scalar]

def orbitMap (b : B) (q : Q) : Frames₀ := by
  refine ⟨q • tuple b, ?_⟩
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective q
  rw [Arche.Lessons.Astra.LinearProjectiveSpace1.Frames.image]
  exact standard _

lemma orbit_inj (b : B) : Function.Injective (orbitMap b) := by
  intro q t h
  have eq : q • tuple b = t • tuple b := congrArg Subtype.val h
  exact (inv_mul_eq_one.mp (standard_fix b (q⁻¹ * t)
    (by rw [mul_smul, ← eq, inv_smul_smul])))

variable [Finite F]

/-- Sum over the first n points. Keep the final unit factor on both sides
so the divisions in the count are exact even over the field of two elements. -/
lemma total : Nat.card Frames₀ * Nat.card Fˣ = Nat.card G := by
  let e : Frames₀ ≃ Σ x : Lists, Last x :=
    { toFun := fun x => ⟨⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property⟩⟩
      invFun := fun z => ⟨(z.1.val,z.2.val),z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype Lists := Fintype.ofFinite _
  calc
    _ = ∑ x : Lists, Nat.card (Last x) * Nat.card Fˣ := by
      rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_mul]
    _ = Nat.card (Lists × U) := by
      simp_rw [last_card]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_prod,
        Nat.card_eq_fintype_card (α := Lists)]
    _ = Nat.card B := Nat.card_eq_of_bijective _ list_fibres
    _ = Nat.card G := (Nat.card_eq_of_bijective _ (regularAndColumns F n).2.2.1).symm

lemma orders : Nat.card Frames₀ = Nat.card Q ∧
    Nat.card Q = Nat.card G / (Nat.card F - 1) := by
  have inj : Function.Injective (GeneralLinearGroup.scalar (Fin n) (R := F)) := by
    intro a b h
    exact Units.ext (Matrix.scalar_inj.mp (congrArg Units.val h))
  have hc : Nat.card (Subgroup.center G) = Nat.card Fˣ := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
  have hg : Nat.card G = Nat.card Q * Nat.card Fˣ := by
    rw [← hc]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup _
  exact ⟨Nat.eq_of_mul_eq_mul_right Nat.card_pos (total.trans hg),
    by rw [hg, ← Nat.card_units, Nat.mul_div_cancel _ Nat.card_pos]⟩

/-- The orbit map is injective by the stabilizer calculation. It is onto
because the independently counted set of frames has the same size. -/
lemma reaches (x : Tup) (hx : frame x) :
    ∃ q : Q, q • tuple (Pi.basisFun F (Fin n)) = x := by
  let b := Pi.basisFun F (Fin n)
  have bij : Function.Bijective (orbitMap b) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨orbit_inj b, orders.1.symm⟩
  obtain ⟨q,hq⟩ := bij.2 ⟨x,hx⟩
  exact ⟨q,congrArg Subtype.val hq⟩

lemma fixed (x : Tup) (hx : frame x) (q : Q) (h : q • x = x) : q = 1 := by
  obtain ⟨t,ht⟩ := reaches x hx
  have he := standard_fix (Pi.basisFun F (Fin n)) (t⁻¹ * q * t) (by
    rw [mul_smul,ht,mul_smul,h,← ht,inv_smul_smul])
  rw [mul_assoc] at he
  exact mul_right_cancel (show q * t = 1 * t from
    (inv_mul_eq_one.mp he).symm.trans (one_mul t).symm)

/-- grp.linear.projective-frames.proof-count-the-frames-over-a-finite-field.
The first n lines and a final line encode an ordered (n+1)-tuple;
the predicate frame tests the span after each possible omission. -/
theorem certificate (_hn : 2 ≤ n) :
    frame (tuple (Pi.basisFun F (Fin n))) ∧
    (∀ x : Tup, frame x → ∀ q : Q, frame (q • x)) ∧
    (∀ x y : Tup, frame x → frame y → ∃! q : Q, q • x = y) ∧
    Nat.card Frames₀ = Nat.card Q ∧
    Nat.card Q = Nat.card G / (Nat.card F - 1) ∧
    (∀ x : Tup, frame x → ∀ g : G, g • x = x ↔
      ∃ a : Fˣ, GeneralLinearGroup.scalar (Fin n) a = g) := by
  refine ⟨standard _, ?_, ?_, orders.1, orders.2, ?_⟩
  · intro x hx q
    obtain ⟨t,ht⟩ := reaches x hx
    rw [← ht, ← mul_smul]
    exact (orbitMap _ _).property
  · intro x y hx hy
    obtain ⟨s,hs⟩ := reaches x hx
    obtain ⟨t,ht⟩ := reaches y hy
    have move : (t * s⁻¹) • x = y := by rw [← hs,mul_smul,inv_smul_smul,ht]
    refine ⟨t * s⁻¹,move,fun q hq => ?_⟩
    exact (inv_mul_eq_one.mp (fixed x hx (q⁻¹ * (t * s⁻¹))
      (by rw [mul_smul,move,← hq,inv_smul_smul])))
  · intro x hx g
    change ProjGenLinGroup.mk g • x = x ↔ _
    constructor
    · intro hg
      have mem := ProjGenLinGroup.mk_eq_one.mp (fixed x hx _ hg)
      rw [GeneralLinearGroup.center_eq_range_scalar] at mem
      exact mem
    · rintro ⟨a,rfl⟩
      rw [ProjGenLinGroup.mk_scalar,one_smul]

end
end Arche.Lessons.Astra.LinearProjectiveSpace2.Frames
