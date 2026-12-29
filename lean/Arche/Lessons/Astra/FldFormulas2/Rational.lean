import Arche.Lessons.Astra.FldFormulas2.Motion
import Arche.Lessons.RiemannSurfaces.AlgebraicComplete
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Pass from the monic equation over ℂ(t) to its primitive plane curve. At
regular values the roots are unchanged. Connectedness of the punctured
curve supplies transitivity, including for any choice of regular base point. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Rational

open Set Metric Filter Topology
open scoped unitInterval
open Motion Polynomial Arche.Lessons.MissingAlgebra.Parameters
open Arche.Lessons.RiemannSurfaces AlgebraicPoly AlgebraicCover

abbrev RF := RatFunc ℂ
abbrev ι := algebraMap ℂ[X] RF
abbrev atPoint (t : ℂ) := RatFunc.eval (RingHom.id ℂ) t

variable {F : RF[X]} {H : ℂ[X][X]} {z : ℂ}

def NoPole (F : RF[X]) (z : ℂ) : Prop :=
  ∀ i : Fin F.natDegree, (F.coeff (F.natDegree - 1 - i)).denom.eval z ≠ 0

def coefficients (F : RF[X]) (z : ℂ) : Vec F.natDegree :=
  fun i => atPoint z (F.coeff (F.natDegree - 1 - i))

/-- The excluded places are the poles of coefficients and repeated roots. -/
def regular (F : RF[X]) : Set ℂ := {z | NoPole F z ∧ coefficients F z ∈ Regular F.natDegree}

lemma coeff_analytic {z : ℂ} (h : NoPole F z) (i : Fin F.natDegree) :
    AnalyticAt ℂ (fun t => coefficients F t i) z := by
  let c := F.coeff (F.natDegree - 1 - i)
  have e : (fun t => coefficients F t i) =
      fun t => c.num.eval t / c.denom.eval t := by
    ext1 t
    simp [coefficients, atPoint, RatFunc.eval, c]
  rw [e]
  exact (c.num.differentiable.analyticAt _).div (c.denom.differentiable.analyticAt _) (h i)

lemma coeff_cont : ContinuousOn (coefficients F) (regular F) :=
  fun _ hz => (continuousAt_pi.mpr fun i => (coeff_analytic hz.1 i).continuousAt).continuousWithinAt

def family (F : RF[X]) : Family (regular F) F.natDegree :=
  ⟨fun z => ⟨coefficients F z.val, z.property.2⟩,
    ((continuousOn_iff_continuous_domRestrict.mp coeff_cont)).subtype_mk _⟩

lemma model (hm : F.Monic) (hi : Irreducible F) :
    ∃ H : ℂ[X][X], Irreducible H ∧ H.natDegree = F.natDegree ∧
      H.map ι = C (ι H.leadingCoeff) * F := by
  obtain ⟨b, A, hb, e⟩ := AlgebraicPoly.clear F
  have bi : ι b ≠ 0 := (map_ne_zero_iff ι AlgebraicPoly.inj).mpr hb
  have hA : A ≠ 0 := fun h =>
    (mul_ne_zero (C_ne_zero.mpr bi) hi.ne_zero) (by rw [← e, h, Polynomial.map_zero])
  have ct : A.content ≠ 0 := fun h =>
    hA (by conv_lhs => rw [A.eq_C_content_mul_primPart, h, C_0, zero_mul])
  have u (a : ℂ[X]) (ha : a ≠ 0) : IsUnit (C (ι a) : RF[X]) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ι AlgebraicPoly.inj).mpr ha)).map C
  have assoc : Associated F (A.primPart.map ι) := by
    apply (associated_unit_mul_right F _ (u b hb)).trans
    rw [← e]
    conv_lhs => rw [A.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
    exact associated_unit_mul_left _ _ (u _ ct)
  have ir := A.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map.mpr
    (assoc.irreducible hi)
  obtain ⟨w, hw⟩ := assoc
  obtain ⟨c, hc, eq⟩ := Polynomial.isUnit_iff.mp w.isUnit
  have eq' : A.primPart.map ι = C c * F := by rw [← hw, ← eq, mul_comm]
  have lead : ι A.primPart.leadingCoeff = c := by
    rw [← leadingCoeff_map_of_injective AlgebraicPoly.inj, eq', leadingCoeff_mul,
      leadingCoeff_C, hm.leadingCoeff, mul_one]
  exact ⟨_, ir, by rw [← AlgebraicPoly.deg A.primPart, eq', natDegree_C_mul hc.ne_zero],
    by rw [lead, eq']⟩

lemma ratio (e : H.map ι = C (ι H.leadingCoeff) * F)
    (hz : H.leadingCoeff.eval z ≠ 0) (k : ℕ) :
    (F.coeff k).denom.eval z ≠ 0 ∧
      (H.coeff k).eval z = H.leadingCoeff.eval z * atPoint z (F.coeff k) := by
  have c := congrArg (fun p : RF[X] => p.coeff k) e
  simp only [coeff_map, coeff_C_mul] at c
  have ne : H.leadingCoeff ≠ 0 := fun h => hz (by rw [h, eval_zero])
  have dv := (RatFunc.denom_dvd (x := F.coeff k) ne).mpr
    ⟨H.coeff k, (eq_div_iff ((map_ne_zero_iff ι AlgebraicPoly.inj).mpr ne)).mpr
      ((mul_comm _ _).trans c.symm)⟩
  have den : (F.coeff k).denom.eval z ≠ 0 := by
    obtain ⟨p, hp⟩ := dv
    rw [hp, eval_mul] at hz
    exact left_ne_zero_of_mul hz
  have val := congrArg (atPoint z) c
  unfold atPoint ι at val
  rw [RatFunc.eval_mul _ _ (by simp) (by simpa using den), RatFunc.eval_algebraMap,
    RatFunc.eval_algebraMap] at val
  exact ⟨den, by simpa [atPoint] using val⟩

lemma specializes (deg : H.natDegree = F.natDegree) (e : H.map ι = C (ι H.leadingCoeff) * F)
    (hz : H.leadingCoeff.eval z ≠ 0) (x : ℂ) :
    (gen (coefficients F z)).IsRoot x ↔ H.evalEval z x = 0 := by
  let p := C (H.leadingCoeff.eval z)⁻¹ * spec H z
  have pm : p.Monic := by
    have l : (spec H z).leadingCoeff = H.leadingCoeff.eval z := by
      rw [leadingCoeff, spec_degree hz]; simp
    unfold p
    rw [Monic, leadingCoeff_mul, l, leadingCoeff_C, inv_mul_cancel₀ hz]
  have pd : p.natDegree = F.natDegree := by
    unfold p
    rw [natDegree_C_mul (inv_ne_zero hz), spec_degree hz, deg]
  have c : coefficients F z = (fun i : Fin F.natDegree => p.coeff (F.natDegree - 1 - i)) := by
    ext1 i
    unfold p coefficients
    rw [coeff_C_mul, spec, coeff_map, coe_evalRingHom, (ratio e hz _).2, inv_mul_cancel_left₀ hz]
  rw [c, gen_of_monic pm pd, IsRoot.def]
  unfold p
  rw [eval_mul, eval_C, eval_spec, mul_eq_zero, or_iff_right (inv_ne_zero hz)]

variable {L : ℂ[X]}

lemma ordinary (deg : H.natDegree = F.natDegree) (e : H.map ι = C (ι H.leadingCoeff) * F)
    (g : Good H L) (hz : L.eval z ≠ 0) : z ∈ regular F := by
  have l := g.lead _ hz
  have same : {x | (gen (coefficients F z)).IsRoot x} = {x | H.evalEval z x = 0} :=
    Set.ext (specializes deg e l)
  exact ⟨fun _ => (ratio e l _).1, by simp, by rw [same, g.card _ hz, deg]⟩

lemma circle_connected (g : Good H L) (ir : Irreducible H) (hd : H.natDegree ≠ 0) :
    PathConnectedSpace (Curve H L) := by
  have : LocallyPathConnectedSpace (OnePoint ℂ) := ChartedSpace.locallyPathConnectedSpace ℂ _
  have : LocallyPathConnectedSpace ↥(bad L)ᶜ :=
    (bad_finite g.ne).isClosed.isOpen_compl.locallyPathConnectedSpace
  have := Arche.Lessons.Coverings.Classification.localSpace (covering g hd isClopen_univ)
  have := (Homeomorph.Set.univ (Curve H L)).locallyPathConnectedSpace
  have := AlgebraicComplete.connected g hd ir
  exact PathConnectedSpace.of_locallyPathConnectedSpace

lemma transitive (deg : H.natDegree = F.natDegree) (e : H.map ι = C (ι H.leadingCoeff) * F)
    (g : Good H L) (ir : Irreducible H) (hd : H.natDegree ≠ 0)
    (a : regular F) (ha : L.eval (a : ℂ) ≠ 0) : TransitiveAt (family F) a := by
  have := circle_connected g ir hd
  let pt (x : Root (family F a)) : Curve H L :=
    ⟨(a, value x), (specializes deg e (g.lead _ ha) _).mp (is_root x), ha⟩
  intro x y
  let γ := PathConnectedSpace.somePath (pt x) (pt y)
  let α : Path a a := {
    toFun s := ⟨(γ s).1.1, ordinary deg e g (γ s).2.2⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (congrArg (fun p : Curve H L => p.val.1) γ.source)
    target' := Subtype.ext (congrArg (fun p : Curve H L => p.val.1) γ.target) }
  refine ⟨act (family F) α, Motion.ext ?_⟩
  have eq := follow_end (family F) (p := α) (x := x) (fun s => (γ s).1.2) (by fun_prop)
    (congrArg (fun p : Curve H L => p.val.2) γ.source)
    (fun s => (specializes deg e (g.lead _ (γ s).2.2) _).mpr (γ s).2.1)
  exact eq.trans (congrArg (fun p : Curve H L => p.val.2) γ.target)

/-- The good values of any auxiliary discriminant polynomial suffice for
transitivity. The monodromy group itself uses the full regular set. -/
theorem geometry (hm : F.Monic) (hi : Irreducible F) :
    (regular F)ᶜ.Finite ∧ IsOpen (regular F) ∧ (regular F).Nonempty ∧
    ∀ a : regular F, TransitiveAt (family F) a := by
  obtain ⟨H, ir, deg, e⟩ := model hm hi
  have hd : H.natDegree ≠ 0 := by rw [deg]; exact hi.natDegree_pos.ne'
  obtain ⟨L, good⟩ := exists_good ir hd
  have small : (regular F)ᶜ.Finite := (finite_setOfPred_isRoot good.ne).subset fun z h =>
    Classical.byContradiction fun hz => h (ordinary deg e good hz)
  have ex : ∃ t : ℂ, L.eval t ≠ 0 := by
    exact (finite_setOfPred_isRoot good.ne).exists_notMem
  obtain ⟨t, ht⟩ := ex
  let b : regular F := ⟨t, ordinary deg e good ht⟩
  have pc : IsPathConnected (regular F) := by
    simpa using small.countable.isPathConnected_compl_of_one_lt_rank (by simp)
  have := isPathConnected_iff_pathConnectedSpace.mp pc
  exact ⟨small, isClosed_compl_iff.mp small.isClosed, ⟨t, b.2⟩, fun a =>
    transfer (family F) (PathConnectedSpace.somePath b a) (transitive deg e good ir hd b ht)⟩

end Arche.Lessons.Astra.FldFormulas2.Rational
