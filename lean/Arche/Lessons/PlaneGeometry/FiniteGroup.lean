import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.FiniteGroup

open Complex
open scoped ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lin (g : E ≃ᵢ E) := g.toRealAffineIsometryEquiv.linearIsometryEquiv

lemma affine (g : E ≃ᵢ E) (x y : E) : g (x+y) = lin g x + g y :=
  g.toRealAffineIsometryEquiv.map_vadd y x

/-- geo.plane.finite-group.proof (a), the mean of the orbit of zero. -/
theorem fixed (H : Subgroup (E ≃ᵢ E)) [Finite H] :
    ∃ c : E, ∀ h : H, h.val c = c := by
  classical
  let := Fintype.ofFinite H
  let n : ℝ := Fintype.card H
  have hn : n ≠ 0 := by unfold n; positivity
  let p := fun g : H => g.val 0
  let c := n⁻¹ • ∑ g, p g
  refine ⟨c,fun h => ?_⟩
  have mean : h.val c = n⁻¹ • ∑ g, h.val (p g) := by
    have form (x) : h.val x = lin h.val x + h.val 0 := by
      simpa using affine h.val x 0
    rw [form]
    simp_rw [show (fun g => h.val (p g)) = fun g => lin h.val (p g)+h.val 0
      from funext fun _ => form _]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ]
    unfold c
    rw [map_smul,map_sum,smul_add,← mul_smul]
    change _ = _ + (n⁻¹*n) • _
    rw [inv_mul_cancel₀ hn,one_smul]
  rw [mean]
  exact congrArg (n⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft h) p)

abbrev O := ℂ ≃ₗᵢ[ℝ] ℂ
def root (n : ℕ) := exp (2*Real.pi*I/n)

lemma rotationPart (K : Subgroup O) [Finite K] :
    ∃ n : ℕ, 0 < n ∧ ∃ r : O, r ∈ K ∧ (∀ z, r z = root n*z) ∧
      ∀ a : Circle, rotation a ∈ K → ∃ j < n, rotation a = r^j := by
  classical
  let U := K.comap rotation
  let f : U → K := fun u => ⟨rotation u.val,u.property⟩
  let : Finite U := Finite.of_injective f (fun _ _ h =>
    Subtype.ext (rotation_injective (congrArg Subtype.val h)))
  let := Fintype.ofFinite U
  let n := Fintype.card U
  have hn : 0 < n := Fintype.card_pos
  let : NeZero n := ⟨hn.ne'⟩
  have prim : IsPrimitiveRoot (root n) n := isPrimitiveRoot_exp n hn.ne'
  have covers (u : U) : ∃ j : Fin n, root n ^ (j:ℕ) = (u.val : ℂ) := by
    have h : u^n = 1 := pow_card_eq_one
    have h' := congrArg (fun x : U => (x.val : ℂ)) h
    simp only [Subgroup.coe_pow,Circle.coe_pow,Subgroup.coe_one,Circle.coe_one] at h'
    obtain ⟨j,hj,e⟩ := prim.eq_pow_of_pow_eq_one h'
    exact ⟨⟨j,hj⟩,e⟩
  choose idx eq using covers
  have inj : Function.Injective idx := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    exact (eq u).symm.trans (h ▸ eq v)
  have sur := ((Fintype.bijective_iff_injective_and_card idx).mpr
    ⟨inj,by rw [Fintype.card_fin]⟩).2
  obtain ⟨u,hu⟩ := sur ⟨1%n,Nat.mod_lt _ hn⟩
  have gen : (u.val : ℂ) = root n := by
    rw [← eq u,hu]
    change root n ^ (1%n) = _
    by_cases h : n = 1
    · have h1 := prim.pow_eq_one
      rw [h,pow_one] at h1
      rw [h,h1,one_pow]
    · rw [Nat.mod_eq_of_lt (by omega : 1 < n),pow_one]
  refine ⟨n,hn,rotation u.val,u.property,fun z => by rw [rotation_apply,gen],?_⟩
  intro a ha
  let j := idx ⟨a,ha⟩
  have hj := eq ⟨a,ha⟩
  refine ⟨j,j.isLt,?_⟩
  rw [← map_pow]
  apply congrArg rotation
  apply Subtype.ext
  rw [Circle.coe_pow,gen]
  exact hj.symm

-- A reflection is z ↦ a conj z for a unit complex number a.
def mirror (s : O) := ∃ a : Circle, ∀ z, s z = a.val * conj z

lemma dichotomy (s : O) : (∃ a, s = rotation a) ∨ mirror s := by
  obtain ⟨a,h|h⟩ := linear_isometry_complex s
  · exact .inl ⟨a,h⟩
  · exact .inr ⟨a,fun z => by rw [h]; rfl⟩

lemma square (s : O) (hs : mirror s) : s*s = 1 := by
  obtain ⟨a,h⟩ := hs
  apply LinearIsometryEquiv.ext
  intro z
  change s (s z) = z
  rw [h,h,map_mul,starRingEnd_self_apply,← mul_assoc]
  have e : a.val * conj a.val = 1 := by simp [Complex.mul_conj]
  rw [e,one_mul]

lemma product (s t : O) (hs : mirror s) (ht : mirror t) : ∃ a, s*t = rotation a := by
  obtain ⟨a,h⟩ := hs
  obtain ⟨b,k⟩ := ht
  refine ⟨a*b⁻¹,?_⟩
  apply LinearIsometryEquiv.ext
  intro z
  change s (t z) = _
  rw [h,k,map_mul,starRingEnd_self_apply,rotation_apply,Circle.coe_mul,mul_assoc,Circle.coe_inv_eq_conj]

-- The two alternatives give the complete cyclic or dihedral list of maps.
def classified (K : Subgroup O) :=
  ∃ n : ℕ, 0 < n ∧ ∃ r : O, r ∈ K ∧ (∀ z, r z = root n*z) ∧
    ((∀ g ∈ K, ∃ j < n, g = r^j) ∨
      ∃ s ∈ K, mirror s ∧ ∀ g ∈ K, ∃ j < n, g = r^j ∨ g = r^j*s)

lemma orthogonal (K : Subgroup O) [Finite K] : classified K := by
  obtain ⟨n,hn,r,hr,er,allRot⟩ := rotationPart K
  refine ⟨n,hn,r,hr,er,?_⟩
  by_cases m : ∃ s ∈ K, mirror s
  · obtain ⟨s,hs,ms⟩ := m
    refine .inr ⟨s,hs,ms,?_⟩
    intro g hg
    rcases dichotomy g with ⟨a,rfl⟩|mg
    · obtain ⟨j,hj,e⟩ := allRot a hg
      exact ⟨j,hj,.inl e⟩
    · obtain ⟨a,e⟩ := product g s mg ms
      obtain ⟨j,hj,k⟩ := allRot a (e ▸ K.mul_mem hg hs)
      refine ⟨j,hj,.inr ?_⟩
      rw [← k,← e,mul_assoc,square s ms,mul_one]
  · left
    intro g hg
    rcases dichotomy g with ⟨a,rfl⟩|mg
    · exact allRot a hg
    · exact (m ⟨g,hg,mg⟩).elim

/-- geo.plane.finite-group.proof (b), conjugation by translation to the fixed point. -/
theorem plane (H : Subgroup (ℂ ≃ᵢ ℂ)) [Finite H] :
    ∃ c : ℂ, ∃ K : Subgroup O, classified K ∧
      ∀ f : ℂ → ℂ, (∃ g : H, f = fun z => g.val (z+c)-c) ↔
        ∃ k ∈ K, f = ⇑k := by
  obtain ⟨c,hc⟩ := fixed H
  have shift (g : H) (z : ℂ) : g.val (z+c) = lin g.val z + c := by
    rw [affine,hc]
  let L : H →* O := {
    toFun := fun g => lin g.val
    map_one' := by
      apply LinearIsometryEquiv.ext
      intro z
      exact add_right_cancel (shift 1 z).symm
    map_mul' := by
      intro g h
      apply LinearIsometryEquiv.ext
      intro z
      apply add_right_cancel (b := c)
      rw [← shift]
      change g.val (h.val (z+c)) = lin g.val (lin h.val z)+c
      rw [shift,shift] }
  let _ : Finite L.range := Set.finite_range L |>.to_subtype
  refine ⟨c,L.range,orthogonal L.range,?_⟩
  intro f
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨L g,⟨g,rfl⟩,funext fun z => by rw [shift,add_sub_cancel_right]; rfl⟩
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,funext fun z => by rw [shift,add_sub_cancel_right]; rfl⟩

end Arche.Lessons.PlaneGeometry.FiniteGroup
