import Mathlib
noncomputable section
namespace Arche.Lessons.Characters.InducedFormula
open Representation
open scoped Classical ComplexConjugate
variable {G W : Type*} [Group G] [Fintype G] (H : Subgroup G)
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ H W)

def extChar (g : G) : ℂ := if h : g ∈ H then ρ.character ⟨g,h⟩ else 0

variable {T : Set G} (c : Subgroup.IsComplement H T)
include c in
omit [Fintype G] in
lemma coords (h : H) (r : T) : c.equiv (h.val * r.val) = (h,r) :=
  c.equiv.apply_symm_apply (h,r)

def put (c : Subgroup.IsComplement H T) (r : T) : W →ₗ[ℂ] coindV H.subtype ρ where
  toFun w := ⟨fun g => if (c.equiv g).2 = r then ρ (c.equiv g).1 w else 0, by
    intro h g
    change (if (c.equiv (h.val * g)).2 = r then ρ (c.equiv (h.val * g)).1 w else 0) = _
    rw [c.equiv_mul_left]
    split <;> simp_all⟩
  map_add' u v := by ext g; simp; split <;> simp
  map_smul' a u := by ext g; simp

def ev (r : T) : coindV H.subtype ρ →ₗ[ℂ] W :=
  (LinearMap.proj r.val).comp (coindV H.subtype ρ).subtype

include c in
omit [Fintype G] [FiniteDimensional ℂ W] in
lemma blocks [Fintype T] :
    ∑ r : T, (put H ρ c r).comp (ev H ρ r) = LinearMap.id := by
  ext f g
  rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  simp only [put, ev, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.proj_apply, Submodule.subtype_apply, LinearMap.id_apply]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  simpa only [Subgroup.subtype_apply, c.equiv_fst_mul_equiv_snd] using
    (f.property (c.equiv g).1 (c.equiv g).2.val).symm

include c in
omit [Fintype G] [FiniteDimensional ℂ W] in
lemma diagonal (r : T) (x : G) :
    LinearMap.trace ℂ W (((ev H ρ r).comp (coind H.subtype ρ x)).comp (put H ρ c r)) =
      extChar H ρ (r.val * x * r.val⁻¹) := by
  unfold extChar
  split
  next h =>
    let a : H := ⟨r.val * x * r.val⁻¹,h⟩
    have hr : c.equiv (r.val * x) = (a,r) := by
      simpa [a] using coords H c a r
    change _ = LinearMap.trace ℂ W (ρ a)
    congr 1
    ext w
    change (if (c.equiv (r.val*x)).2 = r then ρ (c.equiv (r.val*x)).1 w else 0) = _
    simp [hr]
  next h =>
    have hn : (c.equiv (r.val*x)).2 ≠ r := by
      intro he
      apply h
      rw [← show ((c.equiv (r.val*x)).1 : G) = r.val*x*r.val⁻¹ by
        rw [c.equiv_fst_eq_mul_inv, he]]
      exact Subtype.property _
    rw [← map_zero (LinearMap.trace ℂ W)]
    congr 1
    ext w
    change (if (c.equiv (r.val*x)).2 = r then ρ (c.equiv (r.val*x)).1 w else 0) = 0
    simp [hn]

omit [Fintype G] [FiniteDimensional ℂ W] in
lemma same (h : H) (y : G) : extChar H ρ (h.val*y*h.val⁻¹) = extChar H ρ y := by
  by_cases hy : y ∈ H
  · have hm := H.mul_mem (H.mul_mem h.property hy) (H.inv_mem h.property)
    simp only [extChar, dite_eq_left hm, dite_eq_left hy]
    exact ρ.char_conj ⟨y,hy⟩ h
  · have hn : h.val*y*h.val⁻¹ ∉ H := fun p => hy (by
      simpa [mul_assoc] using H.mul_mem (H.inv_mem h.property) (H.mul_mem p h.property))
    simp [extChar, hn, hy]

/-- grp.chars.induced-formula.proof -/
theorem formula (x : G) :
    (coind H.subtype ρ).character x =
      (Fintype.card H : ℂ)⁻¹ * ∑ g : G, extChar H ρ (g*x*g⁻¹) := by
  obtain ⟨T,c,_⟩ := H.exists_isComplement_right 1
  let := Fintype.ofFinite T
  have tr : (coind H.subtype ρ).character x =
      ∑ r : T, extChar H ρ (r.val*x*r.val⁻¹) := by
    unfold character
    conv_lhs => arg 2; rw [← LinearMap.id_comp (coind H.subtype ρ x), ← blocks H ρ c]
    have distribute : (∑ r : T, (put H ρ c r).comp (ev H ρ r)).comp (coind H.subtype ρ x) =
        ∑ r : T, ((put H ρ c r).comp (ev H ρ r)).comp (coind H.subtype ρ x) := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [distribute]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    exact diagonal H ρ c r x
  rw [tr, ← Equiv.sum_comp c.equiv.symm, Fintype.sum_prod_type]
  have term (h : H) (r : T) :
      extChar H ρ (c.equiv.symm (h,r)*x*(c.equiv.symm (h,r))⁻¹) =
      extChar H ρ (r.val*x*r.val⁻¹) := by
    change extChar H ρ (h.val*r.val*x*(h.val*r.val)⁻¹) = _
    simpa [mul_assoc] using same H ρ h (r.val*x*r.val⁻¹)
  simp_rw [term]
  simp [nsmul_eq_mul, Fintype.card_ne_zero]

/-- grp.chars.induced-formula.proof, empty sum. -/
theorem vanishes (x : G) (hx : ∀ g : G, g*x*g⁻¹ ∉ H) :
    (coind H.subtype ρ).character x = 0 := by simp [formula, extChar, hx]

def supported (r : G) : Set (coindV H.subtype ρ) :=
  {f | ∀ y : G, y*r⁻¹ ∉ H → f.val y = 0}

omit [Fintype G] [FiniteDimensional ℂ W] in
lemma move (r x : G) : coind H.subtype ρ x '' supported H ρ r =
    supported H ρ (r*x⁻¹) := by
  ext f
  constructor
  · rintro ⟨v,hv,rfl⟩ y hy
    exact hv (y*x) (by simpa [mul_assoc] using hy)
  · intro hf
    refine ⟨coind H.subtype ρ x⁻¹ f, ?_, ?_⟩
    · intro y hy
      exact hf (y*x⁻¹) (by simpa [mul_assoc] using hy)
    · rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl

omit [Fintype G] [FiniteDimensional ℂ W] in
lemma evaluation (r : T) : Function.LeftInverse (ev H ρ r) (put H ρ c r) := by
  intro w
  have he : c.equiv r.val = (1,r) := by simpa using coords H c 1 r
  change (if (c.equiv r.val).2 = r then ρ (c.equiv r.val).1 w else 0) = w
  simp [he]
