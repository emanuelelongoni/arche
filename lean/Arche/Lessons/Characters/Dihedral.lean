import Mathlib
noncomputable section
namespace Arche.Lessons.Characters.Dihedral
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

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (σ : Representation ℂ G V)

def pair {K : Type*} [Fintype K] (a b : K → ℂ) :=
  (Fintype.card K : ℂ)⁻¹ * ∑ g, a g * conj (b g)

omit [FiniteDimensional ℂ V] in
/-- grp.chars.frobenius.proof-by-the-formula -/
theorem byFormula :
    pair σ.character (coind H.subtype ρ).character =
    pair (fun h : H => σ.character h.val) ρ.character := by
  have inner (g : G) : ∑ x, σ.character x * conj (extChar H ρ (g*x*g⁻¹)) =
      ∑ y : H, σ.character y.val * conj (ρ.character y) := by
    calc
      _ = ∑ y : G, σ.character y * conj (extChar H ρ y) := by
        conv_rhs => rw [← Equiv.sum_comp (MulAut.conj g).toEquiv]
        simp [MulAut.conj_apply, σ.char_conj]
      _ = _ := by
        rw [← Fintype.sum_subtype_add_sum_subtype (fun y => y ∈ H)]
        simp [extChar]
        apply Finset.sum_eq_zero
        intro i _
        simp [i.property]
  unfold pair
  simp_rw [formula, map_mul, map_inv₀, map_natCast, map_sum, mul_left_comm (σ.character _)
    ((Fintype.card H : ℂ)⁻¹), Finset.mul_sum _ _ (σ.character _)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [inner]
  simp [nsmul_eq_mul]
  field_simp

open scoped ComplexOrder
open Matrix in
lemma conjugate (x : G) : conj (σ.character x) = σ.character x⁻¹ := by
  let b := Module.finBasis ℂ V
  let A := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp σ
  let P := ∑ g : G, (A g)ᴴ * A g
  have unit : IsUnit P := by
    apply PosDef.isUnit
    apply posDef_sum Finset.univ_nonempty
    intro g _
    exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.mpr (Group.isUnit g |>.map A))
  have inv : (A x)ᴴ * P * A x = P := by
    unfold P
    rw [Finset.mul_sum, Finset.sum_mul]
    simpa [mul_assoc] using Equiv.sum_comp (Equiv.mulRight x) (fun g => (A g)ᴴ * A g)
  have commute : (A x)ᴴ * P = P * A x⁻¹ := by
    conv_rhs => rw [← inv]
    simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  unfold character
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  change conj (A x).trace = (A x⁻¹).trace
  change star (A x).trace = _
  rw [← trace_conjTranspose]
  obtain ⟨u,hu⟩ := unit
  rw [← hu] at commute
  calc
    _ = ((A x)ᴴ * u.val * (u⁻¹).val).trace := by simp [mul_assoc]
    _ = _ := by rw [commute, trace_mul_comm]; simp [← mul_assoc]


lemma dimension {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (τ : Representation ℂ G U) :
    pair σ.character τ.character = (Module.finrank ℂ (σ.IntertwiningMap τ) : ℂ) := by
  unfold pair
  simp_rw [conjugate]
  rw [← Nat.card_eq_fintype_card, ← card_inv_mul_sum_char_mul_char_eq_finrank σ τ]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G)]
  simp [mul_comm]

open scoped MonoidAlgebra
open Module
lemma norm_one : IsIrreducible σ ↔ pair σ.character σ.character = 1 := by
  constructor
  · intro h
    unfold pair
    simp_rw [conjugate]
    rw [← Nat.card_eq_fintype_card, char_orthonormal]
    simp
    exact ⟨Representation.Equiv.refl σ⟩
  intro h
  rw [dimension, (IntertwiningMap.equivLinearMapAsModule σ σ).finrank_eq] at h
  let M := σ.asModule
  have hd : finrank ℂ (M →ₗ[ℂ[G]] M) = 1 := by exact_mod_cast h
  have hn : Nontrivial (M →ₗ[ℂ[G]] M) := (finrank_pos_iff (R := ℂ)).mp (hd.symm ▸ Nat.zero_lt_one)
  have hm : Nontrivial M := by
    by_contra! hsub
    exact not_nontrivial _ hn
  rw [irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  change IsSimpleOrder (Submodule ℂ[G] M)
  constructor
  intro p
  by_cases hp : p = ⊥
  · exact Or.inl hp
  right
  obtain ⟨q,hq⟩ := exists_isCompl p
  have hs := (finrank_eq_one_iff_of_ne_zero (K := ℂ) (LinearMap.id : M →ₗ[ℂ[G]] M)
    (by exact one_ne_zero)).mp hd
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (show p.projection q hq ∈ Submodule.span ℂ {(LinearMap.id : M →ₗ[ℂ[G]] M)} by rw [hs]; trivial)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have he : a • x = x := by
    simpa [Submodule.projection_apply_of_mem_left hq hx] using LinearMap.congr_fun ha x
  have ha1 : a = 1 := (smul_left_injective ℂ hne) (he.trans (one_smul ℂ x).symm)
  subst a
  apply eq_top_iff.mpr
  intro y _
  have hy : y = p.projection q hq y := by simpa using LinearMap.congr_fun ha y
  rw [hy]
  exact (p.projectionOnto q hq y).property

def intersection (g : G) : Subgroup H :=
  H.comap ((MulAut.conj g).toMonoidHom.comp H.subtype)

def twist (g : G) : intersection H g →* H :=
  (((MulAut.conj g).toMonoidHom.comp H.subtype).comp (intersection H g).subtype).codRestrict H
    (fun y => y.property)

def term (g : G) := ∑ y : H, extChar H ρ (g*y.val*g⁻¹) * conj (ρ.character y)

lemma positive (g : G) : ∃ n : ℕ, term H ρ g = (n : ℂ) := by
  let K := intersection H g
  let A : Representation ℂ K W := ρ.comp (twist H g)
  let B : Representation ℂ K W := ρ.comp K.subtype
  refine ⟨Fintype.card K * finrank ℂ (A.IntertwiningMap B), ?_⟩
  rw [Nat.cast_mul, ← dimension]
  unfold pair term
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul,
    ← Fintype.sum_subtype_add_sum_subtype (fun y : H => y ∈ K)]
  have out : ∀ y : {y : H // y ∉ K}, g*y.val.val*g⁻¹ ∉ H := fun y => y.property
  simp only [extChar, out, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro y _
  rw [dite_eq_left (show g*y.val.val*g⁻¹ ∈ H from y.property)]
  rfl

lemma normSum : pair (coind H.subtype ρ).character (coind H.subtype ρ).character =
    (Fintype.card H : ℂ)⁻¹ * ((Fintype.card H : ℂ)⁻¹ * ∑ g, term H ρ g) := by
  rw [byFormula]
  unfold pair term
  simp_rw [formula, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]

lemma inside [IsIrreducible ρ] (h : H) : term H ρ h.val = Fintype.card H := by
  have hh := (norm_one ρ).mp inferInstance
  unfold pair at hh
  rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Fintype.card_ne_zero), mul_one] at hh
  unfold term
  simp_rw [same]
  simpa [extChar] using hh

/-- grp.chars.mackey.proof, arbitrary subgroups. -/
theorem criterion [IsIrreducible ρ] :
    IsIrreducible (coind H.subtype ρ) ↔ ∀ g : G, g ∉ H → term H ρ g = 0 := by
  have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [norm_one, normSum, inv_mul_eq_iff_eq_mul₀ hn, inv_mul_eq_iff_eq_mul₀ hn, mul_one,
    ← Fintype.sum_subtype_add_sum_subtype (fun g => g ∈ H)]
  have hi : ∑ h : H, term H ρ h.val = (Fintype.card H : ℂ) * Fintype.card H := by
    simp_rw [inside]; simp [nsmul_eq_mul]
  rw [hi, add_eq_left]
  choose n hn' using positive H ρ
  simp_rw [hn']
  rw [← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [Subtype.forall]
/-- grp.chars.mackey.proof, normal subgroup specialization. -/
theorem normal [H.Normal] [IsIrreducible ρ] :
    IsIrreducible (coind H.subtype ρ) ↔
      ∀ g : G, g ∉ H → (fun y : H => ρ.character (MulAut.conjNormal g y)) ≠ ρ.character := by
  rw [criterion]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  let e : MulAut H := MulAut.conjNormal g
  let A : Representation ℂ H W := ρ.comp e.toMonoidHom
  have ha : A.character = fun y => ρ.character (e y) := rfl
  have hi : IsIrreducible A := by
    rw [norm_one, ha]
    have h := (norm_one ρ).mp inferInstance
    unfold pair at *
    rw [← h]
    congr 1
    exact Equiv.sum_comp e.toEquiv (fun y => ρ.character y * conj (ρ.character y))
  have ht : pair A.character ρ.character = (Fintype.card H : ℂ)⁻¹ * term H ρ g := by
    unfold pair term
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    rw [extChar, dite_eq_left (show g*y.val*g⁻¹ ∈ H from (e y).property)]
    rfl
  have hz : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ ↔ A.character ≠ ρ.character
  constructor
  · intro h he
    rw [he, (norm_one ρ).mp inferInstance, h, mul_zero] at ht
    exact one_ne_zero ht
  intro h
  have hn : ¬ Nonempty (ρ.Equiv A) := fun ⟨f⟩ => h (Representation.char_iso f).symm
  have ho : pair A.character ρ.character = 0 := by
    unfold pair
    simp_rw [conjugate]
    rw [← Nat.card_eq_fintype_card, char_orthonormal]
    simp [hn]
  rw [ht, mul_eq_zero] at ho
  exact ho.resolve_left (inv_ne_zero hz)

open DihedralGroup
variable {n : ℕ} [NeZero n]

def rotations (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := Set.range r
  one_mem' := ⟨0,rfl⟩
  mul_mem' := by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨i+j,rfl⟩
  inv_mem' := by rintro _ ⟨i,rfl⟩; exact ⟨-i,rfl⟩

def rot : ZMod n ≃ rotations n where
  toFun i := ⟨r i,i,rfl⟩
  invFun x := x.property.choose
  left_inv i := r.inj (Exists.choose_spec (show ∃ j, r j = r i from ⟨i,rfl⟩))
  right_inv x := Subtype.ext x.property.choose_spec

omit [NeZero n] in
lemma reflect (i j : ZMod n) : sr i * r j * (sr i)⁻¹ = r (-j) := by
  simp

omit [NeZero n] in
lemma rotate (i j : ZMod n) : r i * r j * (r i)⁻¹ = r j := by
  simp

instance : (rotations n).Normal where
  conj_mem := by
    rintro _ ⟨j,rfl⟩ (i|i)
    · exact ⟨j,(rotate i j).symm⟩
    · exact ⟨-j,(reflect i j).symm⟩

def line (k : ZMod n) : Representation ℂ (rotations n) ℂ where
  toFun h := ZMod.stdAddChar (rot.symm h * k) • LinearMap.id
  map_one' := by
    change ZMod.stdAddChar (rot.symm (rot (0 : ZMod n)) * k) • LinearMap.id = _
    simp; rfl
  map_mul' x y := by
    obtain ⟨i,rfl⟩ := rot.surjective x
    obtain ⟨j,rfl⟩ := rot.surjective y
    have eq : rot i * rot j = rot (i+j) := Subtype.ext (r_mul_r i j)
    rw [eq, rot.symm_apply_apply, rot.symm_apply_apply, rot.symm_apply_apply,
      add_mul, AddChar.map_add_eq_mul, mul_smul]
    ext
    simp [mul_comm]

lemma value (k : ZMod n) (i : ZMod n) :
    (line k).character (rot i) = ZMod.stdAddChar (i*k) := by
  change LinearMap.trace ℂ ℂ (ZMod.stdAddChar (rot.symm (rot i) * k) • LinearMap.id) = _
  simp [LinearMap.trace_id]

instance irreducibleLine (k : ZMod n) : IsIrreducible (line (n := n) k) := by
  rw [norm_one, pair]
  simp_rw [conjugate]
  have h (x : rotations n) : (line k).character x * (line k).character x⁻¹ = 1 := by
    obtain ⟨i,rfl⟩ := rot.surjective x
    rw [show (rot i)⁻¹ = rot (-i) from Subtype.ext rfl]
    rw [value, value, ← AddChar.map_add_eq_mul]
    simp
  simp [h, Fintype.card_ne_zero]

abbrev induced (n : ℕ) [NeZero n] (k : ZMod n) :=
  coind (rotations n).subtype (line k)

/-- grp.chars.eg-dihedral, reflections. -/
theorem reflections (k : ZMod n) (j : ZMod n) : (induced n k).character (sr j) = 0 := by
  apply vanishes
  rintro (i|i) ⟨t,ht⟩ <;> simp at ht

/-- grp.chars.eg-dihedral, the two halves of the conjugation sum. -/
theorem rotationsValue (k : ZMod n) (j : ZMod n) :
    (induced n k).character (r j) =
    ZMod.stdAddChar (j*k) + ZMod.stdAddChar (-j*k) := by
  have hc : Fintype.card (rotations n) = n := by
    rw [← Fintype.card_congr rot, ZMod.card]
  have hr (i : ZMod n) : extChar (rotations n) (line k) (r i) = ZMod.stdAddChar (i*k) := by
    rw [extChar, dite_eq_left (show r i ∈ rotations n from (rot i).property)]
    exact value k i
  rw [induced, formula, hc, ← Equiv.sum_comp (DihedralGroup.equivSum (n := n)).symm,
    Fintype.sum_sum_type]
  simp [DihedralGroup.equivSum, hr, ZMod.card, nsmul_eq_mul]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

/-- grp.chars.eg-dihedral, irreducibility. -/
theorem irreducible (k : ℤ) :
    IsIrreducible (induced n k) ↔ ¬ (n : ℤ) ∣ 2*k := by
  rw [induced, normal, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_ofNat]
  have flip (i j : ZMod n) : MulAut.conjNormal (sr i) (rot j) = rot (-j) :=
    Subtype.ext (reflect i j)
  constructor
  · intro h he
    apply h (sr 0) (by rintro ⟨i,hi⟩; cases hi)
    funext y
    obtain ⟨j,rfl⟩ := rot.surjective y
    rw [flip, value, value, neg_mul, ← mul_neg]
    rw [two_mul] at he
    rw [neg_eq_of_add_eq_zero_left he]
  · rintro h (i|i) hi he
    · exact hi ⟨i,rfl⟩
    have hh := congrFun he (rot 1)
    rw [flip, value, value, neg_mul, one_mul] at hh
    apply h
    rw [two_mul, ← neg_eq_iff_add_eq_zero]
    exact ZMod.injective_stdAddChar hh

/-- grp.chars.eg-dihedral, cosine form for arbitrary integer exponents. -/
theorem cosine (k j : ℤ) :
    (induced n k).character (r j) =
    2 * Complex.cos (2 * Real.pi * j * k / n) := by
  rw [rotationsValue, ← Int.cast_mul, ← Int.cast_neg, ← Int.cast_mul,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.cos]
  push_cast
  ring_nf
/-- grp.chars.eg-dihedral for the triangle. -/
theorem triangle :
    IsIrreducible (induced 3 1) ∧
    (∀ i : ZMod 3, (induced 3 1).character (r i) = if i = 0 then 2 else -1) ∧
    ∀ i : ZMod 3, (induced 3 1).character (sr i) = 0 := by
  have hi := (irreducible (n := 3) 1).mpr (by norm_num)
  generalize ht : (↑(1 : ℤ) : ZMod 3) = t at hi
  have ht1 : t = 1 := by rw [← ht, Int.cast_one]
  clear ht
  subst t
  refine ⟨by exact hi, ?_, reflections 1⟩
  have one : (induced 3 1).character (r 1) = -1 := by
    have hc := cosine (n := 3) 1 1
    generalize ht : (↑(1 : ℤ) : ZMod 3) = t at hc
    have ht1 : t = 1 := by rw [← ht, Int.cast_one]
    clear ht
    subst t
    norm_num at hc
    rw [hc]
    have eq : (2 : ℂ) * Real.pi / 3 = ↑(Real.pi - Real.pi / 3) := by push_cast; ring
    rw [eq, ← Complex.ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have two : (induced 3 1).character (r (-1)) = -1 := by
    rw [rotationsValue] at one ⊢
    rw [neg_neg, add_comm]
    exact one
  intro i
  rcases (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 by decide) i with rfl|rfl|rfl
  · rw [rotationsValue]; norm_num
  · simpa using one
  · simpa using two

def vertex : DihedralGroup 3 → Fin 3 → Fin 3
  | r i, x => x + (show Fin 3 from i)
  | sr i, x => -(x + (show Fin 3 from i))

def vertices : DihedralGroup 3 →* Equiv.Perm (Fin 3) where
  toFun g := {
    toFun := vertex g
    invFun := vertex g⁻¹
    left_inv := (show ∀ h x, vertex h⁻¹ (vertex h x) = x by decide) g
    right_inv := (show ∀ h x, vertex h (vertex h⁻¹ x) = x by decide) g }
  map_one' := Equiv.ext (show ∀ x, vertex 1 x = x by decide)
  map_mul' g h := Equiv.ext
    ((show ∀ a b x, vertex (a*b) x = vertex a (vertex b x) by decide) g h)

/-- grp.chars.eg-dihedral, identification with the permutations of three vertices. -/
theorem triangleGroup : Function.Bijective vertices := by
  have inj : Function.Injective vertices := by
    intro g h e
    have test : ∀ a b, vertex a 0 = vertex b 0 → vertex a 1 = vertex b 1 → a = b := by decide
    exact test g h (congrArg (fun f : Equiv.Perm (Fin 3) => f 0) e)
      (congrArg (fun f : Equiv.Perm (Fin 3) => f 1) e)
  apply (Fintype.bijective_iff_injective_and_card vertices).mpr
  exact ⟨inj, by rw [Fintype.card_perm, Fintype.card_fin]; decide⟩
