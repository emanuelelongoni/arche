import Arche.Lessons.Induction.Support

noncomputable section
open Representation Module Finset
open Arche.Lessons.Induction.Support
namespace Arche.Lessons.Astra.ClaimsCharacters1.Methane

abbrev G := Equiv.Perm (Fin 4)
def fixed (g : G) := (univ.filter fun i => g i = i).card
def std (g : G) : ℤ := fixed g - (1 : ℤ)
def parity (g : G) : ℤ := Equiv.Perm.sign g
def vib (g : G) : ℤ := (fixed g + (1:ℤ)) * std g - std g - parity g * std g
def two (g : G) : ℤ := vib g - 1 - std g - std g

set_option maxHeartbeats 1000000 in
lemma tally : (∑ g : G, std g * std g⁻¹) = 24 ∧ (∑ g : G, two g * two g⁻¹) = 24 := by
  decide +kernel


/-- Act on a function on the four vertices by permuting coordinates.
The sum-zero part gives ordinary space for the centred tetrahedron. -/
def vertices : Representation ℂ G (Fin 4 → ℂ) where
  toFun g := { toFun := fun x i => x (g⁻¹ i)
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' g h := by ext; simp

lemma vertices_trace : vertices.character = fun g => (fixed g : ℂ) := by
  funext g
  rw [character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 4)), Matrix.trace]
  simp [vertices, Pi.single_apply, fixed, eq_comm]
  simp [Equiv.eq_symm_apply, eq_comm]

def total : (Fin 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' k x := by simp [mul_sum]

def space : Subrepresentation vertices where
  toSubmodule := LinearMap.ker total
  apply_mem_toSubmodule g v hv := by
    change ∑ i, v (g⁻¹ i) = 0
    rw [Equiv.sum_comp]
    exact hv

def center : (Fin 4 → ℂ) →ₗ[ℂ] space.toSubmodule where
  toFun v := ⟨fun i => v i - (∑ j, v j) / 4, by
    change ∑ i, (v i - (∑ j, v j) / 4) = 0
    simp [sum_sub_distrib]; ring⟩
  map_add' x y := by ext; simp [sum_add_distrib]; ring
  map_smul' k x := by ext; simp [← mul_sum]; ring

lemma space_trace : space.toRepresentation.character = fun g => (std g : ℂ) := by
  funext g
  let av : (Fin 4 → ℂ) →ₗ[ℂ] ℂ := (4 : ℂ)⁻¹ • total
  let j : ℂ →ₗ[ℂ] (Fin 4 → ℂ) := LinearMap.pi fun _ => LinearMap.id
  let i := space.toSubmodule.subtype
  let r := space.toRepresentation g
  have e : vertices g = (i.comp r).comp center + j.comp av := by
    apply LinearMap.ext; intro v; funext t
    change v (g⁻¹ t) = (v (g⁻¹ t) - (∑ k, v k)/4) + 4⁻¹ * (∑ k, v k)
    ring
  have h : center.comp (i.comp r) = r := by
    ext x t
    change (r x).val t - (∑ k, (r x).val k) / 4 = (r x).val t
    rw [show ∑ k, (r x).val k = 0 from (r x).property]
    ring
  have c : av.comp j = 1 := by
    apply LinearMap.ext; intro x
    change 4⁻¹ * (∑ _ : Fin 4, x) = x
    simp
  have q := congrFun vertices_trace g
  change LinearMap.trace ℂ _ (vertices g) = _ at q
  rw [e, map_add, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' av, h, c, LinearMap.trace_one] at q
  change LinearMap.trace ℂ _ r = _
  simp only [finrank_self, Nat.cast_one] at q
  simp [std, ← q]


def signLine : Representation ℂ G ℂ :=
  (algebraMap ℂ (End ℂ ℂ)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign))

lemma sign_trace : signLine.character = fun g => (parity g : ℂ) := by
  funext g
  change LinearMap.trace ℂ ℂ (algebraMap ℂ (End ℂ ℂ) (parity g : ℂ)) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one]; simp

section
variable {H V W : Type*} [Group H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

lemma prod_trace (ρ : Representation ℂ H V) (σ : Representation ℂ H W) :
    (ρ.prod σ).character = ρ.character + σ.character := by
  funext g
  exact LinearMap.trace_prodMap' _ _

lemma chars_add {x y : H → ℂ} (hx : x ∈ Chars ℂ H) (hy : y ∈ Chars ℂ H) :
    x + y ∈ Chars ℂ H := by
  obtain ⟨_,ρ,rfl⟩ := hx
  obtain ⟨_,σ,rfl⟩ := hy
  rw [← prod_trace]
  exact char_mem _

def liftRow (f : H → ℤ) : H → ℂ := fun g => (f g : ℂ)

variable [Finite H]

lemma tally_pr [Fintype H] (x y : H → ℤ) :
    pr (liftRow x) (liftRow y) =
      (Nat.card H : ℂ)⁻¹ * ↑(∑ g : H, x g * y g⁻¹) := by
  unfold pr
  rw [Subsingleton.elim (Fintype.ofFinite H) (inferInstance : Fintype H)]
  simp [liftRow]

lemma irred [Fintype H] (x : H → ℤ) (hv : liftRow x ∈ Virt ℂ H)
    (hn : ∑ g, x g * x g⁻¹ = (Fintype.card H : ℤ)) {d : ℕ} (hd : x 1 = d) :
    liftRow x ∈ Irr ℂ H := by
  refine irr_of_norm hv ?_ (n := d) (by simp [liftRow,hd])
  rw [tally_pr, hn, Nat.card_eq_fintype_card, Int.cast_natCast, inv_mul_cancel₀]
  exact_mod_cast Fintype.card_pos.ne'

lemma trivial_irred : (1 : H → ℂ) ∈ Irr ℂ H := by
  refine irr_of_norm (AddSubgroup.subset_closure chars_one) ?_ (n := 1) (by simp)
  simp [pr, ← Nat.card_eq_fintype_card, Nat.card_pos.ne']
end

abbrev shift := space.toRepresentation
/-- Axial vectors transform by the spatial action and the orientation sign. -/
abbrev turn := signLine.tprod shift
/-- The five atoms are four vertices and one fixed centre. -/
abbrev atoms := vertices.prod (Representation.trivial ℂ G ℂ)
abbrev displacement := atoms.tprod shift
def full (g : G) : ℤ := (fixed g + (1:ℤ)) * std g

lemma displacement_trace : displacement.character = liftRow full := by
  rw [char_tensor, prod_trace, vertices_trace, space_trace]
  funext g
  simp [liftRow,full,character, Representation.trivial]

lemma remaining :
    displacement.character - shift.character - turn.character = liftRow vib := by
  rw [displacement_trace, char_tensor, sign_trace, space_trace]
  funext g
  simp [vib, full, liftRow]

lemma irr3 : liftRow std ∈ Irr ℂ G := by
  apply irred _ _ _ (d := 3)
  · decide
  · rw [show liftRow std = shift.character from space_trace.symm]
    exact AddSubgroup.subset_closure (char_mem _)
  · rw [tally.1]
    decide

lemma irr2 : liftRow two ∈ Irr ℂ G := by
  refine irred _ ?_ ?_ (d := 2) (by decide)
  · have e : liftRow two = liftRow vib - 1 - shift.character - shift.character := by
      rw [space_trace]
      funext g
      simp [liftRow, two]
    rw [e, ← remaining]
    have h (ρ : G → ℂ) (hρ : ρ ∈ Chars ℂ G) : ρ ∈ Virt ℂ G := AddSubgroup.subset_closure hρ
    repeat' first | apply sub_mem | exact h _ (char_mem _) | exact h _ chars_one
  · rw [tally.2]
    decide



lemma parts : liftRow vib = 1 + liftRow two + liftRow std + liftRow std := by
  funext g
  simp [liftRow,two]; ring

/-- One copy of each of the three different simple rows. -/
def once (g : G) : ℤ := 1 + two g + std g

lemma once_char : liftRow once ∈ Chars ℂ G := by
  have e : liftRow once = 1 + liftRow two + liftRow std := by
    funext g
    simp [liftRow,once]
  rw [e]
  exact chars_add (chars_add chars_one (irr_sub irr2)) (irr_sub irr3)

lemma once_inner : pr (liftRow vib) (liftRow once) = 4 := by
  rw [tally_pr, show (∑ g, vib g * once g⁻¹) = 96 by decide +kernel,
      Nat.card_eq_fintype_card, show Fintype.card G = 24 by decide]
  norm_num

section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

/-- On the multiplicity space the force map acts by postcomposition. -/
def post (R : ρ.IntertwiningMap ρ) : End ℂ (σ.IntertwiningMap ρ) where
  toFun T := R.comp T
  map_add' T U := by
    apply IntertwiningMap.ext; apply LinearMap.ext; intro x
    exact map_add R (T x) (U x)
  map_smul' a T := by
    apply IntertwiningMap.ext; apply LinearMap.ext; intro x
    exact map_smul R a (T x)

lemma lifts (hρ : ρ.character = liftRow vib) (hσ : σ.character = liftRow once)
    (R : ρ.IntertwiningMap ρ) (a : ℂ) (ha : End.HasEigenvalue R.toLinearMap a) :
    ∃ T, (post ρ σ R).HasEigenvector a T := by
  let E : Subrepresentation ρ := ⟨End.eigenspace R.toLinearMap a, by
    intro g v hv
    rw [End.mem_eigenspace_iff] at hv ⊢
    change R (ρ g v) = _
    rw [R.isIntertwining]
    change ρ g (R.toLinearMap v) = _
    rw [hv,map_smul]⟩
  let j : E.toRepresentation.IntertwiningMap ρ := ⟨E.toSubmodule.subtype, fun _ => rfl⟩
  have positive : 0 < finrank ℂ (E.toRepresentation.IntertwiningMap ρ) := by
    obtain ⟨v,hv,hne⟩ := ha.exists_hasEigenvector
    apply finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨j, fun e => hne (congrArg (fun T : E.toRepresentation.IntertwiningMap ρ =>
      T ⟨v,hv⟩) e)⟩
  have eq : σ.character + σ.character = ρ.character + (1 + liftRow two) := by
    rw [hρ,hσ,parts]
    funext g
    simp [liftRow,once]
    ring
  obtain ⟨_,B,hB⟩ := chars_add chars_one (irr_sub irr2)
  have e := congrArg (fun f => pr f E.toRepresentation.character) eq
  simp only [pr_add, ← hB, pr_char] at e
  have q : finrank ℂ (E.toRepresentation.IntertwiningMap σ) +
      finrank ℂ (E.toRepresentation.IntertwiningMap σ) =
      finrank ℂ (E.toRepresentation.IntertwiningMap ρ) +
      finrank ℂ (E.toRepresentation.IntertwiningMap B) := by exact_mod_cast e
  have d : 0 < finrank ℂ (σ.IntertwiningMap E.toRepresentation) := by
    have d' : (finrank ℂ (σ.IntertwiningMap E.toRepresentation) : ℂ) =
        finrank ℂ (E.toRepresentation.IntertwiningMap σ) := by
      rw [← pr_char, ← pr_char, pr_symm]
    have e' : finrank ℂ (σ.IntertwiningMap E.toRepresentation) =
        finrank ℂ (E.toRepresentation.IntertwiningMap σ) := by exact_mod_cast d'
    omega
  obtain ⟨T,hT⟩ := finrank_pos_iff_exists_ne_zero.mp d
  refine ⟨j.comp T, End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · apply IntertwiningMap.ext; apply LinearMap.ext; intro x
    exact End.mem_eigenspace_iff.mp (T x).property
  · intro he
    apply hT
    apply IntertwiningMap.ext; apply LinearMap.ext; intro x
    apply Subtype.ext
    exact congrArg (fun U : σ.IntertwiningMap ρ => U x) he

/-- This bounds every commuting map, including every symmetric one. -/
lemma bound (hρ : ρ.character = liftRow vib) (R : ρ.IntertwiningMap ρ)
    (s : Finset ℂ) (hs : ∀ x ∈ s, End.HasEigenvalue R.toLinearMap x) : s.card ≤ 4 := by
  obtain ⟨_,A,hA⟩ := once_char
  have d : finrank ℂ (A.IntertwiningMap ρ) = 4 := by
    have e := pr_char A ρ
    rw [hρ,hA,once_inner] at e
    exact_mod_cast e.symm
  choose v hv using fun x : ↥s => lifts ρ A hρ hA R x (hs x x.property)
  have q := ((post ρ A R).eigenvectors_linearIndependent' (fun x : ↥s => (x : ℂ))
    Subtype.coe_injective v hv).fintype_card_le_finrank
  rwa [d, Fintype.card_coe] at q
end
