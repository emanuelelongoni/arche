import Arche.Lessons.Induction.Decomposition
import Arche.Lessons.Induction.Clifford
import Mathlib.GroupTheory.Nilpotent

/-!
# Representations of nilpotent groups are monomial (`grp.induction.monomial`)
-/
noncomputable section
namespace Arche.Lessons.Induction.Monomial
open Representation Module Support Decomposition Clifford
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

universe u v

section Abelian
variable {G : Type*} [Group G]

/-- A maximal abelian normal subgroup of a nilpotent group contains all elements that commute
with it: otherwise an element of the centraliser that is central modulo `A` can be added. -/
lemma selfCentralising [Group.IsNilpotent G] (A : Subgroup G) [A.Normal]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (max : ∀ B : Subgroup G, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → A ≤ B → B = A) :
    Subgroup.centralizer (A : Set G) ≤ A := by
  let C := Subgroup.centralizer (A : Set G)
  by_contra hC
  have ex : ∃ n, ¬ C ⊓ Subgroup.upperCentralSeries G n ≤ A := by
    obtain ⟨n, hn⟩ := Group.IsNilpotent.nilpotent (G := G)
    exact ⟨n, by rwa [hn, inf_top_eq]⟩
  let n := Nat.find ex
  have hn : ¬ C ⊓ Subgroup.upperCentralSeries G n ≤ A := Nat.find_spec ex
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Subgroup.upperCentralSeries_zero, inf_bot_eq] at hn
    exact hn bot_le
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hm' : C ⊓ Subgroup.upperCentralSeries G m ≤ A := by
    by_contra h
    have : n ≤ m := Nat.find_min' ex h
    omega
  obtain ⟨x, ⟨hxC, hxZ⟩, hxA⟩ := not_le_iff_exists_mem_notMem.mp hn
  rw [hm] at hxZ
  have cen : ∀ a ∈ A, a * x = x * a := fun a ha => Subgroup.mem_centralizer_iff.mp hxC a ha
  -- `x` is central modulo `A`
  have mod (y : G) : y * x * y⁻¹ * x⁻¹ ∈ A := by
    have h1 : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.upperCentralSeries G m :=
      Subgroup.mem_upperCentralSeries_succ_iff.mp hxZ y
    have h2 : x * y * x⁻¹ * y⁻¹ ∈ C := by
      rw [show x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) by group]
      exact mul_mem hxC ((inferInstance : C.Normal).conj_mem _ (inv_mem hxC) y)
    have := inv_mem (hm' ⟨h2, h1⟩)
    rwa [show (x * y * x⁻¹ * y⁻¹)⁻¹ = y * x * y⁻¹ * x⁻¹ by group] at this
  let B := Subgroup.closure ((A : Set G) ∪ {x})
  have AB : A ≤ B := fun a ha => Subgroup.subset_closure (Or.inl ha)
  have xB : x ∈ B := Subgroup.subset_closure (Or.inr rfl)
  have nB : B.Normal := ⟨fun b hb g => by
    induction hb using Subgroup.closure_induction with
    | mem b hb =>
      rcases hb with hb | rfl
      · exact AB ((inferInstance : A.Normal).conj_mem b hb g)
      · have := mul_mem (AB (mod g)) xB
        rwa [inv_mul_cancel_right] at this
    | one => simp
    | mul a b _ _ ha hb =>
      rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
      exact mul_mem ha hb
    | inv a _ ha =>
      rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
      exact inv_mem ha⟩
  have cB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
    intro a ha b hb
    induction ha, hb using Subgroup.closure_induction₂ with
    | mem a b ha hb =>
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact hA a ha b hb
      · exact cen a ha
      · exact (cen b hb).symm
      · rfl
    | one_left => simp
    | one_right => simp
    | mul_left a b c _ _ _ h1 h2 => exact (Commute.mul_left (a := a) (b := b) (c := c) h1 h2)
    | mul_right a b c _ _ _ h1 h2 => exact (Commute.mul_right (a := c) (b := a) (c := b) h1 h2)
    | inv_left a b _ _ h => exact (Commute.inv_left (a := a) (b := b) h)
    | inv_right a b _ _ h => exact (Commute.inv_right (a := a) (b := b) h)
  exact hxA (max B nB cB AB ▸ xB)

/-- A finite group has a maximal abelian normal subgroup. -/
lemma exists_maximal [Finite G] : ∃ A : Subgroup G, A.Normal ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
    ∀ B : Subgroup G, B.Normal → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → A ≤ B → B = A := by
  obtain ⟨A, hA⟩ := (Set.toFinite
    {A : Subgroup G | A.Normal ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a}).exists_maximal
    ⟨⊥, inferInstance, by simp⟩
  exact ⟨A, hA.1.1, hA.1.2, fun B hB hB' h => le_antisymm (hA.2 ⟨hB, hB'⟩ h) h⟩
end Abelian

section Step1
variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V)

/-- A nonzero representation contains an irreducible one. -/
lemma exists_irr [Nontrivial V] :
    ∃ U : Subrepresentation ρ, IsIrreducible U.toRepresentation := by
  obtain ⟨n, S, p, j, hS, hp, hj⟩ := splitSimple ρ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact absurd (by simpa using (hj v).symm) hv
  · exact ⟨S ⟨0, h⟩, hS _⟩

/-- On `V_θ` an abelian group acts by the scalars `θ a`. -/
lemma scalar_part (A : Subgroup G) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) {θ : A → ℂ}
    (hθ : θ ∈ Irr ℂ A) (a : A) {v : V} (hv : v ∈ part A ρ θ) : ρ a.1 v = θ a • v := by
  have : IsMulCommutative A := ⟨⟨fun a b => Subtype.ext (hA a a.2 b b.2)⟩⟩
  unfold part at hv
  induction hv using Submodule.iSup_induction' with
  | mem U v hv =>
    have : IsIrreducible U.1.toRepresentation := by
      obtain ⟨n, σ, _, h⟩ := hθ
      obtain ⟨e⟩ := iso_of_char σ U.1.toRepresentation (U.2.trans h.symm)
      exact irr_congr _ _ e
    have d := IsIrreducible.finrank_eq_one_of_isMulCommutative U.1.toRepresentation
    obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d
      (U.1.toRepresentation a)
    have h1 : θ a = c := by
      rw [← U.2, character, hc, map_smul, LinearMap.trace_id, d]; simp
    rw [h1]
    exact congrArg Subtype.val (congrArg (fun f => f ⟨v, hv⟩) hc)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]

/-- Step 1. A faithful irreducible representation of degree greater than `1` of a nilpotent group is
induced from an irreducible representation of a proper subgroup. -/
lemma proper_stabiliser [Group.IsNilpotent G] [IsIrreducible ρ] (hd : 1 < finrank ℂ V)
    (hf : Function.Injective ρ) : ∃ (T : Subgroup G) (U : Submodule ℂ V) (σ : Representation ℂ T U),
      T ≠ ⊤ ∧ IsIrreducible σ ∧ Nonempty (ρ.Equiv (coind T.subtype σ)) := by
  obtain ⟨A, nA, cA, max⟩ := exists_maximal (G := G)
  have self := selfCentralising A cA max
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨U, hU⟩ := exists_irr (res A ρ)
  let θ := U.toRepresentation.character
  have hθ : θ ∈ Irr ℂ A := irr_mem _
  obtain ⟨hI, hE⟩ := partB A ρ U
  refine ⟨stab A θ, part A ρ θ, (partT A ρ θ).toRepresentation, fun hT => ?_, hI, hE⟩
  -- if `T = G`, then `A` acts by scalars
  have all (v : V) : v ∈ part A ρ θ := by
    have h1 := span A ρ θ (part_ne A ρ U)
    have h2 (g : G) : cj θ g = θ := by
      have : g ∈ stab A θ := by rw [hT]; trivial
      exact this
    simp_rw [h2] at h1
    rw [iSup_const] at h1
    rw [h1]; trivial
  have scal (a : A) (v : V) : ρ a.1 v = θ a • v := scalar_part ρ A cA hθ a (all v)
  have central (a : G) (ha : a ∈ A) (g : G) : a * g = g * a := by
    apply hf
    rw [map_mul, map_mul]
    ext v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, scal ⟨a, ha⟩, scal ⟨a, ha⟩, map_smul]
  have top (g : G) : g ∈ A := self (Subgroup.mem_centralizer_iff.mpr fun a ha => central a ha g)
  have : IsMulCommutative G := ⟨⟨fun a b => cA a (top a) b (top b)⟩⟩
  have := IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  omega
end Step1

section Step2
variable {G : Type*} [Group G] [Finite G]

/-- Inducing from the whole group changes nothing. -/
lemma ind_top (φ : G → ℂ) (hφ : ∀ g x, φ (g * x * g⁻¹) = φ x) :
    ind (⊤ : Subgroup G).subtype (fun h => φ h.1) = φ := by
  ext x
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [ind_subgroup]
  simp only [Subgroup.mem_top, dite_true, hφ]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    show Nat.card {x : G // True} = Nat.card G from Subgroup.card_top, inv_mul_cancel_left₀ hc]

/-- Induction in stages, with the smaller subgroup written as a subgroup of `G`. -/
lemma ind_map (T : Subgroup G) (H : Subgroup T) (φ : H → ℂ) :
    ind T.subtype (ind H.subtype φ) = ind (H.map T.subtype).subtype
      (fun x => φ ((H.equivMapOfInjective T.subtype T.subtype_injective).symm x)) := by
  rw [ind_stages, ← ind_equiv (H.equivMapOfInjective T.subtype T.subtype_injective)
    (H.map T.subtype).subtype]
  simp only [MulEquiv.symm_apply_apply]
  rfl

omit [Finite G] in
/-- Step 2, a kernel `K`: the functions in the induced space are constant on the cosets of `K`, so
inducing from `H/K` to `G/K` gives the same representation of `G`. -/
lemma from_quotient (K : Subgroup G) [K.Normal] (H : Subgroup (G ⧸ K)) (L : Representation ℂ H ℂ) :
    Nonempty (Representation.Equiv ((coind H.subtype L).comp (QuotientGroup.mk' K))
      (coind (H.comap (QuotientGroup.mk' K)).subtype
        (L.comp ((QuotientGroup.mk' K).subgroupComap H)))) := by
  let q := QuotientGroup.mk' K
  let F : coindV H.subtype L →ₗ[ℂ]
      coindV (H.comap q).subtype (L.comp (q.subgroupComap H)) :=
    { toFun := fun f => ⟨fun g => f.1 (q g), fun h g => by
        change f.1 (q (h.1 * g)) = L (q.subgroupComap H h) (f.1 (q g))
        rw [map_mul]
        exact f.2 (q.subgroupComap H h) (q g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bij : Function.Bijective F := by
    constructor
    · intro a b h
      ext x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
      exact congrArg (fun f : coindV (H.comap q).subtype (L.comp (q.subgroupComap H)) => f.1 g) h
    · intro f
      have const (a b : G) (h : QuotientGroup.leftRel K a b) : f.1 a = f.1 b := by
        have hk : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp h
        have hk' : b * a⁻¹ ∈ K := by
          have := (inferInstance : K.Normal).conj_mem _ hk a
          rwa [show a * (a⁻¹ * b) * a⁻¹ = b * a⁻¹ by group] at this
        have q1 : q (b * a⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hk'
        let h : H.comap q := ⟨b * a⁻¹, by rw [Subgroup.mem_comap, q1]; exact one_mem _⟩
        have e1 : q.subgroupComap H h = 1 := Subtype.ext q1
        have := f.2 h a
        change f.1 (b * a⁻¹ * a) = L (q.subgroupComap H h) (f.1 a) at this
        rw [inv_mul_cancel_right, e1, map_one] at this
        exact this.symm
      refine ⟨⟨Quotient.lift f.1 const, ?_⟩, ?_⟩
      · intro h x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
        obtain ⟨⟨a⟩, ha⟩ := h
        exact f.2 ⟨a, ha⟩ g
      · ext g; rfl
  exact ⟨.mk (LinearEquiv.ofBijective F bij) fun g => by ext f x; rfl⟩

/-- Step 2, by induction on the order of the group. -/
lemma monomial_aux (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G] (V : Type v)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [IsIrreducible ρ], Nat.card G = n →
    ∃ (H : Subgroup G) (L : Representation ℂ H ℂ), Nonempty (ρ.Equiv (coind H.subtype L)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ _ V _ _ _ ρ _ hn
  have nt : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (finrank_pos (R := ℂ) (M := V))) with h1 | h1
  · -- degree one: `H = G`
    let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [← h1, finrank_self])
    let L : Representation ℂ G ℂ := e.conjRingEquiv.toMonoidHom.comp ρ
    let E : ρ.Equiv L := .mk e fun g => by ext v; simp [L]
    refine ⟨⊤, L.comp (⊤ : Subgroup G).subtype, iso_of_char _ _ ?_⟩
    rw [coind_character, char_iso E]
    exact ind_top L.character fun g x => L.char_conj x g
  by_cases hf : Function.Injective ρ
  · -- faithful: the first step and induction in stages
    obtain ⟨T, U, σ, hT, hσ, ⟨e⟩⟩ := proper_stabiliser ρ h1 hf
    have lt : Nat.card T < n := by
      rw [← hn]
      exact lt_of_le_of_ne (Subgroup.card_le_card_group T) fun h => hT (T.card_eq_iff_eq_top.mp h)
    obtain ⟨H, L, ⟨e'⟩⟩ := ih _ lt T U σ rfl
    refine ⟨H.map T.subtype,
      L.comp (H.equivMapOfInjective T.subtype T.subtype_injective).symm.toMonoidHom,
      iso_of_char _ _ ?_⟩
    rw [char_iso e, coind_character, coind_character, char_iso e', coind_character, ind_map]
    rfl
  · -- pass to the quotient by the kernel
    let K : Subgroup G := ρ.ker
    have hK : K ≠ ⊥ := fun h => hf ((MonoidHom.ker_eq_bot_iff ρ).mp h)
    let τ : Representation ℂ (G ⧸ K) V := QuotientGroup.lift K ρ fun g hg => hg
    have hτ (g : G) : τ (QuotientGroup.mk' K g) = ρ g := rfl
    have : IsIrreducible τ := by
      have nt : Nontrivial (Subrepresentation τ) := ⟨⊥, ⊤, fun h =>
        (bot_ne_top : (⊥ : Submodule ℂ V) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)⟩
      refine { eq_bot_or_eq_top := fun A => ?_ }
      let B : Subrepresentation ρ := ⟨A.toSubmodule, fun g v hv =>
        A.apply_mem_toSubmodule (QuotientGroup.mk' K g) hv⟩
      rcases eq_bot_or_eq_top B with h | h
      · exact Or.inl (Subrepresentation.toSubmodule_injective
          (show A.toSubmodule = ⊥ from congrArg Subrepresentation.toSubmodule h))
      · exact Or.inr (Subrepresentation.toSubmodule_injective
          (show A.toSubmodule = ⊤ from congrArg Subrepresentation.toSubmodule h))
    have lt : Nat.card (G ⧸ K) < n := by
      have h2 := K.card_eq_card_quotient_mul_card_subgroup
      have h3 : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK
      have h4 : 0 < Nat.card (G ⧸ K) := Nat.card_pos
      rw [hn] at h2
      nlinarith
    obtain ⟨H, L, ⟨e⟩⟩ := ih _ lt (G ⧸ K) V τ rfl
    obtain ⟨e'⟩ := from_quotient K H L
    let e'' : ρ.Equiv ((coind H.subtype L).comp (QuotientGroup.mk' K)) :=
      .mk e.toLinearEquiv fun g => LinearMap.ext fun v => IntertwiningMap.isIntertwining τ _
        e.toIntertwiningMap (QuotientGroup.mk' K g) v
    exact ⟨_, _, ⟨e''.trans e'⟩⟩

/-- `grp.induction.monomial.proof`, the theorem. A representation of degree `1` is one on `ℂ`. -/
theorem monomial (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G] (V : Type v)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [IsIrreducible ρ] :
    ∃ (H : Subgroup G) (L : Representation ℂ H ℂ), Nonempty (ρ.Equiv (coind H.subtype L)) :=
  monomial_aux _ G V ρ rfl
end Step2

section Step3
variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]

/-- `grp.induction.monomial.proof`, the matrices: in the basis of the functions `f_i` that are `1`
at `g_i` and vanish outside `H g_i`, each row and each column has exactly one entry that is
not `0`. The index `i` runs through representatives of the cosets `H g`. -/
theorem matrices (ρ : Representation ℂ G V) (H : Subgroup G) (L : Representation ℂ H ℂ)
    (e : ρ.Equiv (coind H.subtype L)) :
    ∃ (T : Set G) (b : Basis T ℂ V), ∀ x : G,
      (∀ i, ∃! j, LinearMap.toMatrix b b (ρ x) i j ≠ 0) ∧
      (∀ j, ∃! i, LinearMap.toMatrix b b (ρ x) i j ≠ 0) := by
  obtain ⟨T, c, _⟩ := H.exists_isComplement_right 1
  have fac (g : G) : g = (c.equiv g).1.1 * (c.equiv g).2.1 := (c.equiv_fst_mul_equiv_snd g).symm
  have uniq (h : H) (r : T) : c.equiv (h.1 * r.1) = (h, r) := c.equiv.apply_symm_apply (h, r)
  have split (h : H) (g : G) : c.equiv (h.1 * g) = (h * (c.equiv g).1, (c.equiv g).2) := by
    have : h.1 * g = (h * (c.equiv g).1).1 * (c.equiv g).2.1 := by
      rw [Subgroup.coe_mul, mul_assoc, ← fac g]
    rw [this, uniq]
  have right (h : H) (g : G) : (c.equiv (h.1 * g)).2 = (c.equiv g).2 := by rw [split]
  have Lne (h : H) (z : ℂ) (hz : z ≠ 0) : L h z ≠ 0 := fun q =>
    hz ((L.apply_bijective h).1 (q.trans (map_zero _).symm))
  -- a function in the induced space is determined by its values at the representatives
  let ev : coindV H.subtype L →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun f r => f.1 r.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : Function.Bijective ev := by
    constructor
    · intro f f' h
      ext g
      rw [fac g]
      exact (f.2 _ _).trans ((congrArg (L _) (congrFun h (c.equiv g).2)).trans (f'.2 _ _).symm)
    · intro a
      refine ⟨⟨fun g => L (c.equiv g).1 (a (c.equiv g).2), fun h g => ?_⟩, ?_⟩
      · change L (c.equiv (h.1 * g)).1 (a (c.equiv (h.1 * g)).2) = L h (L _ _)
        rw [split, ← mul_apply_eq_comp, ← map_mul]
      · funext r
        change L (c.equiv r.1).1 (a (c.equiv r.1).2) = a r
        have := uniq 1 r
        rw [show ((1 : H) : G) * r.1 = r.1 from one_mul _] at this
        rw [this, map_one]; rfl
  let E := LinearEquiv.ofBijective ev hev
  let b : Basis T ℂ V := Basis.ofEquivFun (e.toLinearEquiv.trans E)
  refine ⟨T, b, fun x => ?_⟩
  -- the entry at `(i, j)` is the value of `x f_j` at `g_i`
  have entry (i j : T) : LinearMap.toMatrix b b (ρ x) i j ≠ 0 ↔ (c.equiv (i.1 * x)).2 = j := by
    have h1 : LinearMap.toMatrix b b (ρ x) i j = (E.symm (Pi.single j 1)).1 (i.1 * x) := by
      rw [LinearMap.toMatrix_apply]
      have h2 : e (b j) = E.symm (Pi.single j 1) := by
        have h5 : (e.toLinearEquiv.trans E) (b j) = Pi.single j 1 := by
          have h6 : b.equivFun = e.toLinearEquiv.trans E := Basis.equivFun_ofEquivFun _
          rw [← h6]
          ext i
          simp [Pi.single_apply, eq_comm]
        exact E.injective (h5.trans (E.apply_symm_apply _).symm)
      have h3 : e (ρ x (b j)) = coind H.subtype L x (e (b j)) :=
        IntertwiningMap.isIntertwining ρ _ e.toIntertwiningMap x (b j)
      change (e (ρ x (b j))).1 i.1 = _
      rw [h3, h2]; rfl
    have h4 (r : T) : (E.symm (Pi.single j 1)).1 r.1 = (Pi.single j 1 : T → ℂ) r :=
      congrFun (E.apply_symm_apply (Pi.single j 1)) r
    rw [h1]
    conv_lhs => rw [fac (i.1 * x)]
    rw [show (E.symm (Pi.single j 1)).1 ((c.equiv (i.1 * x)).1.1 * (c.equiv (i.1 * x)).2.1) =
      L (c.equiv (i.1 * x)).1 ((E.symm (Pi.single j 1)).1 (c.equiv (i.1 * x)).2.1) from
      (E.symm (Pi.single j 1)).2 _ _, h4]
    by_cases q : (c.equiv (i.1 * x)).2 = j
    · rw [q, Pi.single_eq_same]
      exact iff_of_true (Lne _ _ one_ne_zero) rfl
    · rw [Pi.single_eq_of_ne q, map_zero]
      exact iff_of_false (fun h => h rfl) q
  simp_rw [entry]
  refine ⟨fun i => ⟨_, rfl, fun j h => h.symm⟩, fun j => ⟨(c.equiv (j.1 * x⁻¹)).2, ?_, ?_⟩⟩
  · -- the cosets are permuted
    have h1 : j.1 * x⁻¹ = _ := fac (j.1 * x⁻¹)
    have h2 := right (c.equiv (j.1 * x⁻¹)).1 ((c.equiv (j.1 * x⁻¹)).2.1 * x)
    rw [← mul_assoc, ← h1, inv_mul_cancel_right] at h2
    have h3 := uniq 1 j
    rw [show ((1 : H) : G) * j.1 = j.1 from one_mul _] at h3
    rw [h3] at h2
    exact h2.symm
  · intro i hi
    have h1 : i.1 * x = _ := fac (i.1 * x)
    rw [hi] at h1
    have h2 : j.1 * x⁻¹ = ((c.equiv (i.1 * x)).1⁻¹ : H).1 * i.1 := by
      rw [Subgroup.coe_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h1, mul_inv_cancel_right]
    rw [h2, uniq]

/-- `grp.induction.monomial.proof`, the matrices, for every irreducible representation of a
nilpotent group. -/
theorem monomialMatrices [Group.IsNilpotent G] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [IsIrreducible ρ] : ∃ (T : Set G) (b : Basis T ℂ V), ∀ x : G,
      (∀ i, ∃! j, LinearMap.toMatrix b b (ρ x) i j ≠ 0) ∧
      (∀ j, ∃! i, LinearMap.toMatrix b b (ρ x) i j ≠ 0) := by
  obtain ⟨H, L, ⟨e⟩⟩ := monomial G V ρ
  exact matrices ρ H L e
end Step3
end Arche.Lessons.Induction.Monomial
