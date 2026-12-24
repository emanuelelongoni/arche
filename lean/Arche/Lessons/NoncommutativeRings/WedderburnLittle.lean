import Mathlib
import Arche.Lessons.NoncommutativeRings.MaximalSubfield
import Arche.Lessons.NoncommutativeRings.SkolemNoether
namespace Arche.Lessons.NoncommutativeRings.WedderburnLittle
open MaximalSubfield (MaxField squareDim)

open Polynomial IntermediateField MulAction
lemma iso {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
    [Fintype L] [Fintype M] (h : Fintype.card L = Fintype.card M) :
    Nonempty (L ≃ₐ[K] M) := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_monoid_generator (α := Lˣ)
  have gen : K⟮(a:L)⟯ = ⊤ := by
    apply top_unique
    intro x _
    by_cases h0 : x = 0
    · rw [h0]; exact zero_mem _
    obtain ⟨n,hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (ha (Units.mk0 x h0))
    have hx : (a:L)^n = x := by simpa using congrArg Units.val hn
    rw [← hx]
    exact pow_mem (mem_adjoin_simple_self K _) _
  have : Module.Finite K L := Module.Finite.of_finite
  have hi := Algebra.IsIntegral.isIntegral (R := K) (a:L)
  let e := ((adjoinRootEquivAdjoin K hi).trans (equivOfEq gen)).trans topEquiv
  have hd : minpoly K (a:L) ∣ X ^ Fintype.card M - X := by
    apply minpoly.dvd
    simp [← h,FiniteField.pow_card]
  have hs := (FiniteField.isSplittingField_sub M K).splits
  have hne : Polynomial.map (algebraMap K M) (X ^ Fintype.card M - X) ≠ 0 := by
    simpa using (X_pow_sub_X_ne_zero Fintype.one_lt_card :
      (X ^ Fintype.card M - X : M[X]) ≠ 0)
  have hp := hs.of_dvd hne (Polynomial.map_dvd (algebraMap K M) hd)
  obtain ⟨y,hy⟩ := hp.exists_eval_eq_zero (by rw [degree_map]; exact (minpoly.degree_pos hi).ne')
  rw [eval_map] at hy
  let g := (AdjoinRoot.liftAlgHom _ (Algebra.ofId K M) y hy).comp e.symm.toAlgHom
  exact ⟨AlgEquiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨g.toRingHom.injective,h⟩)⟩

lemma cover {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (h : ∀ g : G, ∃ u : G, u⁻¹*g*u ∈ H) : ∀ g : G, g ∈ H := by
  classical
  let _ := Fintype.ofFinite G
  let X := G ⧸ H
  let _ := Fintype.ofFinite X
  have : Subsingleton (orbitRel.Quotient G X) :=
    (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
  have hs := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [Fintype.card_eq_one_iff.mpr ⟨⟦(↑(1:G) : G ⧸ H)⟧,fun _ => Subsingleton.elim _ _⟩,
    one_mul] at hs
  have pos (g : G) : 1 ≤ Fintype.card (fixedBy X g) := by
    obtain ⟨u,hu⟩ := h g
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨(↑u : G ⧸ H),mem_fixedBy.mpr ?_⟩⟩
    change (↑(g*u) : G ⧸ H) = ↑u
    exact (QuotientGroup.eq.mpr (by rw [← mul_assoc]; exact hu)).symm
  intro g
  by_contra hg
  have lt : 1 < Fintype.card (fixedBy X (1:G)) := by
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    refine ⟨⟨⟨(↑(1:G) : G ⧸ H),mem_fixedBy.mpr (one_smul _ _)⟩,
      ⟨(↑g : G ⧸ H),mem_fixedBy.mpr (one_smul _ _)⟩,fun he => hg ?_⟩⟩
    simpa using QuotientGroup.eq.mp (congrArg Subtype.val he)
  have bad := Finset.sum_lt_sum (s := Finset.univ) (fun g _ => pos g)
    ⟨1,Finset.mem_univ _,lt⟩
  rw [hs] at bad
  simp at bad

variable {D : Type*} [DivisionRing D] [Finite D]
local notation "Z" => Subring.center D

lemma extend (x : D) : ∃ S : Subalgebra Z D, x ∈ S ∧ IsField S ∧
    ∀ T : Subalgebra Z D, IsField T → S ≤ T → T ≤ S := by
  classical
  let U := Algebra.adjoin Z ({x} : Set D)
  let _ : CommRing U := { U.toRing with mul_comm := fun a b => mul_comm' a b }
  let s := {S : Subalgebra Z D | x ∈ S ∧ IsField S}
  have fin : s.Finite := Set.finite_univ.subset (Set.subset_univ _)
  obtain ⟨S,⟨hx,hS⟩,hm⟩ := fin.exists_maximal
    ⟨U,Algebra.subset_adjoin (Set.mem_singleton x),Finite.isField_of_domain U⟩
  exact ⟨S,hx,hS,fun T ht le => hm ⟨le hx,ht⟩ le⟩

set_option maxHeartbeats 800000 in
/-- ring.witt.wedderburn.proof-by-conjugates -/
theorem commutative (D : Type*) [DivisionRing D] [Finite D] : ∀ x y : D, x*y = y*x := by
  classical
  have : Algebra.IsCentral (Subring.center D) D := by
    constructor
    intro x hx
    exact Algebra.mem_bot.mpr ⟨⟨x,Subring.mem_center_iff.mpr
      (Subalgebra.mem_center_iff.mp hx)⟩,rfl⟩
  have : Module.Finite (Subring.center D) D := Module.Finite.of_finite
  obtain ⟨L,_,hl,hmax⟩ := extend (0:D)
  let _ := hl.toField
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite (Subring.center D)
  have hL := squareDim L.val (by unfold MaxField; rw [L.range_val]; exact hmax)
  let F : Lˣ →* Dˣ := Units.map L.val.toMonoidHom
  have all : ∀ g : Dˣ, g ∈ F.range := by
    apply cover
    intro g
    obtain ⟨M,hg,hm,hmax'⟩ := extend (g:D)
    let _ := hm.toField
    let _ := Fintype.ofFinite M
    have hM := squareDim M.val (by unfold MaxField; rw [M.range_val]; exact hmax')
    have dim : Module.finrank (Subring.center D) L = Module.finrank (Subring.center D) M := by
      nlinarith
    have card : Fintype.card L = Fintype.card M := by
      rw [Module.card_eq_pow_finrank (K := Subring.center D),
        Module.card_eq_pow_finrank (K := Subring.center D) (V := M),dim]
    obtain ⟨e⟩ := iso (K := Subring.center D) card
    obtain ⟨u,hu⟩ := SkolemNoether.conjugate L.val (M.val.comp e.toAlgHom)
    obtain ⟨l,he⟩ := e.surjective (⟨g,hg⟩ : M)
    have hgl : (g:D) = ↑u * (l:D) * ↑u⁻¹ := by
      simpa [he] using hu l
    have hl0 : l ≠ 0 := by
      intro h
      rw [h] at hgl
      simp at hgl
    refine ⟨u,Units.mk0 l hl0,Units.ext ?_⟩
    change (l:D) = ↑u⁻¹ * (g:D) * ↑u
    rw [hgl]
    simp [mul_assoc]
  have mem (x : D) : x ∈ L := by
    by_cases h : x = 0
    · rw [h]; exact zero_mem _
    obtain ⟨a,ha⟩ := all (Units.mk0 x h)
    exact (show (↑(a:L) : D) = x from congrArg Units.val ha) ▸ (a:L).property
  intro x y
  exact congrArg Subtype.val (hl.mul_comm (⟨x,mem x⟩ : L) ⟨y,mem y⟩)
end Arche.Lessons.NoncommutativeRings.WedderburnLittle
