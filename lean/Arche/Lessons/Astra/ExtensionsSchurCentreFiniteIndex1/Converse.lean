import Mathlib

namespace Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Converse

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {k : ℕ}

/-- Each conjugate is a commutator times g. The conjugation orbit is
therefore finite, and orbit-stabilizer counts its centralizer cosets. -/
lemma class_bound [Finite (commutator G)] (g : G) :
    (centralizer {g}).index ≠ 0 ∧ (centralizer {g}).index ≤ Nat.card (commutator G) := by
  let f := fun d : commutator G => (d : G) * g
  have incl : conjugatesOf g ⊆ Set.range f := by
    intro x hx
    obtain ⟨h,rfl⟩ := isConj_iff.mp hx
    refine ⟨⟨⁅h,g⁆,commutator_mem_commutator (mem_top h) (mem_top g)⟩,?_⟩
    change ⁅h,g⁆ * g = _
    rw [commutatorElement_def,inv_mul_cancel_right]
  have fin := Set.finite_range f
  have one : (conjugatesOf g).Nonempty := ⟨g,IsConj.refl g⟩
  rw [index_centralizer_eq_ncard]
  refine ⟨(Set.ncard_pos (fin.subset incl) |>.mpr one).ne',
    (Set.ncard_le_ncard incl fin).trans ?_⟩
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)

theorem converse (g : Fin k → G) (hg : closure (Set.range g) = ⊤)
    [Finite (commutator G)] :
    (center G).FiniteIndex ∧ (center G).index ≤ Nat.card (commutator G) ^ k := by
  let C := fun i => centralizer {g i}
  have eq : center G = ⨅ i, C i := by
    rw [center_eq_iInf hg]
    ext x
    simp [mem_iInf, C]
  rw [eq]
  -- The intersection quotient embeds into the product of the coset spaces.
  refine ⟨⟨index_iInf_ne_zero (fun i => (class_bound (g i)).1)⟩,
    (index_iInf_le C).trans ?_⟩
  calc
    _ ≤ ∏ _i : Fin k, Nat.card (commutator G) :=
      Finset.prod_le_prod fun i _ => (class_bound (g i)).2
    _ = _ := by simp

/-- Schur's direction needs no generating family: commutators depend
only on the two central cosets, then Schur applies to this finite set. -/
private lemma schur (h : (center G).FiniteIndex) : Finite (commutator G) := by
  let f := fun p : (G ⧸ center G) × (G ⧸ center G) => ⁅p.1.out,p.2.out⁆
  have incl : commutatorSet G ⊆ Set.range f := by
    rintro _ ⟨a,b,rfl⟩
    obtain ⟨⟨u,hu⟩,eu⟩ := QuotientGroup.mk_out_eq_mul (center G) a
    obtain ⟨⟨v,hv⟩,ev⟩ := QuotientGroup.mk_out_eq_mul (center G) b
    refine ⟨(a,b),?_⟩
    change ⁅((a : G ⧸ center G).out : G), ((b : G ⧸ center G).out : G)⁆ = _
    rw [eu,ev,commutatorElement_def,commutatorElement_def]
    change a*u*(b*v)*(a*u)⁻¹*(b*v)⁻¹ = _
    rw [mul_assoc a u, ← mem_center_iff.mp hu (b*v), mul_inv_rev a u]
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [← mul_assoc v, ← mem_center_iff.mp hv a⁻¹]
    group
  have : Finite (commutatorSet G) := (Set.finite_range f).subset incl
  infer_instance

theorem certificate (g : Fin k → G) (hg : closure (Set.range g) = ⊤) :
    ((center G).FiniteIndex ↔ Finite (commutator G)) ∧
    (Finite (commutator G) → (center G).index ≤ Nat.card (commutator G) ^ k) :=
  ⟨⟨schur,fun _ => (converse g hg).1⟩,fun _ => (converse g hg).2⟩

end Arche.Lessons.Astra.ExtensionsSchurCentreFiniteIndex1.Converse
