import Arche.Lessons.Quivers.Ranks
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Chains of a finite simplicial complex over a field, the boundary map, and the homology of the
stages of a growing complex. A simplex is a nonempty finite set of vertices, ordered by a linear
order of the vertices. The homology is the total one, that is, the direct sum over all degrees:
the kernel of the boundary map on all chains modulo its image. -/

namespace Arche.Lessons.Quivers.Homology

open Finset

universe u
variable (K : Type u) [Field K] {W : Type} [LinearOrder W]

/-- The sign of the face of `t` opposite to the vertex `p`. -/
def sgn (t : Finset W) (p : W) : K := (-1) ^ (t.filter (· < p)).card

/-- The boundary of one simplex. The boundary of a vertex is `0`. -/
noncomputable def bdS (t : Finset W) : Finset W →₀ K :=
  if 2 ≤ t.card then ∑ p ∈ t, Finsupp.single (t.erase p) (sgn K t p) else 0

/-- The boundary map on all chains. -/
noncomputable def bd : (Finset W →₀ K) →ₗ[K] (Finset W →₀ K) := Finsupp.linearCombination K (bdS K)

lemma bd_single (t : Finset W) : bd K (Finsupp.single t 1) = bdS K t := by simp [bd]

lemma sgn_swap {t : Finset W} {p q : W} (hp : p ∈ t) (hq : q ∈ t) (h : p ≠ q) :
    sgn K t p * sgn K (t.erase p) q + sgn K t q * sgn K (t.erase q) p = 0 := by
  -- the two orders of deletion differ by one sign
  have key {p q : W} (hq : q ∈ t) (h : q < p) :
      sgn K t p * sgn K (t.erase p) q + sgn K t q * sgn K (t.erase q) p = 0 := by
    have h1 : (t.erase p).filter (· < q) = t.filter (· < q) := by
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun h' => ⟨h'.1.2, h'.2⟩, fun h' => ⟨⟨(h'.2.trans h).ne, h'.1⟩, h'.2⟩⟩
    have h2 : (t.erase q).filter (· < p) = (t.filter (· < p)).erase q := by
      ext x; simp only [mem_filter, mem_erase]; tauto
    have h3 : ((t.filter (· < p)).erase q).card + 1 = (t.filter (· < p)).card :=
      card_erase_add_one (mem_filter.2 ⟨hq, h⟩)
    simp only [sgn, h1, h2, ← h3, pow_succ]
    ring
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [add_comm]; exact key hp h'
  · exact key hq h'

/-- A boundary has no boundary. -/
lemma bd_bd (z : Finset W →₀ K) : bd K (bd K z) = 0 := by
  have key (t : Finset W) : bd K (bdS K t) = 0 := by
    by_cases ht : 2 ≤ t.card
    swap
    · rw [bdS, ite_eq_right ht, map_zero]
    have h1 : bd K (bdS K t) = ∑ p ∈ t, sgn K t p • bdS K (t.erase p) := by
      rw [bdS, ite_eq_left ht, map_sum]
      exact sum_congr rfl fun p _ => by simp [bd]
    rw [h1]
    by_cases ht' : 2 ≤ t.card - 1
    · have h2 : ∀ p ∈ t, sgn K t p • bdS K (t.erase p) = ∑ q ∈ t.erase p,
          Finsupp.single ((t.erase p).erase q) (sgn K t p * sgn K (t.erase p) q) := by
        intro p hp
        rw [bdS, card_erase_of_mem hp, ite_eq_left ht', smul_sum]
        simp
      rw [sum_congr rfl h2, sum_sigma']
      refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨p, q⟩ h
        simp only [mem_sigma, mem_erase] at h ⊢
        rw [erase_right_comm, ← Finsupp.single_add, sgn_swap K h.1 h.2.2 h.2.1.symm,
          Finsupp.single_zero]
      · rintro ⟨p, q⟩ h _ e
        simp only [mem_sigma, mem_erase] at h
        exact h.2.1 (congrArg Sigma.fst e)
      · rintro ⟨p, q⟩ h
        simp only [mem_sigma, mem_erase] at h ⊢
        exact ⟨h.2.2, h.2.1.symm, h.1⟩
      · rintro ⟨p, q⟩ _; rfl
    · refine sum_eq_zero fun p hp => ?_
      rw [bdS, card_erase_of_mem hp, ite_eq_right ht', smul_zero]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single t c =>
    have : Finsupp.single t c = c • Finsupp.single t (1 : K) := by simp
    rw [this, map_smul, map_smul, bd_single, key, smul_zero]

/-- A finite set of simplices that contains the nonempty faces of its members. -/
def IsComplex (X : Finset (Finset W)) : Prop :=
  ∀ t ∈ X, t.Nonempty ∧ ∀ s ⊆ t, s.Nonempty → s ∈ X

/-- The chains of `X`. -/
noncomputable abbrev Ch (X : Finset (Finset W)) : Submodule K (Finset W →₀ K) := Finsupp.supported K K ↑X

lemma bd_mem {X : Finset (Finset W)} (hX : IsComplex X) {z : Finset W →₀ K} (hz : z ∈ Ch K X) :
    bd K z ∈ Ch K X := by
  rw [bd, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
  have htX : t ∈ X := (Finsupp.mem_supported K z).1 hz ht
  rw [bdS]
  split_ifs with hc
  · refine Submodule.sum_mem _ fun p hp => Finsupp.single_mem_supported K _ ?_
    refine (hX t htX).2 _ (erase_subset _ _) (card_pos.1 ?_)
    rw [card_erase_of_mem hp]; omega
  · exact Submodule.zero_mem _

/-- The cycles of `X`. -/
noncomputable abbrev Z (X : Finset (Finset W)) : Submodule K (Finset W →₀ K) := Ch K X ⊓ LinearMap.ker (bd K)

/-- The boundaries of `X`. -/
noncomputable abbrev B (X : Finset (Finset W)) : Submodule K (Finset W →₀ K) := (Ch K X).map (bd K)

instance (X : Finset (Finset W)) : FiniteDimensional K (Ch K X) :=
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp (R := K) (M := K) (X : Set (Finset W))).symm

instance (X : Finset (Finset W)) : FiniteDimensional K (Z K X) :=
  Submodule.finiteDimensional_inf_left _ _

variable {K} {X Y T : Finset (Finset W)}

omit [LinearOrder W] in
lemma Ch_mono (h : X ⊆ Y) : Ch K X ≤ Ch K Y := Finsupp.supported_mono (by exact_mod_cast h)

lemma Z_mono (h : X ⊆ Y) : Z K X ≤ Z K Y := inf_le_inf_right _ (Ch_mono h)

lemma B_mono (h : X ⊆ Y) : B K X ≤ B K Y := Submodule.map_mono (Ch_mono h)

/-! ### Cycles modulo boundaries -/

section Quotient

variable {E : Type u} [AddCommGroup E] [Module K E]

/-- The elements of `Z` modulo those that lie in `B`. -/
def Hq (Z B : Submodule K E) : Type u := Z ⧸ B.submoduleOf Z

variable {Z B Z' B' Z'' B'' : Submodule K E}

instance : AddCommGroup (Hq Z B) := inferInstanceAs (AddCommGroup (Z ⧸ B.submoduleOf Z))
instance : Module K (Hq Z B) := inferInstanceAs (Module K (Z ⧸ B.submoduleOf Z))
instance [FiniteDimensional K Z] : FiniteDimensional K (Hq Z B) :=
  inferInstanceAs (FiniteDimensional K (Z ⧸ B.submoduleOf Z))

/-- The projection. -/
def mkq (Z B : Submodule K E) : Z →ₗ[K] Hq Z B := (B.submoduleOf Z).mkQ

/-- The map that is induced by inclusions. -/
def Hqmap (hZ : Z ≤ Z') (hB : B ≤ B') : Hq Z B →ₗ[K] Hq Z' B' :=
  Submodule.mapQ _ _ (Submodule.inclusion hZ) fun _ hz => hB hz

open Classical in
/-- The class of an element of `Z`, and `0` for other elements. -/
noncomputable def cl (Z B : Submodule K E) (z : E) : Hq Z B :=
  if h : z ∈ Z then mkq Z B ⟨z, h⟩ else 0

lemma cl_of {z : E} (h : z ∈ Z) : cl Z B z = mkq Z B ⟨z, h⟩ := dite_eq_left h

lemma cl_eq_zero {z : E} (h : z ∈ Z) : cl Z B z = 0 ↔ z ∈ B := by
  rw [cl_of h]; exact Submodule.Quotient.mk_eq_zero _

lemma Hqmap_cl (hZ : Z ≤ Z') (hB : B ≤ B') {z : E} (hz : z ∈ Z) :
    Hqmap hZ hB (cl Z B z) = cl Z' B' z := by
  rw [cl_of hz, cl_of (hZ hz)]; rfl

lemma cl_sum {ι : Type} (s : Finset ι) (c : ι → K) (z : ι → E)
    (h : ∀ x ∈ s, c x ≠ 0 → z x ∈ Z) :
    ∑ x ∈ s, c x • z x ∈ Z ∧ cl Z B (∑ x ∈ s, c x • z x) = ∑ x ∈ s, c x • cl Z B (z x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨Z.zero_mem, (cl_eq_zero Z.zero_mem).2 B.zero_mem⟩
  | insert x s hx ih =>
    obtain ⟨h2, ih⟩ := ih fun y hy => h y (mem_insert_of_mem hy)
    rw [sum_insert hx, sum_insert hx, ← ih]
    by_cases h0 : c x = 0
    · simp only [h0, zero_smul, zero_add]
      exact ⟨h2, trivial⟩
    · have h1 := h x (mem_insert_self _ _) h0
      have h3 := Z.add_mem (Z.smul_mem (c x) h1) h2
      refine ⟨h3, ?_⟩
      rw [cl_of h3, cl_of h2, cl_of h1, ← map_smul, ← map_add]
      rfl

lemma exists_cl (y : Hq Z B) : ∃ z ∈ Z, cl Z B z = y := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨z, hz, cl_of hz⟩

end Quotient

variable (K) in
/-- The homology of `X`: cycles modulo boundaries. -/
abbrev H (X : Finset (Finset W)) : Type u := Hq (Z K X) (B K X)

/-- The map of the homology that is induced by an inclusion. -/
noncomputable def Hmap (h : X ⊆ Y) : H K X →ₗ[K] H K Y := Hqmap (Z_mono h) (B_mono h)

/-- The homology of the stages `S 0 ⊆ S 1 ⊆ ⋯` as a representation of the line. -/
@[reducible] noncomputable def homRep (K : Type u) [Field K] {N : ℕ}
    (S : Fin N → Finset (Finset W)) (hS : ∀ i j, i ≤ j → S i ⊆ S j) : Rep K (Ranks.up N) where
  obj j := H K (S j)
  map a := Hmap (hS _ _ (Nat.le_succ a))

end Arche.Lessons.Quivers.Homology
