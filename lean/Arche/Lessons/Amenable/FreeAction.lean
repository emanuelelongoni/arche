import Arche.Lessons.Amenable.Equidecomposable
import Arche.Lessons.Geometric.FreeNotAmenable

namespace Arche.Lessons.Amenable.FreeAction

open Set
open scoped Pointwise
open Arche.Lessons.Amenable.Equidecomposable
open Arche.Lessons.Geometric.FreeNotAmenable (starts letter grow)

variable {G : Type*} [Group G]

/-- `W_s`: the elements whose reduced word begins with the letter `s = (a, e)`, where `(a, true)` is
the basis element `b a` and `(a, false)` its inverse. -/
def W (b : FreeGroupBasis Bool G) (a e : Bool) : Set G := {g | starts a e (b.repr g)}

lemma W_disjoint (b : FreeGroupBasis Bool G) {a e a' e' : Bool} (h : (a, e) ≠ (a', e')) :
    Disjoint (W b a e) (W b a' e') :=
  disjoint_left.mpr fun _ hg hg' => h (Option.some_injective _ (Eq.trans (Eq.symm hg) hg'))

/-- In a reduced word `x⁻¹w` the word `w` does not begin with `x`. -/
lemma after_inverse (a : Bool) (v : FreeGroup Bool) (hv : starts a false v) :
    ¬ starts a true (FreeGroup.of a * v) := by
  intro h
  have red := FreeGroup.isReduced_toWord (x := v)
  have word : (FreeGroup.of a * v).toWord = v.toWord.tail := by
    unfold starts at hv
    rw [FreeGroup.of, FreeGroup.toWord_mk_mul_eq]
    simp [hv]
  unfold starts at h hv
  rw [word] at h
  match e : v.toWord, hv with
  | (c, d) :: rest, hv =>
    rw [e] at red h
    simp only [List.head?_cons, Option.some.injEq] at hv
    cases rest with
    | nil => simp at h
    | cons q rest =>
      simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at h
      subst h
      rw [hv] at red
      simp [FreeGroup.IsReduced] at red

/-- Step 1: `G = W_x ⊔ x W_{x⁻¹}`, for both basis elements `x`. -/
lemma group (b : FreeGroupBasis Bool G) (a : Bool) :
    Disjoint (W b a true) (b a • W b a false) ∧ W b a true ∪ b a • W b a false = univ := by
  have repr (g : G) : b.repr ((b a)⁻¹ * g) = letter a false * b.repr g := by
    rw [map_mul, map_inv, FreeGroupBasis.repr_apply_coe]
    rfl
  constructor
  · refine disjoint_left.mpr ?_
    rintro _ h ⟨w, hw, rfl⟩
    apply after_inverse a _ hw
    have h : starts a true (b.repr (b a * w)) := h
    rwa [map_mul, FreeGroupBasis.repr_apply_coe] at h
  · refine eq_univ_of_forall fun g => ?_
    by_cases h : g ∈ W b a true
    · exact .inl h
    · refine .inr (mem_smul_set_iff_inv_smul_mem.mpr ?_)
      change starts a false (b.repr ((b a)⁻¹ * g))
      rw [repr]
      exact (grow a false _ h).1

/-- Step 2: each point is `g m` with one `g` and one `m` in a set of representatives of the orbits;
`coordinate p` is this `g`. -/
lemma coordinates {X : Type*} [MulAction G X] (free : ∀ g : G, g ≠ 1 → ∀ p : X, g • p ≠ p) :
    ∃ c : X → G, ∀ (g : G) (p : X), c (g • p) = g * c p := by
  let M : X → X := fun p => (Quotient.mk (MulAction.orbitRel G X) p).out
  have hM (p : X) : ∃ g : G, g • M p = p := by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp
      (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G X) p)))
    have hg : g • p = M p := hg
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  choose c hc using hM
  have same (g : G) (p : X) : M (g • p) = M p :=
    congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩))
  refine ⟨c, fun g p => ?_⟩
  have h : c (g • p) • M p = (g * c p) • M p := by
    rw [mul_smul, hc p, ← same g p, hc (g • p)]
  by_contra hne
  refine free ((g * c p)⁻¹ * c (g • p)) ?_ (M p) (by rw [mul_smul, h, inv_smul_smul])
  intro e
  exact hne (inv_mul_eq_one.mp e).symm

/-- grp.amenable.free-action.proof: a set on which a free group with a basis of two elements acts
without fixed points is paradoxical. -/
theorem freeAction (b : FreeGroupBasis Bool G) {X : Type*} [MulAction G X] [Nonempty X]
    (free : ∀ g : G, g ≠ 1 → ∀ p : X, g • p ≠ p) : Paradoxical G (univ : Set X) := by
  obtain ⟨c, hc⟩ := coordinates free
  let Y : Bool → Bool → Set X := fun a e => {p | c p ∈ W b a e}
  have hY {a e a' e' : Bool} (h : (a, e) ≠ (a', e')) : Disjoint (Y a e) (Y a' e') :=
    disjoint_left.mpr fun _ hp hp' => disjoint_left.mp (W_disjoint b h) hp hp'
  have move (a : Bool) (p : X) : p ∈ b a • Y a false ↔ c p ∈ b a • W b a false := by
    rw [mem_smul_set_iff_inv_smul_mem, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, ← hc]
    rfl
  have double (a : Bool) : Equi G (Y a true ∪ Y a false) (univ : Set X) := by
    obtain ⟨hd, hu⟩ := group b a
    have disj : Disjoint (Y a true) (b a • Y a false) :=
      disjoint_left.mpr fun p hp hp' => disjoint_left.mp hd hp ((move a p).mp hp')
    have whole : Y a true ∪ b a • Y a false = univ := eq_univ_of_forall fun p =>
      (hu.symm ▸ mem_univ (c p) : c p ∈ W b a true ∪ b a • W b a false).imp id (move a p).mpr
    rw [← whole]
    exact (Equi.refl _).union (Equi.smul (b a) _) (hY (by simp)) disj
  have apart : Disjoint (Y true true ∪ Y true false) (Y false true ∪ Y false false) := by
    simp only [disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hY (by simp), hY (by simp)⟩, hY (by simp), hY (by simp)⟩
  exact (paradoxical_of_two (subset_univ _) (subset_univ _) apart (double _)
    (double _)).resolve_right univ_nonempty.ne_empty

end Arche.Lessons.Amenable.FreeAction
