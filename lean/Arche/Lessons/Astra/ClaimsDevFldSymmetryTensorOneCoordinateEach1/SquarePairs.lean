import Arche.Lessons.First.W7Symmetry.Square
import Mathlib.Analysis.Real.Sqrt

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.SquarePairs
open Polynomial Arche.Lessons.First.W7Embeddings
open Arche.Lessons.First.W7Symmetry.Square

variable {K : Type*} [Field K] [Algebra ℚ K]

def block (P : K → K → Prop) : Set (K × K) :=
  {p | p.1 ^ 4 = 2 ∧ p.2 ^ 4 = 2 ∧ P p.1 p.2}

def oneOrbit (S : Set (K × K)) : Prop :=
  ∃ p ∈ S, ∀ q : K × K, q ∈ S ↔ ∃ σ : K ≃ₐ[ℚ] K, σ p.1 = q.1 ∧ σ p.2 = q.2

abbrev Index := Fin 4

omit [Algebra ℚ K] in
private theorem count (r : Index → K) (inj : Function.Injective r)
    (roots : ∀ x, x ^ 4 = 2 ↔ ∃ i, r i = x)
    (P : K → K → Prop) (D : Index → Index → Prop) [DecidableRel D]
    (test : ∀ i j, P (r i) (r j) ↔ D i j) :
    (block P).ncard =
      (Finset.univ.filter (fun p : Index × Index => D p.1 p.2)).card := by
  let f : Index × Index → K × K := fun p => (r p.1, r p.2)
  have hf : Function.Injective f :=
    fun _ _ h => Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  let T := Finset.univ.filter (fun p : Index × Index => D p.1 p.2)
  have he : block P = f '' (T : Set _) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy,h⟩
      obtain ⟨i,rfl⟩ := (roots x).mp hx
      obtain ⟨j,rfl⟩ := (roots y).mp hy
      exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (test i j).mp h⟩, rfl⟩
    · rintro ⟨⟨i,j⟩,h,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp e
      exact ⟨(roots _).mpr ⟨i,rfl⟩, (roots _).mpr ⟨j,rfl⟩,
        (test i j).mpr (Finset.mem_filter.mp h).2⟩
  rw [he, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]

/-- The first three assertions give single orbits. Their sizes sum to the full
sixteen pairs and the last assertion gives the partition explicitly. -/
theorem orbits (K : Type*) [Field K] [Algebra ℚ K]
    [IsSplittingField ℚ K (X ^ 4 - C 2 : ℚ[X])] :
    let A := block (fun x y : K => y = x)
    let B := block (fun x y : K => y = -x)
    let D := block (fun x y : K => y ^ 2 = -(x ^ 2))
    oneOrbit A ∧ oneOrbit B ∧ oneOrbit D ∧
    A.ncard = 4 ∧ B.ncard = 4 ∧ D.ncard = 8 ∧
    ∀ x y : K, x ^ 4 = 2 → y ^ 4 = 2 →
      ((x,y) ∈ A ∨ (x,y) ∈ B ∨ (x,y) ∈ D) := by
  intro A B D
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let c : ℝ := √(√2)
  have hc : c ^ 4 = 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  have hp : 0 < c := by unfold c; positivity
  have : IsSplittingField ℚ (L c) FourthRoot.quartic := FourthRoot.splitting hp hc
  have : IsSplittingField ℚ K FourthRoot.quartic :=
    inferInstanceAs (IsSplittingField ℚ K (X ^ 4 - C 2 : ℚ[X]))
  let e : L c ≃ₐ[ℚ] K := (IsSplittingField.algEquiv (L c) FourthRoot.quartic).trans
    (IsSplittingField.algEquiv K FourthRoot.quartic).symm
  let r := fun i => e (corner c i)
  have inj : Function.Injective r := e.injective.comp (corner_injective hp)
  have roots (x : K) : x ^ 4 = 2 ↔ ∃ i, r i = x := by
    have h : (∃ i, r i = x) ↔ e.symm x ∈ Set.range (corner c) := by
      simp only [Set.mem_range, r, AlgEquiv.eq_symm_apply]
    rw [h, corner_range hc, mem_rootSet, and_iff_right FourthRoot.quartic_irreducible.ne_zero]
    simp [FourthRoot.quartic, sub_eq_zero]
    rw [← map_pow, ← map_ofNat e.symm 2, e.symm.injective.eq_iff]
  have rt (i : Index) := (roots _).mpr ⟨i,rfl⟩
  have opp (i : Index) : r (i+2) = -r i := by simp [r, opposite]
  have adjacent (i j : Index) : (r j)^2 = -((r i)^2) ↔ j ≠ i ∧ j ≠ i+2 := by
    have nz : (r i)^2 ≠ -((r i)^2) := by
      intro h
      have h0 : (2 : K) * (r i)^2 = 0 := by linear_combination h
      have hi := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      have he := rt i
      rw [show 4 = 2 * 2 from rfl, pow_mul, hi] at he
      norm_num at he
    constructor
    · intro h
      exact ⟨fun eq => nz (by rwa [eq] at h), fun eq => nz (by rwa [eq, opp, neg_sq] at h)⟩
    · intro h
      have he : ((r j)^2)^2 = ((r i)^2)^2 := by
        rw [← pow_mul, ← pow_mul]; exact (rt j).trans (rt i).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh | hh
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hj | hj
        · exact (h.1 (inj hj)).elim
        · exact (h.2 (inj (hj.trans (opp i).symm))).elim
      · exact hh
  have move (i j : Index) (h : j ≠ i ∧ j ≠ i+2) :
      ∃ σ : K ≃ₐ[ℚ] K, σ (r 0) = r i ∧ σ (r 1) = r j := by
    obtain ⟨π, ⟨hπ,h0,h1⟩, -⟩ := choices i j h.1 h.2
    obtain ⟨σ,hσ⟩ := allowed hp hc π hπ
    refine ⟨(e.symm.trans σ).trans e, ?_, ?_⟩ <;>
      simp only [r, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, perm_apply hp hc, hσ, h0, h1]
  have transitive (x : K) (hx : x ^ 4 = 2) : ∃ σ : K ≃ₐ[ℚ] K, σ (r 0) = x := by
    obtain ⟨i,rfl⟩ := (roots x).mp hx
    obtain ⟨σ,hσ,-⟩ := move i (i+1) (by clear hx; revert i; decide)
    exact ⟨σ,hσ⟩
  have keep (σ : K ≃ₐ[ℚ] K) (i : Index) : σ (r i) ^ 4 = 2 := by
    rw [← map_pow, rt, map_ofNat]
  have adj := (adjacent 0 1).mpr (by decide)
  refine ⟨⟨(r 0,r 0), ⟨rt _, rt _, rfl⟩, ?_⟩,
    ⟨(r 0,-r 0), ⟨rt _, by rw [show (-r 0)^4 = (r 0)^4 by ring, rt], rfl⟩, ?_⟩,
    ⟨(r 0,r 1), ⟨rt _, rt _, adj⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩
    change (x^4 = 2 ∧ y^4 = 2 ∧ y = x) ↔ ∃ σ : K ≃ₐ[ℚ] K, σ (r 0) = x ∧ σ (r 0) = y
    constructor
    · rintro ⟨hx, -, rfl⟩
      obtain ⟨σ,h⟩ := transitive _ hx
      exact ⟨σ,h,h⟩
    · rintro ⟨σ,rfl,rfl⟩
      exact ⟨keep σ _, keep σ _, rfl⟩
  · rintro ⟨x,y⟩
    change (x^4 = 2 ∧ y^4 = 2 ∧ y = -x) ↔ ∃ σ : K ≃ₐ[ℚ] K, σ (r 0) = x ∧ σ (-r 0) = y
    constructor
    · rintro ⟨hx, -, rfl⟩
      obtain ⟨σ,h⟩ := transitive _ hx
      exact ⟨σ,h,by rw [map_neg,h]⟩
    · rintro ⟨σ,rfl,rfl⟩
      rw [map_neg]
      exact ⟨keep σ _, by rw [show (-σ (r 0))^4 = (σ (r 0))^4 by ring, keep], rfl⟩
  · rintro ⟨x,y⟩
    change (x^4 = 2 ∧ y^4 = 2 ∧ y^2 = -(x^2)) ↔ ∃ σ : K ≃ₐ[ℚ] K, σ (r 0) = x ∧ σ (r 1) = y
    constructor
    · rintro ⟨hx,hy,h⟩
      obtain ⟨i,rfl⟩ := (roots x).mp hx
      obtain ⟨j,rfl⟩ := (roots y).mp hy
      exact move i j ((adjacent i j).mp h)
    · rintro ⟨σ,rfl,rfl⟩
      exact ⟨keep σ _, keep σ _, by rw [← map_pow, adj, map_neg, map_pow]⟩
  · unfold A
    rw [count r inj roots _ (fun i j => j = i) (fun _ _ => inj.eq_iff)]
    decide
  · unfold B
    rw [count r inj roots _ (fun i j => j = i+2) (by intros; rw [← opp, inj.eq_iff])]
    decide
  · unfold D
    rw [count r inj roots _ (fun i j => j ≠ i ∧ j ≠ i+2) adjacent]
    decide
  · intro x y hx hy
    obtain ⟨i,rfl⟩ := (roots x).mp hx
    obtain ⟨j,rfl⟩ := (roots y).mp hy
    by_cases h : j = i
    · exact Or.inl ⟨hx,hy,congrArg r h⟩
    by_cases h' : j = i+2
    · exact Or.inr (Or.inl ⟨hx,hy,(congrArg r h').trans (opp i)⟩)
    exact Or.inr (Or.inr ⟨hx,hy,(adjacent i j).mpr ⟨h,h'⟩⟩)

end Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.SquarePairs
