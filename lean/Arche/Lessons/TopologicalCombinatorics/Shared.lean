import Arche.Lessons.Degree.BorsukUlam
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Tactic

/-! Tools for the files of this folder: the theorem of Borsuk and Ulam for any Euclidean space
of dimension `d + 1`, and the faces of the standard simplex. No atom is certified here. -/

noncomputable section
open Set Metric Module
open scoped RealInnerProductSpace
namespace Arche.Lessons.TopologicalCombinatorics.Shared

/-- The sphere of dimension `d` in the space of dimension `d + 1`. -/
abbrev S (d : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1

/-- The theorem of Borsuk and Ulam (`geo.discrete.borsuk-ulam`) for the unit sphere of a
Euclidean space of dimension `d + 1`, read off from the version for `E × ℝ`. -/
theorem borsukUlam {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (hV : finrank ℝ V = d+1) (f : V → Fin d → ℝ)
    (cf : ContinuousOn f (sphere 0 1)) : ∃ x ∈ sphere (0:V) 1, f x = f (-x) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e : WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] V :=
    (stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ V) (finCongr (by
      rw [hV, (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq]; simp [E]))
  let u : E × ℝ → V := fun p => e (WithLp.toLp 2 p)
  have cu : Continuous u := e.continuous.comp (WithLp.prod_continuous_toLp 2 E ℝ)
  have nu (p : E × ℝ) (hp : ‖p.1‖^2 + p.2^2 = 1^2) : u p ∈ sphere (0:V) 1 := by
    have h : ‖u p‖^2 = 1 := by
      simp only [u, e.norm_map]
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simpa using hp
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (u p)]
  obtain ⟨p,hp,eq⟩ := Degree.BorsukUlam.borsuk_ulam one_pos
    (fun p : E × ℝ => WithLp.toLp 2 (f (u p)))
    ((PiLp.continuous_toLp 2 _).comp_continuousOn (cf.comp cu.continuousOn nu))
  refine ⟨u p, nu p hp, ?_⟩
  have := congrArg WithLp.ofLp eq
  have neg : u (-p) = -u p := by simp [u]
  simpa [neg] using this

/-- The same for a map on the sphere itself. -/
theorem borsukUlamSphere {d : ℕ} (f : S d → Fin d → ℝ) (cf : Continuous f) :
    ∃ x : S d, f x = f (-x) := by
  classical
  let g : EuclideanSpace ℝ (Fin (d+1)) → Fin d → ℝ :=
    fun x => if h : x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 then f ⟨x,h⟩ else 0
  have g1 (x : S d) : g x = f x := by simp only [g, dite_eq_left x.2]
  obtain ⟨x,hx,e⟩ := borsukUlam (d := d) (by simp) g (by
    rw [continuousOn_iff_continuous_domRestrict]
    exact cf.congr fun x => (g1 x).symm)
  refine ⟨⟨x,hx⟩,?_⟩
  rw [← g1, ← g1]
  exact e

/-- The points of the sphere whose open half contains the points `v i` for `i ∈ A`. -/
def cap {d n : ℕ} (v : Fin n → S d) (A : Finset (Fin n)) : Set (S d) :=
  {x | ∀ i ∈ A, 0 < ⟪x.val, (v i).val⟫}

lemma isOpen_cap {d n : ℕ} (v : Fin n → S d) (A : Finset (Fin n)) : IsOpen (cap v A) := by
  have : cap v A = ⋂ i ∈ A, {x : S d | 0 < ⟪x.val, (v i).val⟫} := by ext x; simp [cap]
  rw [this]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (by fun_prop)

/-- Opposite points lie in the sets of disjoint index sets. -/
lemma cap_disjoint {d n : ℕ} {v : Fin n → S d} {A B : Finset (Fin n)} {x : S d}
    (hA : x ∈ cap v A) (hB : -x ∈ cap v B) : Disjoint A B := by
  refine Finset.disjoint_left.mpr fun i a b => ?_
  have h := hB i b
  rw [coe_neg_sphere, inner_neg_left] at h
  linarith [hA i a]

/-- The standard simplex with `n` corners. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

lemma isClosed_simplex (n : ℕ) : IsClosed (simplex n) := by
  have : simplex n = (⋂ i, {x | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
    ext x; simp [simplex]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- The face of the standard simplex whose corners are the elements of `s`. -/
def face {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x ∈ simplex n | ∀ i ∉ s, x i = 0}

lemma face_mono {n : ℕ} {s t : Finset (Fin n)} (h : s ⊆ t) : face s ⊆ face t :=
  fun _ hx => ⟨hx.1, fun i hi => hx.2 i fun a => hi (h a)⟩

lemma face_nonempty {n : ℕ} {s : Finset (Fin n)} {x : Fin n → ℝ} (h : x ∈ face s) :
    s.Nonempty := by
  by_contra! e
  subst e
  have := h.1.2
  simp [fun i => h.2 i (by simp)] at this

lemma corner_mem {n : ℕ} {s : Finset (Fin n)} {i : Fin n} (h : i ∈ s) :
    (Pi.single i 1 : Fin n → ℝ) ∈ face s := by
  refine ⟨⟨fun j => by by_cases e : j = i <;> simp [e], by simp⟩, fun j hj => ?_⟩
  rw [Pi.single_eq_of_ne]
  rintro rfl
  exact hj h

lemma isClosed_face {n : ℕ} (s : Finset (Fin n)) : IsClosed (face s) := by
  have : face s = simplex n ∩ ⋂ i, ⋂ (_ : i ∉ s), {x | x i = 0} := by
    ext x; simp [face]
  rw [this]
  exact (isClosed_simplex n).inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const)

end Arche.Lessons.TopologicalCombinatorics.Shared
