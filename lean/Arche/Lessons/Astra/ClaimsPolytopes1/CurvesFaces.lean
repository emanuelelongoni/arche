import Arche.Lessons.Astra.ClaimsPolytopes1.CurvesBase

/-! The face through a point is cut out by its sampled zeros. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsPolytopes1.CurvesFaces

open Polynomial Module Arche.Lessons.Polytopes
open Shared TwoDescriptions Walls Faces CurvesBase

variable {n d : ℕ} {t : Fin n → ℝ} {x : Coeff d}

def sectionAt (d : ℕ) (t : Fin n → ℝ) (S : Finset (Fin n)) :=
  {y ∈ solid d t | ∀ i ∈ S, value d t i y = 0}

lemma section_eq (hx : x ∈ solid d t) :
    sectionAt d t (zeros t x) = wall (cutA (demand d t) (total d t)) (cutB (fun _ => 0) 1)
      (tight (cutA (demand d t) (total d t)) (cutB (fun _ => 0) 1) x) := by
  rw [wall_cut (mem.mp hx).2]
  ext y
  simp only [sectionAt, solid, poly_cut, Set.mem_ofPred_eq, Set.mem_inter_iff,
    wall, tight, mem_zeros, demand, LinearMap.neg_apply, neg_eq_zero]
  tauto

lemma self_mem (hx : x ∈ solid d t) : x ∈ sectionAt d t (zeros t x) :=
  ⟨hx, fun _ hi => mem_zeros.mp hi⟩

lemma section_face (hx : x ∈ solid d t) : IsFace (solid d t) (sectionAt d t (zeros t x)) := by
  rw [section_eq hx]
  exact isFace_wall ⟨x, mem_wall_tight hx⟩

lemma faces {F : Set (Coeff d)} (hf : IsFace (solid d t) F) :
    ∃ x ∈ F, F = sectionAt d t (zeros t x) := by
  obtain ⟨x, hx, eq⟩ := face_eq_wall hf
  exact ⟨x, hx, eq.trans (section_eq (hf.subset hx)).symm⟩

/-- The sum and each of the selected evaluations. -/
def conditions (d : ℕ) (t : Fin n → ℝ) (S : Finset (Fin n)) :
    Coeff d →ₗ[ℝ] ℝ × (S → ℝ) :=
  (total d t).prod (LinearMap.pi fun i => value d t i.val)

/-- Interpolate on the zeros. Adding a multiple of x adjusts the sum
without changing any of the prescribed values. -/
lemma independent (mono : StrictMono t) (hx : x ∈ solid d t) :
    Function.Surjective (conditions d t (zeros t x)) := by
  rintro ⟨r, v⟩
  let S := zeros t x
  let a (i : Fin n) := if h : i ∈ S then v ⟨i, h⟩ else 0
  let p := Lagrange.interpolate S t a
  have hp : p.natDegree ≤ d := by
    by_cases h : p = 0
    · simp [h]
    have lt : p.natDegree < S.card := (natDegree_lt_iff_degree_lt h).mpr
      (Lagrange.degree_interpolate_lt a mono.injective.injOn)
    exact lt.le.trans (zeros_bound mono hx)
  obtain ⟨y, hy⟩ := realize hp
  refine ⟨y + (r - total d t y) • x, Prod.ext ?_ ?_⟩
  · change total d t _ = r
    simp [(mem.mp hx).2]
  · funext i
    change value d t i.val _ = v i
    rw [map_add, map_smul, mem_zeros.mp i.property, smul_zero, add_zero, val_eq, hy]
    exact (Lagrange.eval_interpolate_at_node a mono.injective.injOn i.property).trans
      (dite_eq_left i.property)

lemma dimension (mono : StrictMono t) (hx : x ∈ solid d t) :
    dim (sectionAt d t (zeros t x)) + (zeros t x).card = d := by
  have span : vectorSpan ℝ (sectionAt d t (zeros t x)) =
      (conditions d t (zeros t x)).ker := by
    rw [section_eq hx, span_wall hx, dirs_cut (mem.mp hx).2]
    ext y
    simp only [Submodule.mem_inf, mem_dirs, tight, Set.mem_ofPred_eq, demand,
      LinearMap.neg_apply, neg_eq_zero, LinearMap.mem_ker, conditions, LinearMap.prod_apply,
      Function.prod, Prod.mk_eq_zero]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨b, funext fun i => a i.val (mem_zeros.mp i.property)⟩
    · rintro ⟨b, a⟩
      exact ⟨fun i h => congrFun a ⟨i, mem_zeros.mpr h⟩, b⟩
  have rank := (conditions d t (zeros t x)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (independent mono hx), finrank_top, finrank_prod] at rank
  simp only [Coeff, finrank_self, finrank_pi, Fintype.card_coe, Fintype.card_fin] at rank
  rw [dim, span]
  exact Nat.add_right_cancel (show _ + 1 = d + 1 by simpa only [add_assoc, add_comm, add_left_comm] using rank)

theorem solid_dim (mono : StrictMono t) (hn : d < n) : dim (solid d t) = d := by
  obtain ⟨x, hx, hz⟩ := flat (t := t) hn
  simpa [hz, sectionAt] using dimension mono hx

theorem corner (mono : StrictMono t) (hn : d < n) (hx : x ∈ solid d t) :
    x ∈ (solid d t).extremePoints ℝ ↔ (zeros t x).card = d := by
  have dim_eq := dimension mono hx
  constructor
  · intro he
    have eq : sectionAt d t (zeros t x) = {x} := by
      rw [section_eq hx]
      exact Set.Subset.antisymm (fun _ h => vertex_unique he h.2)
        (Set.singleton_subset_iff.mpr (mem_wall_tight hx))
    rw [eq, dim_singleton] at dim_eq
    omega
  · intro h
    obtain ⟨v, hv, eq⟩ := (face_dim_zero (polytope mono hn) _).mp
      ⟨section_face hx, by omega⟩
    have hxv : x = v := Set.mem_singleton_iff.mp (eq ▸ self_mem hx : x ∈ ({v} : Set (Coeff d)))
    exact hxv.symm ▸ hv

theorem facets (mono : StrictMono t) (hd : 2 ≤ d) (hn : d < n) :
    {F | IsFace (solid d t) F ∧ dim F = d - 1} =
      Set.range (fun i => sectionAt d t {i}) ∧
    Function.Injective (fun i => sectionAt d t {i}) := by
  constructor
  · ext F
    constructor
    · rintro ⟨hf, hdim⟩
      obtain ⟨x, hx, eq⟩ := faces hf
      have h := dimension mono (hf.subset hx)
      rw [← eq] at h
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show (zeros t x).card = 1 by omega)
      exact ⟨i, by rw [eq, hi]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hx, hz⟩ := square mono hd hn i
      dsimp only
      rw [← hz]
      refine ⟨section_face hx, ?_⟩
      have h := dimension mono hx
      have one : (zeros t x).card = 1 := by rw [hz, Finset.card_singleton]
      omega
  · intro i j he
    obtain ⟨x, hx, hz⟩ := square mono hd hn i
    dsimp only at he
    have h : x ∈ sectionAt d t {j} := by rw [← he, ← hz]; exact self_mem hx
    have m := mem_zeros.mpr (h.2 j (Finset.mem_singleton_self _))
    rw [hz, Finset.mem_singleton] at m
    exact m.symm

theorem walls (mono : StrictMono t) (hd : 2 ≤ d) (hn : d < n) :
    faceNumber (solid d t) (d-1) = n := by
  obtain ⟨eq, hi⟩ := facets mono hd hn
  rw [faceNumber, eq, ← Set.image_univ, Set.ncard_image_of_injective _ hi,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Arche.Lessons.Astra.ClaimsPolytopes1.CurvesFaces
