import Mathlib

namespace Arche.Lessons.Matroids.DualLinear
open Finset
open Module Submodule Function
open scoped Classical
noncomputable section
variable {K E : Type} [Field K] [Fintype E] {J : Type} [Fintype J]
variable {W : Type*} [AddCommGroup W] [Module K W]

def Base (K : Type) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : E → V) (B : Finset E) :=
  LinearIndepOn K v (B : Set E) ∧ ∀ C : Finset E, B ⊆ C →
    LinearIndepOn K v (C : Set E) → C ⊆ B

def rows (f : W →ₗ[K] E → K) (u : Basis J K W) (e : E) (j : J) := f (u j) e

def restrictTo (f : W →ₗ[K] E → K) (B : Finset E) : W →ₗ[K] B → K :=
  LinearMap.pi fun e => (LinearMap.proj e.val).comp f

-- Row rank equals the dimension of the image of the coordinate map.
lemma rowRank (f : W →ₗ[K] E → K) (u : Basis J K W) (B : Finset E) :
    finrank K (span K (rows f u '' (B : Set E))) =
      finrank K (LinearMap.range (restrictTo f B)) := by
  let M := LinearMap.toMatrix u (Pi.basisFun K B) (restrictTo f B)
  have eq : Set.range M.row = rows f u '' (B : Set E) := by
    have r : M.row = fun i : B => rows f u i.val := by
      funext i j
      simp [M,Matrix.row,LinearMap.toMatrix_apply,rows,restrictTo]
    rw [r]
    ext x; simp
  rw [← eq,Matrix.finrank_span_range_row,
    Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun K B) u]
  unfold M
  rw [Matrix.toLin_toMatrix]

lemma free (f : W →ₗ[K] E → K) (u : Basis J K W) (B : Finset E) :
    LinearIndepOn K (rows f u) (B : Set E) ↔ Surjective (restrictTo f B) := by
  change LinearIndependent K (fun x : B => rows f u x.val) ↔ _
  have eq : Set.range (fun x : B => rows f u x.val) = rows f u '' (B : Set E) := by
    ext x; simp
  rw [linearIndependent_iff_card_eq_finrank_span,eq,Set.finrank,rowRank,← LinearMap.range_eq_top]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi]; exact h.symm
  · intro h
    rw [h,finrank_top,finrank_pi]

variable (U : Submodule K (E → K))

lemma criterion (u : Basis J K U) (B : Finset E) :
    Base K (rows U.subtype u) B ↔ Bijective (restrictTo U.subtype B) := by
  let v := rows U.subtype u
  have full : span K (v '' Set.univ) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have inj : Injective (restrictTo U.subtype univ) := by
      intro x y h
      exact Subtype.ext (funext fun e => congrFun h ⟨e,mem_univ e⟩)
    have k := rowRank U.subtype u univ
    rw [coe_univ,LinearMap.finrank_range_of_inj inj] at k
    rw [finrank_pi,← finrank_eq_card_basis u]
    exact k
  constructor
  · rintro ⟨i,m⟩
    have spans : span K (v '' (B : Set E)) = ⊤ := by
      rw [← full]
      refine le_antisymm (span_mono (Set.image_mono (Set.subset_univ _))) (span_le.mpr ?_)
      rintro _ ⟨e,_,rfl⟩
      by_contra out
      have eb := m (insert e B) (subset_insert _ _) (by rw [coe_insert]; exact i.insert out)
      exact out (subset_span (Set.mem_image_of_mem v (eb (mem_insert_self _ _))))
    have dim : finrank K U = finrank K (B → K) := by
      have k := rowRank U.subtype u B
      rw [show span K (rows U.subtype u '' (B : Set E)) = ⊤ from spans,finrank_top,
        LinearMap.range_eq_top.mpr ((free _ _ _).mp i),finrank_top] at k
      rw [← k,finrank_pi,finrank_eq_card_basis u]
    have sur := (free _ _ _).mp i
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  · intro h
    refine ⟨(free _ _ _).mpr h.2,fun C bc c => ?_⟩
    have k := (restrictTo U.subtype C).finrank_range_le
    rw [LinearMap.range_eq_top.mpr ((free _ _ _).mp c),finrank_top,finrank_pi,
      Fintype.card_coe,(LinearEquiv.ofBijective _ h).finrank_eq,finrank_pi,Fintype.card_coe] at k
    exact (eq_of_subset_of_card_le bc k).symm.subset

def dot : LinearMap.BilinForm K (E → K) := dotProductBilin K K
def perp := (dot (K := K) (E := E)).orthogonal U

lemma nondegenerate : (dot (K := K) (E := E)).Nondegenerate := by
  constructor
  · intro x h
    funext e
    have k : x ⬝ᵥ Pi.single e 1 = 0 := h _
    simpa using k
  · intro x h
    funext e
    have k : Pi.single e 1 ⬝ᵥ x = 0 := h _
    simpa using k

lemma forward (B : Finset E) (h : Bijective (restrictTo U.subtype B)) :
    Bijective (restrictTo (perp U).subtype Bᶜ) := by
  have dim : finrank K (perp U) = finrank K (↥(Bᶜ) → K) := by
    rw [perp,LinearMap.BilinForm.finrank_orthogonal nondegenerate,
      (LinearEquiv.ofBijective _ h).finrank_eq]
    simp
  suffices inj : Injective (restrictTo (perp U).subtype Bᶜ) from
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  have zero : ∀ e ∉ B, w.val e = 0 := fun e he => congrFun hw ⟨e,mem_compl.mpr he⟩
  apply Subtype.ext
  funext e
  change w.val e = 0
  by_cases eb : e ∈ B
  · obtain ⟨u,hu⟩ := h.2 (fun i : B => if i.val = e then 1 else 0)
    have orth : ∑ j, u.val j * w.val j = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp w.property u.val u.property
    rw [sum_eq_single e] at orth
    · have ue : u.val e = 1 := by
        have k : u.val e = if e = e then 1 else 0 := congrFun hu ⟨e,eb⟩
        simpa using k
      simpa [ue] using orth
    · intro j _ jne
      by_cases jb : j ∈ B
      · have k : u.val j = if j = e then 1 else 0 := congrFun hu ⟨j,jb⟩
        simp [k,jne]
      simp [zero j jb]
    · simp
  exact zero e eb

lemma complementary {L : Type} [Fintype L] (u : Basis J K U) (p : Basis L K (perp U))
    (B : Finset E) : Base K (rows U.subtype u) B ↔ Base K (rows (perp U).subtype p) Bᶜ := by
  rw [criterion,criterion]
  refine ⟨forward U B,fun h => ?_⟩
  have dbl : perp (perp U) = U := by
    apply LinearMap.BilinForm.orthogonal_orthogonal nondegenerate
    intro x y hxy
    change x ⬝ᵥ y = 0 at hxy
    change y ⬝ᵥ x = 0
    rw [dotProduct_comm,hxy]
  have k := forward (perp U) Bᶜ h
  rwa [dbl,compl_compl] at k

lemma representation (v : E → W) :
    ∃ S : Submodule K (E → K), ∀ B : Finset E,
      LinearIndepOn K v (B : Set E) ↔
      LinearIndepOn K (rows S.subtype (finBasis K S)) (B : Set E) := by
  let T := span K (Set.range v)
  have : FiniteDimensional K T := FiniteDimensional.span_of_finite K (Set.finite_range v)
  let a : E → T := fun e => ⟨v e,subset_span (Set.mem_range_self e)⟩
  let b := (finBasis K T).equivFun
  let F := Fin (finrank K T)
  let f : (F → K) →ₗ[K] E → K := LinearMap.pi fun e =>
    (dotProductBilin K K) (b (a e))
  have row : rows f (Pi.basisFun K F) = b ∘ a := by
    funext e j
    change b (a e) ⬝ᵥ Pi.basisFun K F j = b (a e) j
    rw [Pi.basisFun_apply,dotProduct_single,mul_one]
  refine ⟨LinearMap.range f,fun B => ?_⟩
  have eq : LinearIndepOn K v (B : Set E) ↔
      LinearIndepOn K (rows f (Pi.basisFun K F)) (B : Set E) := by
    rw [row]
    constructor
    · intro i
      have ia : LinearIndepOn K a (B : Set E) := LinearIndepOn.of_comp T.subtype i
      exact LinearIndependent.map' ia b.toLinearMap (LinearMap.ker_eq_bot.mpr b.injective)
    · intro i
      have ia : LinearIndepOn K a (B : Set E) := LinearIndepOn.of_comp b.toLinearMap i
      exact LinearIndependent.map' ia T.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  rw [eq,free,free]
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h y
    exact ⟨⟨f x,x,rfl⟩,hx⟩
  · intro h y
    obtain ⟨⟨_,x,rfl⟩,hx⟩ := h y
    exact ⟨x,hx⟩

/-- comb.matroids.dual-linear.proof -/
theorem linearDual {L : Type} [Fintype L] (u : Basis J K U) (p : Basis L K (perp U)) :
    (∀ B, Base K (rows U.subtype u) B ↔ Base K (rows (perp U).subtype p) Bᶜ) ∧
    (∀ v : E → W, ∃ n : ℕ, ∃ w : E → Fin n → K, ∀ B, Base K v B ↔ Base K w Bᶜ) := by
  refine ⟨complementary U u p,fun v => ?_⟩
  obtain ⟨S,eq⟩ := representation (K := K) v
  refine ⟨_,rows (perp S).subtype (finBasis K (perp S)),fun B => ?_⟩
  rw [← complementary S (finBasis K S) (finBasis K (perp S))]
  simp only [Base,eq]

end
end Arche.Lessons.Matroids.DualLinear
