import Arche.Lessons.TreeActions.Words

/-! The special case of trivial edge groups (grp.trees.graph-of-groups). -/
namespace Arche.Lessons.TreeActions.SpecialCases
open Graphs SGraph GraphOfGroups GG Monoid
open scoped Classical

universe u v w x
variable {V : Type u} {E : Type v} {Y : SGraph V E} (𝒢 : GG.{u, v, w, x} Y)

/-- One direction of each edge outside `T`. -/
def OneDirection (T : Y.Sub) (B : Set E) : Prop :=
  (∀ e ∈ B, e ∉ T.edges ∧ Y.rev e ∉ B) ∧ ∀ e ∉ T.edges, e ∈ B ∨ Y.rev e ∈ B

lemma exists_oneDirection (T : Y.Sub) : ∃ B, OneDirection T B := by
  obtain ⟨O, hO⟩ := Words.exists_orientation Y
  refine ⟨O \ T.edges, fun e he => ⟨he.2, fun h => (hO e).mp h.1 he.1⟩, fun e he => ?_⟩
  by_cases h : e ∈ O
  · exact Or.inl ⟨h, he⟩
  · exact Or.inr ⟨(hO e).mpr h, fun h' => he (Y.rev_rev e ▸ T.rev_mem _ h')⟩

/-- If all edge groups are trivial, the fundamental group is the free product of the vertex groups
and of a free group. A basis of the free group consists of one direction of each edge outside `T`. -/
theorem trivialEdges (T : Y.Sub) (h : ∀ e, Subsingleton (𝒢.edge e)) {B : Set E}
    (hB : OneDirection T B) : Function.Bijective (Monoid.Coprod.lift
      (CoprodI.lift fun v => (𝒢.toπ T).comp (𝒢.fV v))
      (FreeGroup.lift fun e : B => 𝒢.toπ T (𝒢.fE e))) := by
  let P := Monoid.Coprod (CoprodI 𝒢.vert) (FreeGroup B)
  let b (e : B) : P := Monoid.Coprod.inr (FreeGroup.of e)
  let φE (e : E) : P := if h : e ∈ B then b ⟨e, h⟩ else
    if h : Y.rev e ∈ B then (b ⟨_, h⟩)⁻¹ else 1
  have h1 (e) : φE (Y.rev e) * φE e = 1 := by
    simp only [φE, Y.rev_rev]
    by_cases h : e ∈ B
    · simp [h, (hB.1 e h).2]
    · by_cases h' : Y.rev e ∈ B <;> simp [h, h']
  have h2 (e) (a : 𝒢.edge e) : φE e * (Monoid.Coprod.inl.comp CoprodI.of : 𝒢.vert _ →* P)
      (𝒢.α e a) * (φE e)⁻¹ = (Monoid.Coprod.inl.comp CoprodI.of : 𝒢.vert _ →* P)
      (𝒢.α (Y.rev e) (𝒢.bar e a)) := by
    rw [Subsingleton.elim a 1]; simp only [map_one, mul_one, mul_inv_cancel]
  have h3 (e) (he : e ∈ T.edges) : φE e = 1 := by
    have n1 : e ∉ B := fun h => (hB.1 e h).1 he
    have n2 : Y.rev e ∉ B := fun h => (hB.1 _ h).1 (T.rev_mem e he)
    simp [φE, n1, n2]
  let ψ : 𝒢.π T →* P := liftπ (fun v => Monoid.Coprod.inl.comp CoprodI.of) φE h1 h2 T h3
  have ψV (v g) : ψ (𝒢.toπ T (𝒢.fV v g)) = Monoid.Coprod.inl (CoprodI.of g) :=
    (liftπ_toπ _ _ h1 h2 T h3 _).trans (liftF_fV _ _ h1 h2 v g)
  have ψE (e) : ψ (𝒢.toπ T (𝒢.fE e)) = φE e :=
    (liftπ_toπ _ _ h1 h2 T h3 _).trans (liftF_fE _ _ h1 h2 e)
  constructor
  · refine Function.LeftInverse.injective (g := ψ) fun x => ?_
    refine DFunLike.congr_fun (f := ψ.comp _) (g := MonoidHom.id P) ?_ x
    refine Monoid.Coprod.hom_ext (CoprodI.ext_hom _ _ fun v => MonoidHom.ext fun g => ?_)
      (FreeGroup.ext_hom _ _ fun e => ?_)
    · simpa using ψV v g
    · have := ψE e
      simpa [φE, b] using this
  · intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    rw [← MonoidHom.mem_range]
    induction x using induction_F with
    | one => rw [map_one]; exact one_mem _
    | hV v g => exact ⟨Monoid.Coprod.inl (CoprodI.of g), by simp [toπ]⟩
    | hE e =>
      by_cases he : e ∈ T.edges
      · have := toπ_edge (𝒢 := 𝒢) he
        rw [toπ] at this
        rw [this]; exact one_mem _
      · rcases hB.2 e he with h | h
        · exact ⟨b ⟨e, h⟩, by simp [b, toπ]⟩
        · refine ⟨(b ⟨_, h⟩)⁻¹, ?_⟩
          simp [b, toπ, fE_rev]
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

end Arche.Lessons.TreeActions.SpecialCases
