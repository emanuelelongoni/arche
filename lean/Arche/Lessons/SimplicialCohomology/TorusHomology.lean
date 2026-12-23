import Arche.Lessons.SimplicialCohomology.TorusProducts
import Arche.Lessons.Simplicial.Torus

/-! The integral homology of the torus with seven vertices and of the bouquet. For the torus the
coordinates of `Simplicial/Torus.lean` are linked to the chains of the complex. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.TorusHomology
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared TorusProducts Module

section torus
/-- The edges `[i,i+1]`, `[i,i+2]`, `[i,i+3]`. -/
def edge : Fin 7 ⊕ Fin 7 ⊕ Fin 7 → List (Fin 7)
  | .inl i => [i, i+1]
  | .inr (.inl i) => [i, i+2]
  | .inr (.inr i) => [i, i+3]
/-- The triangles `[i,i+1,i+3]` and `[i,i+2,i+3]`. -/
def tri : Fin 7 ⊕ Fin 7 → List (Fin 7)
  | .inl i => [i, i+1, i+3]
  | .inr i => [i, i+2, i+3]

lemma tri_face : ∀ i, (tri i).toFinset ∈ torus.faces
  | .inl i => first_face i
  | .inr i => second_face i
lemma edge₁ (i : Fin 7) : [i, i+1].toFinset ∈ torus.faces :=
  CupFormula.sub_face (by simp) (first_face i)
lemma edge₂ (i : Fin 7) : [i, i+2].toFinset ∈ torus.faces :=
  CupFormula.sub_face (by simp) (second_face i)
lemma edge₃ (i : Fin 7) : [i, i+3].toFinset ∈ torus.faces :=
  CupFormula.sub_face (by simp) (first_face i)
lemma edge_face : ∀ i, (edge i).toFinset ∈ torus.faces
  | .inl i => edge₁ i
  | .inr (.inl i) => edge₂ i
  | .inr (.inr i) => edge₃ i

lemma edge_all : ∀ a b : Fin 7, a ≠ b → ∃ j, (edge j).toFinset = {a, b} := by decide +kernel

lemma point_face (i : Fin 7) : [i].toFinset ∈ torus.faces := ⟨i, .inl (by simp)⟩

lemma points : ∃ b : Basis (Fin 7) ℤ ((chains ℤ torus).X 0),
    ∀ i, b i = sx ℤ [i] rfl (point_face i) :=
  sxBasis (fun i => [i]) (fun _ => by simp) point_face (fun _ => rfl)
    (fun i j h => by simpa using h) (fun s _ h => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
      exact ⟨a, by simp⟩)

lemma edges : ∃ b : Basis (Fin 7 ⊕ Fin 7 ⊕ Fin 7) ℤ ((chains ℤ torus).X 1),
    (∀ i h, b (.inl i) = sx (n := 1) ℤ [i, i+1] rfl h) ∧
    (∀ i h, b (.inr (.inl i)) = sx (n := 1) ℤ [i, i+2] rfl h) ∧
    ∀ i h, b (.inr (.inr i)) = sx (n := 1) ℤ [i, i+3] rfl h := by
  obtain ⟨b, hb⟩ := sxBasis (R := ℤ) (n := 1) edge (by decide) edge_face (by decide) (by decide +kernel) (fun s _ h => by
      obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.mp h
      exact edge_all a b ne)
  exact ⟨b, fun i _ => hb (.inl i), fun i _ => hb (.inr (.inl i)), fun i _ => hb (.inr (.inr i))⟩

lemma triangles (R : Type) [CommRing R] : ∃ b : Basis (Fin 7 ⊕ Fin 7) R ((chains R torus).X 2),
    (∀ i, b (.inl i) = sx (n := 2) R [i, i+1, i+3] rfl (first_face i)) ∧
    ∀ i, b (.inr i) = sx (n := 2) R [i, i+2, i+3] rfl (second_face i) := by
  obtain ⟨b, hb⟩ := sxBasis (R := R) (n := 2) tri (by decide) tri_face (by decide) (by decide +kernel) (fun s ⟨i, hs⟩ h => by
      rcases hs with hs | hs
      · exact ⟨.inl i, by
          rw [Finset.eq_of_subset_of_card_le hs (by rw [h]; exact Finset.card_le_three)]
          simp [tri]⟩
      · exact ⟨.inr i, by
          rw [Finset.eq_of_subset_of_card_le hs (by rw [h]; exact Finset.card_le_three)]
          simp [tri]⟩)
  exact ⟨b, fun i => hb (.inl i), fun i => hb (.inr i)⟩

/-- The unit vectors of `Fin 7 → ℤ`. The shift moves them by one. -/
abbrev u (i : Fin 7) : Torus.V := Pi.single i 1
lemma shift (i : Fin 7) : Torus.S (u i) = u (i+1) := by
  funext j
  change (Pi.single i 1 : Fin 7 → ℤ) (j-1) = (Pi.single (i+1) 1 : Fin 7 → ℤ) j
  rw [Pi.single_apply, Pi.single_apply]
  exact if_congr sub_eq_iff_eq_add rfl rfl

/-- The coordinates of `Simplicial/Torus.lean` are those of the chains of the complex. -/
lemma link : ∃ (e₀ : (chains ℤ torus).X 0 ≃ₗ[ℤ] Torus.V) (e₁ : (chains ℤ torus).X 1 ≃ₗ[ℤ] Torus.Edges)
    (e₂ : (chains ℤ torus).X 2 ≃ₗ[ℤ] Torus.Triangles),
    (∀ x, Torus.d₁ (e₁ x) = e₀ ((chains ℤ torus).bd 0 x)) ∧
    ∀ x, Torus.faces (e₂ x) = e₁ ((chains ℤ torus).bd 1 x) := by
  obtain ⟨b₀, h₀⟩ := points
  obtain ⟨b₁, hx, hy, hz⟩ := edges
  obtain ⟨b₂, ha, hb⟩ := triangles ℤ
  let c : Basis (Fin 7) ℤ Torus.V := Pi.basisFun ℤ (Fin 7)
  let e₀ := b₀.equiv c (Equiv.refl _)
  let e₁ := b₁.equiv (c.prod (c.prod c)) (Equiv.refl _)
  let e₂ := b₂.equiv (c.prod c) (Equiv.refl _)
  have v : ∀ i h, e₀ (sx (n := 0) ℤ [i] rfl h) = u i := fun i h => by
    rw [← h₀]; simp [e₀, c, Finsupp.coe_single]
  have x : ∀ i h, e₁ (sx (n := 1) ℤ [i, i+1] rfl h) = (u i, 0, 0) := fun i h => by
    rw [← hx]; simp [e₁, c]; rfl
  have y : ∀ i h, e₁ (sx (n := 1) ℤ [i, i+2] rfl h) = (0, u i, 0) := fun i h => by
    rw [← hy]; simp [e₁, c]
  have z : ∀ i h, e₁ (sx (n := 1) ℤ [i, i+3] rfl h) = (0, 0, u i) := fun i h => by
    rw [← hz]; simp [e₁, c]
  have a : ∀ i, e₂ (b₂ (.inl i)) = (u i, 0) := fun i => by simp [e₂, c]
  have b : ∀ i, e₂ (b₂ (.inr i)) = (0, u i) := fun i => by simp [e₂, c]
  have two : ∀ i : Fin 7, i+1+1 = i+2 := by decide
  have three : ∀ i : Fin 7, i+2+1 = i+3 := by decide
  have three' : ∀ i : Fin 7, i+1+2 = i+3 := by decide
  refine ⟨e₀, e₁, e₂, fun t => ?_, fun t => ?_⟩
  · refine LinearMap.congr_fun (f := Torus.d₁.comp e₁.toLinearMap)
      (g := e₀.toLinearMap.comp ((chains ℤ torus).bd 0)) (b₁.ext fun i => ?_) t
    change Torus.d₁ (e₁ (b₁ i)) = e₀ ((chains ℤ torus).bd 0 (b₁ i))
    rw [Torus.d₁, LinearMap.comp_apply, Torus.descends]
    rcases i with i | i | i
    · rw [hx i (edge₁ i), CupFormula.bd_edge, map_sub, v, v, x]
      simp [shift]
    · rw [hy i (edge₂ i), CupFormula.bd_edge, map_sub, v, v, y]
      simp [shift, two]
    · rw [hz i (edge₃ i), CupFormula.bd_edge, map_sub, v, v, z]
      simp [shift, two, three]
  · refine LinearMap.congr_fun (f := Torus.faces.comp e₂.toLinearMap)
      (g := e₁.toLinearMap.comp ((chains ℤ torus).bd 1)) (b₂.ext fun i => ?_) t
    change Torus.faces (e₂ (b₂ i)) = e₁ ((chains ℤ torus).bd 1 (b₂ i))
    rcases i with i | i
    · have s : ∀ h, sx (n := 1) ℤ [i+1, i+3] rfl h = sx (n := 1) (K := torus) ℤ [i+1, i+1+2] rfl
          (by rw [three']; exact h) := fun h => by simp only [three']
      rw [a, ha, CupFormula.bd_triangle, map_add, map_sub, s, x, y, z]
      simp [Torus.faces, shift]
    · have s : ∀ h, sx (n := 1) ℤ [i+2, i+3] rfl h = sx (n := 1) (K := torus) ℤ [i+2, i+2+1] rfl
          (by rw [three]; exact h) := fun h => by simp only [three]
      rw [b, hb, CupFormula.bd_triangle, map_add, map_sub, s, x, y, z]
      simp [Torus.faces, shift, two]
end torus

/-- A surjective map of the cycles whose kernel consists of the boundaries gives the homology. -/
lemma identify {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (D : Cx.{0} R) (n : ℕ)
    (q : D.Z n →ₗ[R] M) (onto : Function.Surjective q) (ker : ∀ z, q z = 0 ↔ z.val ∈ D.B n) :
    Nonempty (D.H n ≃ₗ[R] M) :=
  ⟨(Submodule.quotEquivOfEq _ _ (by ext z; exact (ker z).symm)).trans
    (q.quotKerEquivOfSurjective onto)⟩

/-- Without simplices of dimension `n` there are no chains of degree `n`. -/
lemma noChains (R : Type) [CommRing R] {V : Type} [Finite V] [DecidableEq V] {K : Complex V}
    {n : ℕ} (h : ∀ s ∈ K.faces, s.card < n+1) : Subsingleton ((chains R K).X n) := by
  obtain ⟨b, _⟩ := sxBasis (R := R) (K := K) (n := n) (ι := Empty) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun s hs e => absurd (h s hs) (by omega))
  exact b.repr.toEquiv.subsingleton

lemma torus_small {s : Finset (Fin 7)} (hs : s ∈ torus.faces) : s.card ≤ 3 := by
  obtain ⟨i, h | h⟩ := hs <;> exact (Finset.card_le_card h).trans Finset.card_le_three

/-- The groups of the homology that both complexes have. -/
structure Groups {V : Type} [Finite V] [DecidableEq V] (K : Complex V) : Prop where
  zero : Nonempty ((chains ℤ K).H 0 ≃ₗ[ℤ] ℤ)
  one : Nonempty ((chains ℤ K).H 1 ≃ₗ[ℤ] ℤ × ℤ)
  two : Nonempty ((chains ℤ K).H 2 ≃ₗ[ℤ] ℤ)
  high : ∀ n, Subsingleton ((chains ℤ K).H (n+3))

/-- Step 1 for the torus, from `top.simplicial.torus`. -/
theorem torus_groups : Groups torus := by
  obtain ⟨_, _, _, ⟨h₀⟩, ⟨h₁⟩, ⟨h₂⟩⟩ := Torus.homology
  obtain ⟨e₀, e₁, e₂, l₁, l₂⟩ := link
  refine ⟨?_, ?_, ?_, fun n => ?_⟩
  · refine (identify _ 0 ((LinearMap.range Torus.d₁).mkQ.comp
      (e₀.toLinearMap.comp ((chains ℤ torus).Z 0).subtype)) ?_ fun z => ?_).map (·.trans h₀)
    · exact (Submodule.mkQ_surjective _).comp fun v => ⟨⟨e₀.symm v, trivial⟩, e₀.apply_symm_apply v⟩
    · refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨x, h⟩ => ⟨e₁.symm x, ?_⟩,
        fun ⟨x, h⟩ => ⟨e₁ x, (l₁ x).trans (congrArg e₀ h)⟩⟩
      apply e₀.injective
      rw [← l₁, e₁.apply_symm_apply]; exact h
  · have cyc : ∀ z : (chains ℤ torus).Z 1, e₁ z.val ∈ LinearMap.ker Torus.d₁ := fun z => by
      rw [LinearMap.mem_ker, l₁, LinearMap.mem_ker.mp z.property, map_zero]
    refine (identify _ 1 ((LinearMap.range Torus.d₂).mkQ.comp
      ((e₁.toLinearMap.comp ((chains ℤ torus).Z 1).subtype).codRestrict _ cyc)) ?_
        fun z => ?_).map (·.trans h₁)
    · refine (Submodule.mkQ_surjective _).comp fun v => ⟨⟨e₁.symm v.val, ?_⟩,
        Subtype.ext (e₁.apply_symm_apply v.val)⟩
      apply e₀.injective
      rw [← l₁, e₁.apply_symm_apply, map_zero]; exact v.property
    · refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨x, h⟩ => ⟨e₂.symm x, ?_⟩,
        fun ⟨x, h⟩ => ⟨e₂ x, Subtype.ext ((l₂ x).trans (congrArg e₁ h))⟩⟩
      apply e₁.injective
      rw [← l₂, e₂.apply_symm_apply]; exact congrArg Subtype.val h
  · have none := noChains ℤ (K := torus) (n := 3) fun s h => by have := torus_small h; omega
    have cyc : ∀ z : (chains ℤ torus).Z 2, e₂ z.val ∈ LinearMap.ker Torus.faces := fun z => by
      rw [LinearMap.mem_ker, l₂, LinearMap.mem_ker.mp z.property, map_zero]
    refine (identify _ 2 ((e₂.toLinearMap.comp ((chains ℤ torus).Z 2).subtype).codRestrict _ cyc)
      (fun v => ⟨⟨e₂.symm v.val, ?_⟩, Subtype.ext (e₂.apply_symm_apply v.val)⟩)
        fun z => ⟨fun h => ?_, fun ⟨x, h⟩ => ?_⟩).map (·.trans h₂)
    · apply e₁.injective
      rw [← l₂, e₂.apply_symm_apply, map_zero]; exact v.property
    · have h0 : z.val = 0 := e₂.map_eq_zero_iff.mp (congrArg Subtype.val h)
      rw [h0]; exact Submodule.zero_mem _
    · rw [Subsingleton.elim x 0, map_zero] at h
      exact Subtype.ext ((congrArg e₂ h.symm).trans (map_zero e₂))
  · have := noChains ℤ (K := torus) (n := n+3) fun s h => by have := torus_small h; omega
    infer_instance
end Arche.Lessons.SimplicialCohomology.TorusHomology
