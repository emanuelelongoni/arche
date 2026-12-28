import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle1.Filling

open Module LinearMap SimpleGraph
noncomputable section

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V)

/-- One coordinate per undirected edge. Read the reverse direction with a minus sign. -/
abbrev Edge := {e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2}

abbrev Triangle := {t : V × V × V // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
  G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2}

variable (T : Finset (Triangle G))

def curl : (Edge G → ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun d t :=
    let ⟨⟨⟨i,j,k⟩,ij,jk,a,b,c⟩,_⟩ := t
    d ⟨(i,j),ij,a⟩ + d ⟨(j,k),jk,b⟩ - d ⟨(i,k),ij.trans jk,c⟩
  map_add' := by
    intro d f; funext t; rcases t with ⟨⟨⟨i,j,k⟩,_⟩,_⟩; simp; ring
  map_smul' := by
    intro r d; funext t; rcases t with ⟨⟨⟨i,j,k⟩,_⟩,_⟩; simp; ring

def grad : (V → ℝ) →ₗ[ℝ] ker (curl G T) where
  toFun h := ⟨fun e => h e.val.2 - h e.val.1, by
    apply mem_ker.mpr
    funext t; rcases t with ⟨⟨⟨i,j,k⟩,_⟩,_⟩
    simp [curl]⟩
  map_add' := by intro h k; apply Subtype.ext; funext e; simp; ring
  map_smul' := by intro r h; apply Subtype.ext; funext e; simp; ring

abbrev Classes := ker (curl G T) ⧸ range (grad G T)

theorem bound [Fintype V] [DecidableRel G.Adj] (hc : G.Connected) :
    (Fintype.card (Edge G) : ℤ) - Fintype.card V + 1 - T.card ≤
      (finrank ℝ (Classes G T) : ℤ) := by
  obtain ⟨v⟩ := hc.nonempty
  have pos : 0 < finrank ℝ (ker (grad G T)) := by
    apply finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨fun _ => 1, mem_ker.mpr ?_⟩, ?_⟩
    · apply Subtype.ext; funext e; simp [grad]
    · intro eq
      exact one_ne_zero (congrFun (congrArg Subtype.val eq) v : (1 : ℝ) = 0)
  have a := (curl G T).finrank_range_add_finrank_ker
  have b := (grad G T).finrank_range_add_finrank_ker
  have c := (range (grad G T)).finrank_quotient_add_finrank
  have d := (range (curl G T)).finrank_le
  rw [finrank_pi] at a b d
  rw [Fintype.card_coe] at d
  unfold Classes
  omega

abbrev K := completeGraph (Fin 4)
abbrev allFaces : Finset (Triangle K) := Finset.univ

theorem tetrahedron :
    finrank ℝ (Classes K allFaces) = 0 ∧
    (Fintype.card (Edge K) : ℤ) - Fintype.card (Fin 4) + 1 - allFaces.card = -1 := by
  refine ⟨?_, by decide⟩
  have onto : Function.Surjective (grad K allFaces) := by
    intro d
    let h (i : Fin 4) := if hi : 0 < i then d.val ⟨(0,i), hi, ne_of_lt hi⟩ else 0
    refine ⟨h, ?_⟩
    apply Subtype.ext
    funext e
    rcases e with ⟨⟨i,j⟩,ij,a⟩
    change i < j at ij
    change h j - h i = _
    have hj : 0 < j := lt_of_le_of_lt (Fin.zero_le i) ij
    by_cases hi : 0 < i
    · let t : Triangle K := ⟨(0,i,j), hi, ij, ne_of_lt hi, a, ne_of_lt hj⟩
      have eq := congrFun (mem_ker.mp d.property) (⟨t, Finset.mem_univ _⟩ : ↥allFaces)
      simp [curl,t] at eq
      simp [h,hi,hj]
      linarith
    · have z : i = 0 := by omega
      subst i
      simp [h,hj]
  have e := (range (grad K allFaces)).finrank_quotient_add_finrank
  rw [range_eq_top.mpr onto, finrank_top] at e
  unfold Classes
  rw [range_eq_top.mpr onto]
  omega

theorem certificate [Fintype V] [DecidableRel G.Adj] (hc : G.Connected) :
    (Fintype.card (Edge G) : ℤ) - Fintype.card V + 1 - T.card ≤
      (finrank ℝ (Classes G T) : ℤ) ∧
    finrank ℝ (Classes K allFaces) = 0 ∧
    (Fintype.card (Edge K) : ℤ) - Fintype.card (Fin 4) + 1 - allFaces.card = -1 :=
  ⟨bound G T hc, tetrahedron⟩

end
end Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle1.Filling
