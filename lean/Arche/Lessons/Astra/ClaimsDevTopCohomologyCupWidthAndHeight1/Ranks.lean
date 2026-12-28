import Arche.Lessons.SimplicialCohomology.TorusHomology

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Ranks
noncomputable section

open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology Shared CupFormula TorusProducts TorusHomology
open Module
local notation "D" => chains ℚ torus

private lemma all_edges (i : Fin 7) : [0,i].toFinset ∈ torus.faces := by
  by_cases e : 0 = i
  · subst i
    simpa using point_face 0
  obtain ⟨j,hj⟩ := edge_all _ _ e
  have := edge_face j
  rw [hj] at this
  simpa using this

private lemma vertices : finrank ℚ (LinearMap.range ((D).bd 0)) = 6 := by
  obtain ⟨b,hb⟩ := sxBasis (R := ℚ) (n := 0) (fun i => [i]) (fun _ => by simp)
    point_face (fun _ => rfl) (fun i j h => by simpa using h) (fun s _ h => by
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
      exact ⟨a, by simp⟩)
  let c : (D).ZC 0 := ⟨unit ℚ torus, unit_cocycle⟩
  have hc : c ≠ 0 := by
    intro e
    have := LinearMap.congr_fun (congrArg Subtype.val e) (b 0)
    simp [c, hb, unit_vertex] at this
  have one : finrank ℚ ((D).ZC 0) = 1 := by
    apply (finrank_eq_one_iff_of_ne_zero' c hc).mpr
    intro y
    refine ⟨y.val (b 0), Subtype.ext (b.ext fun i => ?_)⟩
    have hy := Cx.mem_ZC.mp y.property (sx ℚ [0,i] rfl (all_edges i))
    rw [bd_edge, map_sub, ← hb, ← hb] at hy
    change y.val (b 0) * unit ℚ torus (b i) = y.val (b i)
    rw [hb i, unit_vertex, mul_one, ← hb i, sub_eq_zero.mp hy]
  have dims := ((D).bd 0).dualMap.finrank_range_add_finrank_ker
  change finrank ℚ (LinearMap.ker ((D).bd 0).dualMap) = 1 at one
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, one, Subspace.dual_finrank_eq,
    finrank_eq_card_basis b, Fintype.card_fin] at dims
  omega

/-- Probe a specified step from a specified starting point. -/
private def probe (i k : Fin 7) : (D).Co 1 :=
  values cyclic 1 fun l => match l with
    | [a,b] => if a = i ∧ b - a = k then 1 else 0
    | _ => 0

private lemma probe_edge (i k a b : Fin 7) (h : [a,b].toFinset ∈ torus.faces)
    (s : step a b) : probe i k (sx ℚ [a,b] rfl h) = if a = i ∧ b - a = k then 1 else 0 :=
  by rw [probe, values_sx cyclic _ _ _ _ (by simpa using s)]

private lemma top_rank : finrank ℚ ((D).Z 2) = 1 := by
  obtain ⟨b,ha,hb⟩ := triangles ℚ
  let Z : (D).Z 2 := ⟨z ℚ, z_cycle⟩
  have nz : Z ≠ 0 := by
    intro e
    have h : z ℚ = 0 := congrArg Subtype.val e
    have h7 := cup_z (R := ℚ)
    rw [h, map_zero] at h7
    norm_num at h7
  apply (finrank_eq_one_iff_of_ne_zero' Z nz).mpr
  intro y
  let A (i : Fin 7) := b.coord (.inl i)
  let B (i : Fin 7) := b.coord (.inr i)
  have rel (i : Fin 7) :
      (D).δ 1 (probe i 3) = -A i - B i ∧
      (D).δ 1 (probe (i+1) 2) = A i + B (i+1) := by
    constructor <;> apply b.ext <;> rintro (j|j) <;>
      obtain ⟨k1,k2,k3,k4,k5,h1,h2,h3,h4,h5⟩ := kinds j <;>
      simp only [A,B,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,
        Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,Cx.δ_apply] <;>
      first | rw [ha] | rw [hb]
    all_goals
      rw [bd_triangle,map_add,map_sub]
      simp [probe_edge _ _ _ _ _ h1, probe_edge _ _ _ _ _ h2,
        probe_edge _ _ _ _ _ h3, probe_edge _ _ _ _ _ h4, probe_edge _ _ _ _ _ h5,
        k1,k2,k3,k4,k5,eq_comm]
  have e (i : Fin 7) : B i y.val = -A i y.val := by
    have h := LinearMap.congr_fun (rel i).1 y.val
    rw [Cx.δ_apply, show (D).bd 1 y.val = 0 from y.property, map_zero,
      LinearMap.sub_apply, LinearMap.neg_apply] at h
    linarith
  have stepA (i : Fin 7) : A (i+1) y.val = A i y.val := by
    have h := LinearMap.congr_fun (rel i).2 y.val
    rw [Cx.δ_apply, show (D).bd 1 y.val = 0 from y.property, map_zero,
      LinearMap.add_apply, e] at h
    linarith
  have same (i : Fin 7) : A i y.val = A 0 y.val := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [show i.succ = i.castSucc + 1 from (by decide : ∀ j : Fin 6, j.succ = j.castSucc + 1) i]
      exact (stepA i.castSucc).trans ih
  refine ⟨A 0 y.val, Subtype.ext (b.repr.injective ?_)⟩
  have ez : z ℚ = ∑ i : Fin 7, b (.inl i) - ∑ i : Fin 7, b (.inr i) := by
    simp only [z,ha,hb]
  change b.repr (_ • z ℚ) = _
  rw [ez, map_smul, map_sub, map_sum, map_sum]
  ext i
  rcases i with i|i
  · change _ = A i y.val
    rw [same i]
    simp [Finsupp.single_apply]
  · change _ = B i y.val
    rw [e i,same i]
    simp [Finsupp.single_apply]

private lemma rankH (n : ℕ) :
    finrank ℚ ((D).H (n+1)) + finrank ℚ (LinearMap.range ((D).bd (n+1))) =
      finrank ℚ ((D).Z (n+1)) := by
  let P := ((D).B (n+1)).comap ((D).Z (n+1)).subtype
  have h : (D).B (n+1) ≤ (D).Z (n+1) := by
    rintro _ ⟨x,rfl⟩
    exact (D).sq _ _
  have e : P.map ((D).Z (n+1)).subtype = (D).B (n+1) := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr h]
  have he := Submodule.finrank_map_subtype_eq ((D).Z (n+1)) P
  rw [e] at he
  exact he.symm ▸ P.finrank_quotient_add_finrank

theorem betti : finrank ℚ ((D).H 1) = 2 ∧ finrank ℚ ((D).H 2) = 1 := by
  obtain ⟨e,_⟩ := sxBasis (R := ℚ) (n := 1) edge (by decide) edge_face (by decide)
    (by decide +kernel) (fun s _ h => by
      obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp h
      exact edge_all a b ne)
  obtain ⟨b,_⟩ := triangles ℚ
  have none := noChains ℚ (K := torus) (n := 3) fun s h => by have := torus_small h; omega
  have no : LinearMap.range ((D).bd 2) = ⊥ := LinearMap.range_eq_bot.mpr
    (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero]; rfl)
  have a := ((D).bd 0).finrank_range_add_finrank_ker
  have c := ((D).bd 1).finrank_range_add_finrank_ker
  have h := rankH 0
  have j := rankH 1
  rw [vertices, finrank_eq_card_basis e] at a
  rw [finrank_eq_card_basis b] at c
  rw [no,finrank_bot] at j
  have t := top_rank
  change finrank ℚ ((D).H 1) + finrank ℚ (LinearMap.range ((D).bd 1)) =
    finrank ℚ (LinearMap.ker ((D).bd 0)) at h
  change finrank ℚ ((D).H 2) + 0 = finrank ℚ (LinearMap.ker ((D).bd 1)) at j
  change finrank ℚ (LinearMap.ker ((D).bd 1)) = 1 at t
  norm_num at a c
  omega


end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyCupWidthAndHeight1.Ranks
