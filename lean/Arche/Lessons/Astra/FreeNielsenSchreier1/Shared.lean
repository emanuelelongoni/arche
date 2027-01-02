import Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis


namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Shared

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis

variable {X : Type*} {H : Subgroup (FreeGroup X)} {r : Cosets H → FreeGroup X}

def gamma (r : Cosets H → FreeGroup X) (c : Cosets H) (y : X × Bool) : FreeGroup X :=
  r c * mk [y] * (r (move H (mk [y]) c))⁻¹

theorem gamma_mem (h : IsSchreier H r) (c : Cosets H) (y : X × Bool) : gamma r c y ∈ H :=
  coset_eq.mp ((h.mem _).trans (h.move_rep c (mk [y])))

theorem gamma_one (h : IsSchreier H r) (c : Cosets H) (y : X × Bool) :
    gamma r c y = 1 ↔ r c * mk [y] ∈ Set.range r := by
  rw [gamma, mul_inv_eq_one]
  exact ⟨fun e => ⟨_, e.symm⟩, fun h' => by rw [h.move_rep, h.rep_of_mem h']⟩

theorem gamma_bar (r : Cosets H → FreeGroup X) (c : Cosets H) (y : X × Bool) :
    gamma r (move H (mk [y]) c) (bar y) = (gamma r c y)⁻¹ := by
  rw [gamma, mk_bar, move_move, mul_inv_cancel, move_one, gamma, mul_inv_rev,
    mul_inv_rev, inv_inv, mul_assoc]

end Arche.Lessons.Astra.FreeNielsenSchreier1.Shared
