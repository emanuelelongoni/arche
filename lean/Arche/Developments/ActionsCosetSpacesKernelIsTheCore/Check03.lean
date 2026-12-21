import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
namespace Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check03
open Equiv
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable {G : Type*} [Group G]
open MulAction
abbrev K (H : Subgroup G) := (toPermHom G (G ⧸ H)).ker

lemma fixes (H : Subgroup G) (g a : G) :
    g • (a : G ⧸ H) = (a : G ⧸ H) ↔ a⁻¹ * g * a ∈ H := by
  change ((↑(g*a) : G ⧸ H) = ↑a) ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

lemma allFix (H : Subgroup G) (g : G) :
    g ∈ K H ↔ ∀ a : G, g • (a : G ⧸ H) = (a : G ⧸ H) := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff, QuotientGroup.forall_mk]
  rfl

abbrev P (n : ℕ) := Perm (Fin n)
def t : P 3 := c[0,1]
def u : P 3 := c[0,2]
def v : P 3 := c[1,2]
def z : P 3 := c[0,1,2]
def S : List (P 3) := [1,t,u,v,z,z⁻¹]
def r : P 4 := c[0,1,2,3]
def s : P 4 := c[1,3]
def D : List (P 4) := [1,r,r^2,r^3,s,r*s,r^2*s,r^3*s]
variable {n : ℕ}
def coset (H : List (P n)) (a : P n) := (H.map (a * ·)).toFinset

def sub (G H : List (P n)) :=
  decide (1 ∈ H) && H.all fun x => decide (x ∈ G ∧ x⁻¹ ∈ H) &&
    H.all fun y => decide (x*y ∈ H)
def normal (G N : List (P n)) :=
  G.all fun a => N.all fun x => decide (a*x*a⁻¹ ∈ N)
def holds (G H N : List (P n)) :=
  N.all fun x => G.all fun a => decide (coset H (x*a) = coset H a)

theorem certificate (H N : Subgroup G) :
    (N.Normal → N ≤ H → N ≤ K H) ∧ (N ≤ K H → N ≤ H) ∧
    sub S [1,t] = true ∧ holds S [1,t] [1,t] = false ∧
    sub S [1,z,z⁻¹] = true ∧ normal S [1,z,z⁻¹] = true ∧
    holds S [1,t] [1,z,z⁻¹] = false ∧
    sub D [1,s] = true ∧ sub D [1,r^2,s,r^2*s] = true ∧
    holds D [1,r^2,s,r^2*s] [1,s] = true ∧ normal D [1,s] = false := by
  refine ⟨?_,?_,by decide⟩
  · intro hn h x hx
    apply (allFix H x).mpr
    intro a
    exact (fixes H x a).mpr (h (by simpa using hn.conj_mem x hx a⁻¹))
  · intro h x hx
    simpa using (fixes H x 1).mp ((allFix H x).mp (h hx) 1)
#print axioms certificate
end Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check03
