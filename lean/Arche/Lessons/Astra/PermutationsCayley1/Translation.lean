import Arche.Lessons.Astra.PermutationsCayley1.Shared
import Arche.Lessons.Astra.PermutationsCayley1.Cosets
import Arche.Lessons.Astra.PermutationsCayley1.Returns
namespace Arche.Lessons.Astra.PermutationsCayley1.Translation
open Arche.Lessons.CertFour.PermCycles.Regular
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
def Claim (g : G) : Prop := Shared.Data g (lam G g) ∧ Shared.Data g (rho G g) ∧
  ∀ x y, ((lam G g).SameCycle x y ↔ ∃ h ∈ Subgroup.zpowers g, h*x=y) ∧
    ((rho G g).SameCycle x y ↔ ∃ h ∈ Subgroup.zpowers g, x*h=y)

theorem cosets (g : G) : Claim g :=
  ⟨Shared.uniform g _ (fun x => by rw [lam_apply,mul_eq_right]) (fun x => (Cosets.sizes g x).1),
   Shared.uniform g _ (fun x => by rw [rho_apply,mul_eq_left,inv_eq_one]) (fun x => (Cosets.sizes g x).2),
   Cosets.same_cosets g⟩

theorem returns (g : G) : Claim g :=
  ⟨Shared.uniform g _ (fun x => by rw [lam_apply,mul_eq_right]) (fun x => (Returns.sizes g x).1),
   Shared.uniform g _ (fun x => by rw [rho_apply,mul_eq_left,inv_eq_one]) (fun x => (Returns.sizes g x).2),
   Cosets.same_cosets g⟩
end Arche.Lessons.Astra.PermutationsCayley1.Translation
