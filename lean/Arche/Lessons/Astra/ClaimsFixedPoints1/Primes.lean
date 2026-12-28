import Arche.Lessons.ClassicalNumbers.Windmills
import Arche.Lessons.ClassicalNumbers.OneModuloFour

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsFixedPoints1.Primes
noncomputable section

open Arche.Lessons.ClassicalNumbers.Windmills
open Arche.Lessons.ClassicalNumbers.TwoInvolutions

abbrev W (p : ℕ) := ↥(S p)

def swap {p : ℕ} (a : W p) : W p := ⟨f a.val, f_maps _ a.property⟩

def recut {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (a : W p) : W p :=
  ⟨g a.val, g_maps hp (by omega) _ a.property⟩

def start {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) : W p :=
  ⟨(1,1,((p/4 : ℕ) : ℤ)), ((fixed hp (show p = 4*(p/4)+1 by omega) _).mpr rfl).1⟩

theorem certificate (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) :
    (∀ x y z : ℤ, (x,y,z) ∈ S p ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2 + 4*y*z = p) ∧
    (S p : Set (ℤ × ℤ × ℤ)).Finite ∧
    Function.Involutive (recut hp h) ∧
    (∀ a : W p, recut hp h a = a ↔ a = start hp h) ∧
    Odd (S p).card ∧ Function.Involutive (@swap p) ∧
    (let w := walk swap (recut hp h) (start hp h)
     ∃ m : ℕ, IsLeast {k | w (k+1) = w k} m ∧ Set.InjOn w (Set.Iic m) ∧
       Even m ∧ swap (w m) = w m ∧ (w m).val.2.1 = (w m).val.2.2 ∧
       (p : ℤ) = (w m).val.1 ^ 2 + (2*(w m).val.2.1)^2) := by
  have inv : Function.Involutive (recut hp h) :=
    fun a => Subtype.ext (g_inv hp (by omega) _ a.property)
  have fx (a : W p) : recut hp h a = a ↔ a = start hp h := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    exact (and_iff_right a.property).symm.trans (fixed hp (show p = 4*(p/4)+1 by omega) a.val)
  have sw : Function.Involutive (@swap p) := fun _ => rfl
  refine ⟨fun _ _ _ => mem_S, (S p).finite_toSet, inv, fx, odd_card hp h, sw, ?_⟩
  let w := walk swap (recut hp h) (start hp h)
  obtain ⟨m,least,inj,_,odd,last⟩ := twoInvolutions sw inv ((fx _).mpr rfl)
  have even : Even m := by
    by_contra hn
    obtain ⟨eq,ne⟩ := odd (Nat.not_even_iff_odd.mp hn)
    exact ne ((fx _).mp eq)
  have stop : swap (w m) = w m := last fun a => (fx a).mp
  have yz : (w m).val.2.1 = (w m).val.2.2 :=
    congrArg (fun a : W p => a.val.2.2) stop
  refine ⟨m,least,inj,even,stop,yz,?_⟩
  have eq := (mem_S.mp (w m).property).2.2.2
  rw [← eq,← yz]
  ring

end
end Arche.Lessons.Astra.ClaimsFixedPoints1.Primes
