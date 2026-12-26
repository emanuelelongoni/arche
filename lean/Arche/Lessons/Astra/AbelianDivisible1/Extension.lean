import Arche.Lessons.Astra.AbelianDivisible1.Shared
import Arche.Lessons.CertFour.AbDual.ExtendByOneElement

namespace Arche.Lessons.Astra.AbelianDivisible1.Extension
open Shared Arche.Lessons.CertFour.AbDual.ExtendByOneElement

variable {G D : Type*} [AddCommGroup G] [AddCommGroup D]

/-- Order partial integer-linear maps by extension. A chain's union map is
LinearPMap.sSup. Zorn then gives a maximal one above the given map. -/
theorem extend (hd : Divisible D) (H : AddSubgroup G) (f : H →+ D) :
    ∃ g : G →+ D, ∀ x : H, g x = f x := by
  let p : G →ₗ.[ℤ] D := ⟨H.toIntSubmodule,f.toIntLinearMap⟩
  obtain ⟨q,hpq,hq⟩ := zorn_le_nonempty_Ici₀ p
    (fun c _ hc _ _ => ⟨LinearPMap.sSup c hc.directedOn,fun _ h => LinearPMap.le_sSup _ h⟩)
    p le_rfl
  have all (x : G) : x ∈ q.domain := by
    let K := q.domain.toAddSubgroup
    let g : K →+ D := q.toFun.toAddMonoidHom
    obtain ⟨I,hI,⟨n,hn,_⟩,step⟩ := extendByOneElement K g x
    have hx : (n : ℤ) • x ∈ K :=
      (hI _).mp (hn.symm ▸ AddSubgroup.mem_zmultiples (n : ℤ))
    obtain ⟨criterion,zero⟩ := step n hn hx
    have sol : ∃ d : D, (n : ℤ) • d = g ⟨_,hx⟩ := by
      by_cases h : n = 0
      · exact ⟨0,zero h 0⟩
      · simp only [natCast_zsmul]
        exact hd n (Nat.pos_of_ne_zero h) _
    obtain ⟨d,hd'⟩ := sol
    obtain ⟨g',hg',_⟩ := (criterion d).1.mpr hd'
    let r : G →ₗ.[ℤ] D := ⟨(K ⊔ AddSubgroup.zmultiples x).toIntSubmodule,g'.toIntLinearMap⟩
    have qr : q ≤ r := by
      refine ⟨show K ≤ K ⊔ AddSubgroup.zmultiples x from le_sup_left,?_⟩
      rintro ⟨y,hy⟩ ⟨z,hz⟩ (e : y = z)
      subst z
      exact (hg' y hy hz).symm
    exact (hq qr).1 (show x ∈ K ⊔ AddSubgroup.zmultiples x from
      (le_sup_right : AddSubgroup.zmultiples x ≤ _ ) (AddSubgroup.mem_zmultiples x))
  let g : G →+ D := AddMonoidHom.mk' (fun y => q ⟨y,all y⟩) (fun y z =>
    q.map_add ⟨y,all y⟩ ⟨z,all z⟩)
  exact ⟨g,fun x => (hpq.2 (x := x) (y := ⟨x,all x⟩) rfl).symm⟩

theorem extension (D : Type*) [AddCommGroup D] :
    (Divisible D → ∀ (G : Type*) [AddCommGroup G] (H : AddSubgroup G) (f : H →+ D),
      ∃ g : G →+ D, ∀ x : H, g x = f x) ∧
    ((∀ n : ℕ, 0 < n → ∀ f : AddSubgroup.zmultiples (n : ℤ) →+ D,
        ∃ g : ℤ →+ D, ∀ x : AddSubgroup.zmultiples (n : ℤ), g x = f x) → Divisible D) := by
  refine ⟨fun h _ _ => extend h,?_⟩
  intro h n hn x
  have nz : (n : ℤ) ≠ 0 := by omega
  let e := AddSubgroup.zmultiplesEquivInt nz
  obtain ⟨g,hg⟩ := h n hn ((zmultiplesHom D x).comp e.toAddMonoidHom)
  refine ⟨g 1,?_⟩
  simpa [e,← map_nsmul] using hg (e.symm 1)
