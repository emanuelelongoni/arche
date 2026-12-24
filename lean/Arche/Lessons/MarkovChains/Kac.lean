import Mathlib
import Arche.Lessons.MarkovChains.ReturnTimes
import Arche.Lessons.MarkovChains.Harmonic

open Finset
noncomputable section
namespace Arche.Lessons.MarkovChains.Kac
open HittingFinite (avg)
open Harmonic (Harm extrema)
open ReturnTimes (Stationary visits excursion normalized)
-- The files that use this theorem speak of `Kac.Chain` and so on.
export HittingFinite (Chain Reach q bounds later geometric)
export ReturnTimes (normalize)

variable {S : Type} [Fintype S] [DecidableEq S]

variable (C : Chain S)

variable [Nonempty S]

open Matrix Module

lemma onlyOne (irr : ∀ u v, Reach C u v) (π μ : S → ℝ)
    (hp : Stationary C π) (hm : Stationary C μ) : μ = π := by
  let M := C.p - 1
  let a := Classical.choice (inferInstance : Nonempty S)
  have col (f : S → ℝ) : f ∈ M.mulVecLin.ker ↔ C.p.mulVec f = f := by
    simp [M,LinearMap.mem_ker,sub_eq_zero]
  have constant (f : M.mulVecLin.ker) (x : S) : f.val x = f.val a := by
    have harm : Harm C {a} f.val := fun y _ =>
      congrFun ((col _).mp f.property).symm y
    obtain ⟨⟨b,hb,up⟩,⟨d,hd,lo⟩⟩ := extrema C {a} (fun y => ⟨a,by simp,irr y a⟩) _ harm
    simp only [mem_singleton] at hb hd
    subst b d
    exact le_antisymm (up x) (lo x)
  let e : M.mulVecLin.ker := ⟨fun _ => 1,(col _).mpr (funext fun x => avg C x 1)⟩
  have he : e ≠ 0 := by
    intro h
    exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun v : M.mulVecLin.ker => v.val a) h)
  have dim : finrank ℝ M.mulVecLin.ker = 1 := by
    apply (finrank_eq_one_iff_of_ne_zero' e he).mpr
    intro f
    refine ⟨f.val a,Subtype.ext (funext fun x => ?_)⟩
    change f.val a * 1 = f.val x
    rw [mul_one,constant f x]
  have dual : finrank ℝ M.transpose.mulVecLin.ker = 1 := by
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    have k := M.transpose.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,dim] at h
    rw [finrank_range_mulVecLin,rank_transpose] at k
    exact Nat.add_left_cancel (k.trans h.symm)
  have row (v) (hv : Stationary C v) : v ∈ M.transpose.mulVecLin.ker := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose]
    simp only [M,vecMul_sub,vecMul_one,sub_eq_zero]
    exact funext hv.2.2
  let p : M.transpose.mulVecLin.ker := ⟨π,row _ hp⟩
  have nz : p ≠ 0 := by
    intro h
    have heq : π = 0 := congrArg Subtype.val h
    have := hp.2.1
    simp [heq] at this
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' p nz).mp dual ⟨μ,row _ hm⟩
  have eq : c • π = μ := congrArg Subtype.val hc
  have sum := hm.2.1
  rw [← eq] at sum
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hp.2.1,mul_one] at sum
  simpa [sum] using eq.symm

/-- prob.chains.kac.proof. Unique stationary row and reciprocal mean return. -/
theorem kac (irr : ∀ u v, Reach C u v) :
    ∃ π, Stationary C π ∧ (∀ μ, Stationary C μ → μ = π) ∧
      ∀ x, π x = 1 / (∑' t, later C {x} t x) ∧ 0 < π x := by
  let b := Classical.choice (inferInstance : Nonempty S)
  refine ⟨_,normalized C b irr,fun μ => onlyOne C irr _ μ (normalized C b irr),fun x => ?_⟩
  obtain ⟨hn,h1,ht,_⟩ := excursion C x irr
  have eq := onlyOne C irr _ _ (normalized C x irr) (normalized C b irr)
  have pos := sum_pos' (s := univ) (f := visits C x) (fun y _ => hn y)
    ⟨x,mem_univ _,by rw [h1]; norm_num⟩
  rw [congrFun eq x,h1,← ht]
  exact ⟨rfl,div_pos zero_lt_one pos⟩

end Arche.Lessons.MarkovChains.Kac
