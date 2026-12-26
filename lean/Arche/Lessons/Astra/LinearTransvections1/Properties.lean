import Mathlib

namespace Arche.Lessons.Astra.LinearTransvections1.Properties
open Module
open LinearEquiv (transvection)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Proper (g : V ≃ₗ[K] V) : Prop :=
  ∃ (f : Dual K V) (u : V) (h : f u = 0), f ≠ 0 ∧ u ≠ 0 ∧ g = transvection h

def Hyper (g : V ≃ₗ[K] V) (H : Submodule K V) : Prop :=
  finrank K H + 1 = finrank K V ∧ (∀ x ∈ H, g x = x) ∧ ∀ x, g x - x ∈ H

def N (g : V ≃ₗ[K] V) : Module.End K V := g.toLinearMap - LinearMap.id

private lemma witness {f : Dual K V} (hf : f ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra! h
  exact hf (LinearMap.ext h)

private lemma nontrivial {f : Dual K V} {u : V} (h : f u = 0) (hf : f ≠ 0) (hu : u ≠ 0) :
    transvection h ≠ 1 := by
  obtain ⟨x,hx⟩ := witness hf
  intro e
  have he : x + f x • u = x := LinearEquiv.congr_fun e x
  exact (smul_ne_zero hx hu) (add_eq_left.mp he)

private lemma criteria [FiniteDimensional K V] (g : V ≃ₗ[K] V) :
    List.TFAE [Proper g, g ≠ 1 ∧ ∃ H, Hyper g H,
      g ≠ 1 ∧ finrank K (N g).range = 1 ∧ N g ^ 2 = 0] := by
  tfae_have 1 → 2 := by
    rintro ⟨f,u,h,hf,hu,rfl⟩
    refine ⟨nontrivial h hf hu, f.ker, Dual.finrank_ker_add_one_of_ne_zero hf, ?_, ?_⟩
    · intro x hx
      change f x = 0 at hx
      rw [LinearEquiv.transvection.apply, hx, zero_smul, add_zero]
    · intro x
      simp [LinearMap.mem_ker, LinearMap.transvection.apply,h]
  tfae_have 2 → 3 := by
    rintro ⟨hg,H,dim,fix,sub⟩
    have inc : H ≤ (N g).ker := fun x hx => sub_eq_zero.mpr (fix x hx)
    have ne : (N g).ker ≠ ⊤ := by
      intro e
      apply hg
      ext x
      exact sub_eq_zero.mp (show N g x = 0 by rw [LinearMap.ker_eq_top.mp e]; rfl)
    refine ⟨hg,?_,?_⟩
    · have := Submodule.finrank_lt ne
      have := Submodule.finrank_mono inc
      have := (N g).finrank_range_add_finrank_ker
      omega
    · ext x
      exact inc (show N g x ∈ H from sub x)
  tfae_have 3 → 1 := by
    rintro ⟨hg,hr,hs⟩
    obtain ⟨f,u,he⟩ := (LinearEquiv.mem_dilatransvections_iff_finrank (e := g)).mpr hr.le
    have act (x : V) : g x = x + f x • u := LinearMap.congr_fun he x
    have hf : f ≠ 0 := by
      intro e
      apply hg
      ext x
      simp [act,e]
    have hu : u ≠ 0 := by
      intro e
      apply hg
      ext x
      simp [act,e]
    have hn (x : V) : N g x = f x • u := by simp [N,act]
    obtain ⟨x,hx⟩ := witness hf
    have sq : N g (N g x) = 0 := LinearMap.congr_fun hs x
    have h : f u = 0 := by simpa [hn,hx,hu,smul_eq_zero] using sq
    exact ⟨f,u,h,hf,hu,LinearEquiv.ext act⟩
  tfae_finish

private lemma rescale {f d : Dual K V} {u v : V} (h : f u = 0) (k : d v = 0)
    (hu : u ≠ 0) (hd : d ≠ 0) (hv : v ≠ 0) :
    transvection h = transvection k ↔ ∃ c : K, c ≠ 0 ∧ v = c • u ∧ d = c⁻¹ • f := by
  constructor
  · intro e
    have eq (x : V) : f x • u = d x • v := add_left_cancel
      (show x + f x • u = x + d x • v from LinearEquiv.congr_fun e x)
    obtain ⟨x,hx⟩ := witness hd
    let c := (d x)⁻¹ * f x
    have ev : v = c • u := by rw [show c = _ from rfl, mul_smul, eq, inv_smul_smul₀ hx]
    have hc : c ≠ 0 := fun z => hv (by rw [ev,z,zero_smul])
    refine ⟨c,hc,ev,?_⟩
    ext y
    have ey := eq y
    rw [ev,smul_smul] at ey
    have ef : f y = d y * c := smul_left_injective K hu ey
    change d y = c⁻¹ * f y
    rw [ef,mul_comm (d y),inv_mul_cancel_left₀ hc]
  · rintro ⟨c,hc,ev,ed⟩
    ext y
    rw [LinearEquiv.transvection.apply,LinearEquiv.transvection.apply,ev,ed]
    simp [smul_smul,mul_right_comm _ _ c,hc]
