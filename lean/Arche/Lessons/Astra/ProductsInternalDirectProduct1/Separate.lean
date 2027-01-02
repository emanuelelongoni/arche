import Mathlib

namespace Arche.Lessons.Astra.ProductsInternalDirectProduct1.Separate
open scoped Pointwise

theorem unique_iff {G : Type*} [Group G] (H K : Subgroup G) :
    (∀ g ∈ (H : Set G) * (K : Set G), ∃! t : H × K, (t.1 : G) * (t.2 : G) = g) ↔
      H ⊓ K = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro x hx
    have e := h x ⟨x, hx.1, 1, K.one_mem, mul_one x⟩
    have p : ((⟨x,hx.1⟩, 1) : H × K) = (1, ⟨x,hx.2⟩) :=
      e.unique (mul_one x) (one_mul x)
    exact Subgroup.mem_bot.mpr (congrArg (fun t : H × K => (t.1 : G)) p)
  · rintro meet _ ⟨a,ha,b,hb,rfl⟩
    refine ⟨(⟨a,ha⟩,⟨b,hb⟩), rfl, ?_⟩
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ he
    change x*y = a*b at he
    have eq : a⁻¹*x = b*y⁻¹ := by
      calc
        _ = a⁻¹*(x*y)*y⁻¹ := by group
        _ = _ := by rw [he]; group
    have mem : a⁻¹*x ∈ H ⊓ K :=
      ⟨H.mul_mem (H.inv_mem ha) hx, eq.symm ▸ K.mul_mem hb (K.inv_mem hy)⟩
    rw [meet, Subgroup.mem_bot] at mem
    have xeq : x = a := (inv_mul_eq_one.mp mem).symm
    subst x
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))

end Arche.Lessons.Astra.ProductsInternalDirectProduct1.Separate
