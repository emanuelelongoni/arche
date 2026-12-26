import Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared

namespace Arche.Lessons.Astra.NilpotentStabilityGroups1.Depth
open Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] {n : ℕ} (C : Chain G n)

def depth (j : ℕ) : Subgroup C.stab where
  carrier := {a | ∀ i, ∀ x ∈ C.term i, x⁻¹ * a.val x ∈ C.term (i+j)}
  one_mem' := by intro i x _; change x⁻¹*x ∈ _; simp
  mul_mem' := by
    intro a b ha hb i x hx
    have e := (C.term (i+j)).mul_mem (hb i x hx) (ha i (b.val x) (C.preserve b.property i hx))
    rw [← mul_assoc,mul_inv_cancel_right] at e
    exact e
  inv_mem' := by
    intro a ha i x hx
    obtain ⟨y,hy,rfl⟩ := C.onto a.property i x hx
    change (a.val y)⁻¹ * a.val⁻¹ (a.val y) ∈ _
    simpa using (C.term (i+j)).inv_mem (ha i y hy)

variable (h : ∀ i, (C.term i).Normal)
include h

lemma compare {j k : ℕ} {a b : C.stab} (ha : a ∈ depth C j) (hb : b ∈ depth C k)
    (i : ℕ) (x : G) (hx : x ∈ C.term i) :
    (b.val (a.val x))⁻¹ * a.val (b.val x) ∈ C.term (i+(j+k)) := by
  let M := C.term (i+(j+k))
  have : M.Normal := h _
  let q := QuotientGroup.mk' M
  let u := x⁻¹ * a.val x
  let v := x⁻¹ * b.val x
  have hu : u ∈ C.term (i+j) := ha i x hx
  have hv : v ∈ C.term (i+k) := hb i x hx
  have fixed (y : G) (hy : y ∈ C.term (i+k)) : q (a.val y) = q y := by
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    change _ ∈ C.term (i+(j+k))
    rw [show i+(j+k) = i+k+j by omega]
    exact ha _ _ hy
  have fixed' : q (b.val u) = q u := by
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    change _ ∈ C.term (i+(j+k))
    rw [← add_assoc]
    exact hb _ _ hu
  have ax : x*u = a.val x := mul_inv_cancel_left _ _
  have bx : x*v = b.val x := mul_inv_cancel_left _ _
  have comm : q u * q v = q v * q u := by
    have e := fixed _ ((h (i+k)).conj_mem v hv x)
    rw [map_mul a.val,map_mul a.val,map_inv a.val,map_mul q,map_mul q,map_inv q,
      fixed v hv,← ax,map_mul q x u,map_mul q (x*v),map_mul q x v,map_inv q] at e
    calc
      _ = (q x)⁻¹ * (q (x*u)*q v*(q (x*u))⁻¹) * q x * q u := by rw [map_mul q x u]; group
      _ = _ := by rw [map_mul q x u,e]; group
  change _ ∈ M
  apply QuotientGroup.eq.mp
  change q (b.val (a.val x)) = q (a.val (b.val x))
  calc
    _ = q (x*v) * q u := by rw [← ax,map_mul b.val,map_mul q (b.val x),fixed',bx]
    _ = q (x*u) * q v := by rw [map_mul q x v,map_mul q x u,mul_assoc,mul_assoc,comm]
    _ = _ := by rw [← bx,map_mul (a.val),map_mul q (a.val x),fixed v hv,ax]

lemma deeper (j k : ℕ) : ⁅depth C j, depth C k⁆ ≤ depth C (j+k) := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb i x hx
  -- Mathlib uses ab(ba)⁻¹, so compare at the preimage under ba.
  obtain ⟨y,hy,rfl⟩ := C.onto (b*a).property i x hx
  have e : ⁅a,b⁆ * (b*a) = a*b := by rw [commutatorElement_def]; group
  have ex : (⁅a,b⁆ : C.stab).val ((b*a).val y) = (a*b).val y :=
    congrArg (fun z : C.stab => z.val y) e
  rw [ex]
  exact compare C h ha hb i y hy

theorem bound : (⊤ : Subgroup C.stab).lowerCentralSeries (n-1) = ⊥ := by
  have one : (⊤ : Subgroup C.stab) ≤ depth C 1 := fun a _ => a.property
  have incl (m : ℕ) : (⊤ : Subgroup C.stab).lowerCentralSeries m ≤ depth C (m+1) := by
    induction m with
    | zero => exact one
    | succ m ih => exact (Subgroup.commutator_mono ih one).trans (deeper C h _ _)
  apply eq_bot_iff.mpr
  intro a ha
  apply mem_bot.mpr
  apply Subtype.ext
  ext x
  have e := incl _ ha 0 x (by rw [C.start]; trivial)
  rw [C.stop _ (by omega),mem_bot,inv_mul_eq_one] at e
  exact e.symm

end Arche.Lessons.Astra.NilpotentStabilityGroups1.Depth
