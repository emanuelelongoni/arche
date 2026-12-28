import Arche.Lessons.MissingAlgebra.Parameters.Loops
import Mathlib.GroupTheory.Solvable
import Mathlib.Topology.Homotopy.Lifting

/-! Root transport in a continuous family of monic polynomials with distinct
roots, by pullback of Archē's covering of the space of coefficients. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Motion

open Set Metric Filter Topology
open scoped unitInterval
open Arche.Lessons.MissingAlgebra.Parameters

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Regular (n : ℕ) := Base (1 : MvPolynomial (Fin n) ℂ)

variable {n : ℕ} {U : Set ℂ} {a b d : U}
abbrev Family (U : Set ℂ) (n : ℕ) := C(U, Regular n)

def fiber (u : Regular n) := (Loops.proj 1) ⁻¹' ({u} : Set (Regular n))
abbrev Root (u : Regular n) := ↥(fiber u)

def value {u : Regular n} (x : Root u) : ℂ := x.1.1.2

lemma first {u : Regular n} (x : Root u) : x.1.1.1 = u := x.2

lemma is_root {u : Regular n} (x : Root u) : (gen u.1).IsRoot (value x) := by
  have h : (gen x.1.1.1.1).IsRoot (value x) := x.1.2
  rwa [first x] at h

lemma ext {u : Regular n} {x y : Root u} (h : value x = value y) : x = y :=
  Subtype.ext (Subtype.ext (Prod.ext ((first x).trans (first y).symm) h))

def root (u : Regular n) (z : ℂ) (h : (gen u.1).IsRoot z) : Root u :=
  ⟨⟨(u,z), h⟩, rfl⟩

def move {u v : Regular n} (p : Path u v) : Root u ≃ Root v :=
  Equiv.ofBijective ((Loops.covering 1).monodromy (.mk p))
    ((Loops.covering 1).monodromy_bijective _)

lemma endpoint {u v : Regular n} {p : Path u v} {x : Root u} (w : I → ℂ)
    (c : Continuous w) (s : w 0 = value x) (h : ∀ t, (gen (p t).1).IsRoot (w t)) :
    value (move p x) = w 1 := by
  let W : C(I, Loops.Total (1 : MvPolynomial (Fin n) ℂ)) :=
    ⟨fun t => ⟨(p t, w t), h t⟩, by fun_prop⟩
  have eq : W 0 = x.1 := Subtype.ext (Prod.ext (p.source.trans (first x).symm) s)
  have last := (Loops.covering 1).monodromy_eq_apply_one (γ := p) (e := x) (Γ := W) rfl eq
  exact congrArg (fun z => z.1.2) last

lemma move_same {u v : Regular n} {p q : Path u v} (h : p.Homotopic q) : move p = move q := by
  apply Equiv.ext
  intro x
  exact congrArg (fun e => (Loops.covering 1).monodromy e x) (Path.Homotopic.Quotient.eq.mpr h)

variable (B : Family U n)

def follow (p : Path a b) : Root (B a) ≃ Root (B b) := move (p.map B.continuous)

lemma follow_end {p : Path a b} {x : Root (B a)} (w : I → ℂ)
    (c : Continuous w) (s : w 0 = value x) (h : ∀ t, (gen (B (p t)).1).IsRoot (w t)) :
    value (follow B p x) = w 1 := endpoint (p := p.map B.continuous) w c s h

lemma follow_refl (a : U) : follow B (Path.refl a) = Equiv.refl _ := by
  apply Equiv.ext
  intro x
  exact ext (follow_end B (p := Path.refl a) (fun _ => value x) continuous_const rfl
    (fun _ => is_root x))

lemma follow_trans (p : Path a b) (q : Path b d) (x : Root (B a)) :
    follow B (p.trans q) x = follow B q (follow B p x) := by
  unfold follow
  rw [Path.map_trans]
  exact (Loops.covering 1).monodromy_trans_apply (.mk _) (.mk _) x

lemma follow_symm (p : Path a b) : follow B p.symm = (follow B p).symm := by
  have id : follow B (p.trans p.symm) = Equiv.refl _ := by
    refine Eq.trans ?_ (follow_refl B a)
    exact move_same ((show (p.trans p.symm).Homotopic (Path.refl a) from
      ⟨(Path.Homotopy.reflTransSymm p).symm⟩).map B)
  apply Equiv.ext
  intro y
  obtain ⟨x, rfl⟩ := (follow B p).surjective y
  rw [← follow_trans, id, Equiv.symm_apply_apply]
  rfl

/-- All permutations caused by loops at a, with right factor acting first. -/
def groupAt (a : U) : Subgroup (Equiv.Perm (Root (B a))) where
  carrier := {π | ∃ α : Path a a, follow B α = π}
  one_mem' := ⟨.refl _, follow_refl B a⟩
  mul_mem' := by
    rintro _ _ ⟨α,rfl⟩ ⟨β,rfl⟩
    exact ⟨β.trans α, Equiv.ext (follow_trans B β α)⟩
  inv_mem' := by
    rintro _ ⟨α,rfl⟩
    exact ⟨α.symm, follow_symm B α⟩

def act (α : Path a a) : groupAt B a := ⟨follow B α, α, rfl⟩

lemma act_refl (a : U) : act B (Path.refl a) = 1 := Subtype.ext (follow_refl B a)
lemma act_join (α β : Path a a) : act B (α.trans β) = act B β * act B α :=
  Subtype.ext (Equiv.ext (follow_trans B α β))
lemma act_rev (α : Path a a) : act B α.symm = (act B α)⁻¹ :=
  Subtype.ext (follow_symm B α)
lemma act_same {α β : Path a a} (h : α.Homotopic β) : act B α = act B β :=
  Subtype.ext (move_same (h.map B))

/-- Changing the base point conjugates the permutations. -/
def carry (p : Path a b) : groupAt B a →* groupAt B b :=
  (((follow B p).permCongrHom.toMonoidHom).comp (groupAt B a).subtype).codRestrict _
    (by
      rintro ⟨π, α, rfl⟩
      refine ⟨(p.symm.trans α).trans p, Equiv.ext fun x => ?_⟩
      rw [follow_trans, follow_trans, follow_symm]
      rfl)

lemma carry_injective (p : Path a b) : Function.Injective (carry B p) := by
  intro perm τ h
  exact Subtype.ext ((follow B p).permCongrHom.injective
    (congrArg (fun x : groupAt B b => x.val) h))

def TransitiveAt (a : U) : Prop :=
  ∀ x y : Root (B a), ∃ perm : groupAt B a, perm.val x = y

lemma transfer (p : Path a b) (h : TransitiveAt B a) : TransitiveAt B b := by
  intro x y
  obtain ⟨perm, eq⟩ := h ((follow B p).symm x) ((follow B p).symm y)
  exact ⟨carry B p perm, (congrArg (follow B p) eq).trans (Equiv.apply_symm_apply _ _)⟩

lemma transfer_bound (p : Path a b) {ℓ : ℕ}
    (h : Subgroup.derivedSeries (groupAt B b) ℓ = ⊥) :
    Subgroup.derivedSeries (groupAt B a) ℓ = ⊥ := by
  apply eq_bot_iff.mpr
  intro perm hperm
  have mem := Subgroup.map_derivedSeries_le_derivedSeries (carry B p) ℓ
    (Subgroup.mem_map.mpr ⟨perm, hperm, rfl⟩)
  rw [h, Subgroup.mem_bot] at mem
  exact (carry_injective B p) (mem.trans (map_one _).symm)

end Arche.Lessons.Astra.FldFormulas2.Motion
