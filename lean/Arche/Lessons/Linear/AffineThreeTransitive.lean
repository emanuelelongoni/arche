import Mathlib
import Arche.Lessons.Linear.AffineTwoTransitive

namespace Arche.Lessons.Linear.AffineThreeTransitive
open Arche.Lessons.Linear.AffineTwoTransitive

abbrev V (n : ℕ) := Fin n → ZMod 2
abbrev full (n : ℕ) := (⊤ : Subgroup (V n ≃ₗ[ZMod 2] V n))

def Triple {X : Type*} (x y z : X) := x ≠ y ∧ x ≠ z ∧ y ≠ z
def Quad {X : Type*} (x y z w : X) := Triple x y z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w

def Conclusion (n : ℕ) : Prop :=
  4 ≤ Fintype.card (V n) ∧
  (∀ x y z x' y' z' : V n, Triple x y z → Triple x' y' z' →
    ∃ f ∈ affineGroup (full n), f x = x' ∧ f y = y' ∧ f z = z') ∧
  (∀ f ∈ affineGroup (full n), ∀ x y z, f (x+y+z) = f x + f y + f z) ∧
  (3 ≤ n → ∃ x y z w x' y' z' w' : V n, Quad x y z w ∧ Quad x' y' z' w' ∧
    ¬ ∃ f ∈ affineGroup (full n), f x = x' ∧ f y = y' ∧ f z = z' ∧ f w = w')

variable {n : ℕ}

private lemma twice (v : V n) : v + v = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := rfl
  simpa [add_smul] using congrArg (fun c : ZMod 2 => c • v) h

-- independent (core): LinearIndependent.pair_iff spells out the coefficient test.
private lemma independent {u v : V n} (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v) :
    LinearIndependent (ZMod 2) ![u,v] := by
  have cases2 (c : ZMod 2) : c = 0 ∨ c = 1 := by
    have := c.val_lt
    have hc : c.val = 0 ∨ c.val = 1 := by omega
    rw [← ZMod.natCast_zmod_val c]
    rcases hc with h | h <;> simp [h]
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  rcases cases2 b with rfl | rfl <;> rcases cases2 a with rfl | rfl
  · exact ⟨rfl,rfl⟩
  · exact (hu (by simpa using hab)).elim
  · exact (hv (by simpa using hab)).elim
  · simp only [one_smul] at hab
    exact (hd (add_right_cancel (hab.trans (twice v).symm))).elim

-- linear-part: Module.Basis.span and Module.Basis.equiv identify the two planes.
-- Submodule.exists_linearEquiv_restrict_eq extends the identification to GL.
private lemma linearPart {u v u' v' : V n} (h : Triple 0 u v) (h' : Triple 0 u' v') :
    ∃ g : V n ≃ₗ[ZMod 2] V n, g u = u' ∧ g v = v' := by
  let a := independent h.1.symm h.2.1.symm h.2.2
  let b := independent h'.1.symm h'.2.1.symm h'.2.2
  let e := (Module.Basis.span a).equiv (Module.Basis.span b) (Equiv.refl _)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  have key (i : Fin 2) : g (![u,v] i) = ![u',v'] i := by
    have hi := hg (Module.Basis.span a i)
    simp only [e, Module.Basis.equiv_apply, Equiv.refl_apply] at hi
    simp only [Module.Basis.span_apply] at hi
    exact hi.symm
  exact ⟨g, key 0, key 1⟩

/-- Source: grp.linear.affine-three-transitive-over-f2.proof-point-stabiliser-on-the-remaining-points. -/
theorem pointStabiliser (hn : 2 ≤ n) : Conclusion n := by
  have size : 4 ≤ Fintype.card (V n) := by
    simp only [V, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (by norm_num : 0 < 2) hn
  -- assemble: throughZero_mem expands the composite into linear part plus translation.
  have diff {x y z : V n} (h : Triple x y z) : Triple 0 (y-x) (z-x) :=
    ⟨(sub_ne_zero.mpr h.1.symm).symm, (sub_ne_zero.mpr h.2.1.symm).symm,
      fun e => h.2.2 (sub_left_inj.mp e)⟩
  refine ⟨size, ?_, ?_⟩
  · intro x y z x' y' z' h h'
    obtain ⟨g, gy, gz⟩ := linearPart (diff h) (diff h')
    refine ⟨throughZero g x x', throughZero_mem (full n) (Subgroup.mem_top g) x x', ?_⟩
    simp [throughZero_apply, gy, gz]
  -- fourth-point: cancel two copies of the translation, then test the two quadruples.
  have identity : ∀ f ∈ affineGroup (full n), ∀ x y z, f (x+y+z) = f x + f y + f z := by
    intro f hf x y z
    obtain ⟨g, _, b, hb⟩ := (mem_affineGroup_iff _ _).mp hf
    simp only [hb, map_add]
    calc
      _ = g x + g y + g z + (b+b) + b := by rw [twice, add_zero]
      _ = _ := by abel
  refine ⟨identity, fun h3 => ?_⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  let u : V n := Pi.single i 1
  let v : V n := Pi.single j 1
  let w : V n := Pi.single k 1
  have ij : i ≠ j := by simp [i,j]
  have ik : i ≠ k := by simp [i,k]
  have jk : j ≠ k := by simp [j,k]
  have t : Triple 0 u v := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · simpa [u] using congrFun e i
    · simpa [v] using congrFun e j
    · simpa [u,v,ij] using congrFun e i
  have ne : u + v ≠ w := by
    intro e
    simpa [u,v,w,ik.symm,jk.symm] using congrFun e k
  refine ⟨0,u,v,u+v,0,u,v,w,⟨t,?_,?_,?_⟩,⟨t,?_,?_,?_⟩,?_⟩
  · intro e; simpa [u,v,ij] using congrFun e i
  · simpa using t.2.1.symm
  · simpa using t.1.symm
  · intro e; simpa [w] using congrFun e k
  · intro e; simpa [u,w,ik.symm] using congrFun e k
  · intro e; simpa [v,w,jk.symm] using congrFun e k
  · rintro ⟨f,hf,h0,hu,hv,hw⟩
    apply ne
    simpa [h0,hu,hv,hw] using (identity f hf 0 u v).symm

/-- Source: grp.linear.affine-three-transitive-over-f2. -/
theorem threeTransitive (hn : 2 ≤ n) : Conclusion n := pointStabiliser hn

def Obstruction {F X : Type*} [Field F] [AddCommGroup X] [Module F X]
    (c : F) (v w : X) : Prop :=
  Triple 0 v (c • v) ∧ Triple 0 v w ∧
  ¬ ∃ f ∈ affineGroup (⊤ : Subgroup (X ≃ₗ[F] X)), f 0 = 0 ∧ f v = v ∧ f (c • v) = w

private lemma obstruction {F X : Type*} [Field F] [AddCommGroup X] [Module F X]
    {c : F} {v w : X} (hc : c ≠ 0) (hc' : c ≠ 1) (hv : v ≠ 0)
    (hw : w ∉ ({0,v,c • v} : Set X)) : Obstruction c v w := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  refine ⟨⟨hv.symm,(smul_ne_zero hc hv).symm,?_⟩,⟨hv.symm,Ne.symm hw.1,Ne.symm hw.2.1⟩,?_⟩
  · intro he
    exact hc' (smul_left_injective F hv (he.symm.trans (one_smul F v).symm))
  · rintro ⟨f,hf,h0,hv',hw'⟩
    obtain ⟨g,_,hg⟩ := (stabiliserOfZero _ _).mp ⟨hf,h0⟩
    apply hw.2.2
    rw [← hw', hg, map_smul, ← hg v, hv']

/-- Source: grp.linear.false-affine-three-transitive.witness. -/
theorem tripleWitness :
    (∀ {F X : Type*} [Field F] [AddCommGroup X] [Module F X]
    {c : F} {v w : X}, c ≠ 0 → c ≠ 1 → v ≠ 0 →
      w ∉ ({0,v,c • v} : Set X) → Obstruction c v w) ∧
    (∀ (K : Type*) [Field K] [Fintype K], Fintype.card K = 4 → ∃ ω : K, Obstruction ω (1 : K) (ω + 1)) := by
  classical
  constructor
  · intros; apply obstruction <;> assumption
  intro K _ _ hK
  have lt : ({0,1} : Finset K).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, hK]
    exact lt_of_le_of_lt Finset.card_le_two (by norm_num)
  obtain ⟨ω,_,hω⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp at hω
  -- FiniteField.cast_card_eq_zero and the absence of nilpotents give 1 + 1 = 0.
  have h4 := FiniteField.cast_card_eq_zero K
  rw [hK] at h4
  have h2 : (1 : K) + 1 = 0 := by
    apply mul_self_eq_zero.mp
    norm_num at h4 ⊢
    convert h4 using 1
  refine ⟨ω, obstruction hω.1 hω.2 one_ne_zero ?_⟩
  have h : ω + 1 ≠ 0 := fun e => hω.2 (add_right_cancel (e.trans h2.symm))
  simp [h,hω.1]

end Arche.Lessons.Linear.AffineThreeTransitive
