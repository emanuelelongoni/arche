import Mathlib
namespace Arche.Lessons.Trees.TwoGenerators
open Monoid.Coprod Function
noncomputable section
abbrev W := FreeGroup ℕ
abbrev D := FreeGroup Bool
abbrev P := ℤ × W
def shift : Equiv.Perm P where
  toFun p := (p.1+1,p.2)
  invFun p := (p.1-1,p.2)
  left_inv p := by simp
  right_inv p := by simp
def mark : Equiv.Perm P where
  toFun p := (p.1,FreeGroup.of p.1.toNat * p.2)
  invFun p := (p.1,(FreeGroup.of p.1.toNat)⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp
def c {H : Type*} [Group H] (x y : H) (i : ℕ) := (x^i)⁻¹*y*x^i

lemma readLetter (i : ℕ) (w : W) : c shift mark i (0,w) = (0,FreeGroup.of i*w) := by
  have move (v : W) : (shift ^ i) (0,v) = ((i : ℤ),v) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply,ih]; simp [shift]
  unfold c
  rw [Equiv.Perm.mul_apply,move,Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_eq]
  simp [move,mark]

-- The cited conjugates lemma, witnessed by permutations of indexed copies of W.
lemma free (b : Bool) : Injective (FreeGroup.lift
    (c (FreeGroup.of b) (FreeGroup.of (!b)))) := by
  let ρ := FreeGroup.lift (fun j : Bool => if j = b then shift else mark)
  let f := FreeGroup.lift (c (FreeGroup.of b) (FreeGroup.of (!b)))
  have read (u v : W) : ρ (f u) (0,v) = (0,u*v) := by
    induction u using FreeGroup.induction_on generalizing v with
    | one => simp
    | of i =>
      have ne : (!b) ≠ b := by cases b <;> decide
      simpa [f,ρ,c,ne] using readLetter i v
    | mul x y hx hy => simp [hy,hx,mul_assoc]
    | inv_of i =>
      have ne : (!b) ≠ b := by cases b <;> decide
      rw [map_inv,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_eq]
      simpa [f,ρ,c,ne] using (readLetter i ((FreeGroup.of i)⁻¹*v)).symm
  intro u v h
  have e := congrArg (fun z => ρ z (0,1)) h
  change ρ (f u) (0,1) = ρ (f v) (0,1) at e
  simpa [read] using e

universe u
variable {G : Type u} [Group G]
abbrev F (G : Type u) [Group G] := Monoid.Coprod G D
def x : F G := inr (FreeGroup.of false)
def y : F G := inr (FreeGroup.of true)
def tag (g : ℕ → G) : ℕ → G
  | 0 => 1
  | i+1 => g i
def basis (g : ℕ → G) (b : Bool) (i : ℕ) : F G :=
  if b then inl (tag g i) * c y x i else c x y i
lemma independent (g : ℕ → G) (b : Bool) : Injective (FreeGroup.lift (basis g b)) := by
  let π : F G →* D := Monoid.Coprod.lift 1 (MonoidHom.id _)
  have he : π.comp (FreeGroup.lift (basis g b)) =
      FreeGroup.lift (c (FreeGroup.of b) (FreeGroup.of (!b))) := by
    apply FreeGroup.ext_hom
    intro i
    cases b <;> simp [π,basis,c,x,y]
  apply Injective.of_comp (f := π)
  exact (show Injective (π.comp (FreeGroup.lift (basis g b))) by rw [he]; exact free b)

/-- grp.trees.two-generators.proof. Embed the enumerated group and recover it from t and y. -/
theorem embed (G : Type u) [Group G] [Countable G] :
    ∃ (H : Type u) (_ : Group H) (j : G →* H) (s r : H),
      Injective j ∧ Subgroup.closure ({s,r} : Set H) = ⊤ := by
  obtain ⟨g,hg⟩ := exists_surjective_nat G
  let φ := (MonoidHom.ofInjective (independent g false)).symm.trans
    (MonoidHom.ofInjective (independent g true))
  let E := HNNExtension (F G) _ _ φ
  let j : F G →* E := HNNExtension.of
  let t : E := HNNExtension.t
  let S := Subgroup.closure ({t,j y} : Set E)
  have ht : t ∈ S := Subgroup.subset_closure (by simp)
  have hy : j y ∈ S := Subgroup.subset_closure (by simp)
  have step (i : ℕ) : j (basis g true i) = t * j (basis g false i) * t⁻¹ := by
    have e := HNNExtension.equiv_eq_conj (φ := φ)
      (MonoidHom.ofInjective (independent g false) (FreeGroup.of i))
    simpa only [φ,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,MonoidHom.ofInjective_apply,
      FreeGroup.lift_apply_of] using e
  have hx : j x ∈ S := by
    have e : j x = t*j y*t⁻¹ := by simpa [basis,tag,c] using step 0
    rw [e]; exact S.mul_mem (S.mul_mem ht hy) (S.inv_mem ht)
  have hc {a b : F G} (ha : j a ∈ S) (hb : j b ∈ S) (i : ℕ) : j (c a b i) ∈ S := by
    simp only [c,map_mul,map_inv,map_pow]
    exact S.mul_mem (S.mul_mem (S.inv_mem (S.pow_mem ha i)) hb) (S.pow_mem ha i)
  have incl (a : G) : j (inl a) ∈ S := by
    obtain ⟨i,rfl⟩ := hg a
    have e : j (inl (g i)) * j (c y x (i+1)) = t*j (c x y (i+1))*t⁻¹ := by
      simpa [basis,tag] using step (i+1)
    exact (S.mul_mem_cancel_right (hc hy hx (i+1))).mp
      (e.symm ▸ S.mul_mem (S.mul_mem ht (hc hx hy _)) (S.inv_mem ht))
  refine ⟨E,inferInstance,j.comp inl,t,j y,(HNNExtension.of_injective φ).comp inl_injective,
    top_unique ?_⟩
  intro z hz
  clear hz
  change z ∈ S
  induction z using HNNExtension.induction_on with
  | t => exact ht
  | mul _ _ h k => exact S.mul_mem h k
  | inv _ h => exact S.inv_mem h
  | of a =>
    change j a ∈ S
    induction a using Monoid.Coprod.induction_on with
    | inl a => exact incl a
    | mul a b h k => rw [map_mul]; exact S.mul_mem h k
    | inr a =>
      induction a using FreeGroup.induction_on with
      | one => simp
      | of i => cases i; exact hx; exact hy
      | inv_of i => rw [map_inv,map_inv]; apply S.inv_mem; cases i; exact hx; exact hy
      | mul _ _ h k => rw [map_mul,map_mul]; exact S.mul_mem h k
end
end Arche.Lessons.Trees.TwoGenerators
