import Mathlib
namespace Arche.Lessons.Trees.BaumslagSolitar
open PresentedGroup
noncomputable section
def rel {G : Type*} [Group G] (x y : G) := y * x^2 * y⁻¹ * (x^3)⁻¹
def R := ({rel (FreeGroup.of false) (FreeGroup.of true)} : Set (FreeGroup Bool))
abbrev BS := PresentedGroup R
def a : BS := of false
def t : BS := of true

lemma relation : t * a^2 * t⁻¹ = a^3 := by
  have h := one_of_mem (rels := R) (Set.mem_singleton (rel (FreeGroup.of false) (FreeGroup.of true)))
  simpa [rel, a, t, PresentedGroup.of, mul_inv_eq_one] using h

lemma extend {G : Type*} [Group G] (x y : G) (h : y * x^2 * y⁻¹ = x^3) :
    ∃ f : BS →* G, f a = x ∧ f t = y := by
  let v : Bool → G := fun b => if b then y else x
  have hr : ∀ r ∈ R, FreeGroup.lift v r = 1 := by
    rintro r (rfl : r = _)
    simp [rel, v, h]
  exact ⟨toGroup hr, toGroup.of hr, toGroup.of hr⟩

lemma onto : ∃ f : BS →* BS, f t = t ∧ f a = a^2 ∧ Function.Surjective f := by
  have h : t * (a^2)^2 * t⁻¹ = (a^2)^3 := by
    calc
      _ = (t * a^2 * t⁻¹)^2 := by simp only [pow_two]; group
      _ = _ := by rw [relation]; group
  obtain ⟨f,ha,ht⟩ := extend _ _ h
  refine ⟨f, ht, ha, MonoidHom.range_eq_top.mp ?_⟩
  have h₂ : a^2 ∈ f.range := ⟨a, ha⟩
  have ht' : t ∈ f.range := ⟨t, ht⟩
  have h₃ : a^3 ∈ f.range := relation ▸ f.range.mul_mem
    (f.range.mul_mem ht' h₂) (f.range.inv_mem ht')
  have h₁ : a ∈ f.range := by
    convert f.range.mul_mem h₃ (f.range.inv_mem h₂) using 1
    group
  apply top_unique
  rw [← closure_range_of R, Subgroup.closure_le]
  rintro _ ⟨b,rfl⟩
  cases b
  · exact h₁
  · exact ht'

abbrev Z := Multiplicative ℤ
def z : Z := Multiplicative.ofAdd 1
def scale (k : ℤ) : Z →* Z where
  toFun n := Multiplicative.ofAdd (k * n.toAdd)
  map_one' := show k * (0 : ℤ) = 0 by simp
  map_mul' x y := show k * (x.toAdd + y.toAdd) = _ by exact mul_add _ _ _

lemma inj (k : ℤ) (hk : k ≠ 0) : Function.Injective (scale k) :=
  fun _ _ h => Multiplicative.toAdd.injective (mul_left_cancel₀ hk (congrArg Multiplicative.toAdd h))

def iso := (MonoidHom.ofInjective (inj 2 (by decide))).symm.trans
  (MonoidHom.ofInjective (inj 3 (by decide)))
abbrev E := HNNExtension Z (scale 2).range (scale 3).range iso
def x : E := HNNExtension.of z
def y : E := HNNExtension.t
lemma hnnRel : y * x^2 * y⁻¹ = x^3 := by
  have h := HNNExtension.equiv_eq_conj (φ := iso) (MonoidHom.ofInjective (inj 2 (by decide)) z)
  simp only [iso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MonoidHom.ofInjective_apply] at h
  unfold x y
  rw [← map_pow, ← map_pow]
  exact h.symm

def word {G : Type*} [Group G] (u v : G) := v*u*v⁻¹*u*v*u⁻¹*v⁻¹*u⁻¹
lemma reduced : word x y ≠ 1 := by
  have out (k : ℤ) (hk : k = 2 ∨ k = 3) (u : Z) (hu : u = z ∨ u = z⁻¹) :
      u ∉ (scale k).range := by
    rintro ⟨n,h⟩
    have e : k * n.toAdd = u.toAdd := congrArg Multiplicative.toAdd h
    rcases hk with rfl|rfl <;> rcases hu with rfl|rfl <;> norm_num [z] at e <;> omega
  let w : HNNExtension.NormalWord.ReducedWord Z (scale 2).range (scale 3).range :=
    ⟨1, [(1,z),(-1,z),(1,z⁻¹),(-1,z⁻¹)], by
      simp [List.isChain_cons_cons, out 2 (Or.inl rfl) z (Or.inl rfl),
        out 3 (Or.inr rfl) z (Or.inl rfl), out 2 (Or.inl rfl) z⁻¹ (Or.inr rfl)]⟩
  intro h
  have e : w.prod iso = 1 := by
    simpa [w, HNNExtension.NormalWord.ReducedWord.prod, word, x, y, mul_assoc] using h
  have := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range iso w
    (e.symm ▸ HNNExtension.of.range.one_mem)
  contradiction

/-- grp.trees.baumslag-solitar.proof. The surjection kills a reduced commutator. -/
theorem nonHopfian : ∃ f : BS →* BS, f t = t ∧ f a = a^2 ∧
    Function.Surjective f ∧ ¬ Function.Injective f := by
  obtain ⟨f,ht,ha,hs⟩ := onto
  refine ⟨f,ht,ha,hs,fun hi => ?_⟩
  obtain ⟨p,hx,hy⟩ := extend x y hnnRel
  have hw : f (word a t) = f 1 := by
    simp only [word,map_mul,map_inv,map_one,ht,ha]
    calc
      _ = (t*a^2*t⁻¹)*a^2*(t*a^2*t⁻¹)⁻¹*(a^2)⁻¹ := by group
      _ = 1 := by rw [relation]; group
  exact reduced (by simpa [word,hx,hy] using congrArg p (hi hw))
end
end Arche.Lessons.Trees.BaumslagSolitar
