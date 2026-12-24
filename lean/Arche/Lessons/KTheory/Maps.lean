import Arche.Lessons.KTheory.Ring
import Arche.Lessons.VectorBundles.Homotopy

/-! `top.bundles.k-maps.proof`: pullbacks and the dimension at a point on `K(X)`. -/

namespace Arche.Lessons.KTheory.Maps

open Set Topology
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Shared Tensor Arche.Lessons.KTheory.Ring

universe u v w

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] {Z : Type w}
  [TopologicalSpace Z]

noncomputable section

/-! ### Step 1: pullbacks -/

/-- `h^*(E ⊕ F) ≅ h^*E ⊕ h^*F`, by the identity of the fibres. -/
def pullSum (E F : Bun X) (h : C(Y, X)) : Iso ((E.sum F).pull h) ((E.pull h).sum (F.pull h)) where
  lin y := LinearEquiv.refl ℂ (E.Fib (h y) × F.Fib (h y))
  cont := by
    have hb := ((E.sum F).pull h).cont_base
    have ht := sum_continuous_iff.1 (continuous_pull_total (E.sum F) h)
    exact sum_continuous_iff.2 ⟨pull_continuous_iff.2 ⟨hb, ht.1⟩, pull_continuous_iff.2 ⟨hb, ht.2⟩⟩
  cont_symm := by
    have ht := sum_continuous_iff (E := E.pull h) (F := F.pull h).1 continuous_id
    exact pull_continuous_iff.2 ⟨((E.pull h).sum (F.pull h)).cont_base, sum_continuous_iff.2
      ⟨(pull_continuous_iff.1 ht.1).2, (pull_continuous_iff.1 ht.2).2⟩⟩

/-- `top.bundles.k-maps`: the homomorphism of rings `h^* : K(X) → K(Y)`. -/
def pullHom (h : C(Y, X)) : KRing X →+* KRing Y :=
  liftRing (fun E => cls (E.pull h)) (fun _ _ e => cls_isom (e.pull h))
    (fun E F => (cls_isom ⟨pullSum E F h⟩).trans (cls_sum _ _))
    (fun E F => (cls_isom ⟨pullTensor E F h⟩).trans (cls_tensor _ _))
    ((cls_isom ⟨pullTrivial h 1⟩).trans cls_one)

@[simp] lemma pullHom_cls (h : C(Y, X)) (E : Bun X) : pullHom h (cls E) = cls (E.pull h) :=
  liftRing_cls _ _ _ _ _ E

lemma pullHom_id : pullHom (ContinuousMap.id X) = RingHom.id (KRing X) :=
  ringHom_ext fun E => (pullHom_cls _ E).trans (cls_isom ⟨pullId E⟩)

lemma pullHom_comp (h : C(Y, X)) (g : C(Z, Y)) :
    pullHom (h.comp g) = (pullHom g).comp (pullHom h) :=
  ringHom_ext fun E => by
    rw [RingHom.comp_apply, pullHom_cls, pullHom_cls, pullHom_cls]
    exact cls_isom ⟨pullComp E h g⟩

lemma pullHom_homotopic [CompactSpace Y] [T2Space Y] {h h' : C(Y, X)} (H : h.Homotopic h') :
    pullHom h = pullHom h' :=
  ringHom_ext fun E => by
    rw [pullHom_cls, pullHom_cls]
    exact cls_isom (VectorBundles.Homotopy.homotopic H E)

/-- If `g` is a homotopy inverse of `h`, then `g^*` is the inverse of `h^*`. -/
def pullEquiv [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] (h : C(Y, X)) (g : C(X, Y))
    (hg : (h.comp g).Homotopic (.id X)) (gh : (g.comp h).Homotopic (.id Y)) :
    KRing X ≃+* KRing Y :=
  RingEquiv.ofRingHom (pullHom h) (pullHom g)
    (by rw [← pullHom_comp, pullHom_homotopic gh, pullHom_id])
    (by rw [← pullHom_comp, pullHom_homotopic hg, pullHom_id])

/-! ### Step 3: the dimension at a point -/

/-- `top.bundles.k-maps`: the homomorphism of rings `dim_{x₀} : K(X) → ℤ`. -/
def rankAt (x₀ : X) : KRing X →+* ℤ :=
  liftRing (fun E => (Module.finrank ℂ (E.Fib x₀) : ℤ))
    (fun _ _ ⟨f⟩ => congrArg Nat.cast (f.lin x₀).finrank_eq)
    (fun E F => by
      change ((Module.finrank ℂ (E.Fib x₀ × F.Fib x₀) : ℕ) : ℤ) = _
      rw [Module.finrank_prod, Nat.cast_add])
    (fun E F => by
      change ((Module.finrank ℂ (TensorProduct ℂ (E.Fib x₀) (F.Fib x₀)) : ℕ) : ℤ) = _
      rw [Module.finrank_tensorProduct, Nat.cast_mul])
    (congrArg Nat.cast (trivial_hasRank (K := ℂ) (X := X) 1 x₀))

@[simp] lemma rankAt_cls (x₀ : X) (E : Bun X) :
    rankAt x₀ (cls E) = Module.finrank ℂ (E.Fib x₀) := liftRing_cls _ _ _ _ _ E

/-- The reduced group, the kernel of `dim_{x₀}`. -/
def reduced (x₀ : X) : Ideal (KRing X) := RingHom.ker (rankAt x₀)

lemma mem_reduced {x₀ : X} {ξ : KRing X} : ξ ∈ reduced x₀ ↔ rankAt x₀ ξ = 0 := RingHom.mem_ker

/-- `η = n [1] + ξ` with exactly one `n` and one `ξ` in the kernel. -/
theorem existsUnique_split (x₀ : X) (η : KRing X) :
    ∃! p : ℤ × KRing X, p.2 ∈ reduced x₀ ∧ η = p.1 • cls (triv X 1) + p.2 := by
  have h1 : ∀ n : ℤ, rankAt x₀ (n • cls (triv X 1)) = n := fun n => by
    rw [cls_one, map_zsmul, map_one, smul_eq_mul, mul_one]
  refine ⟨(rankAt x₀ η, η - rankAt x₀ η • cls (triv X 1)), ⟨?_, (add_sub_cancel _ _).symm⟩, ?_⟩
  · rw [mem_reduced, map_sub, h1, sub_self]
  · rintro ⟨n, ξ⟩ ⟨hξ, h⟩
    dsimp only at hξ h
    have hn : n = rankAt x₀ η := by rw [h, map_add, h1, mem_reduced.1 hξ, add_zero]
    rw [← hn]
    exact Prod.ext rfl (eq_sub_of_add_eq' h.symm)

/-- Every element of the kernel is `[E] - [n]` with `n = dim E_{x₀}`. -/
theorem exists_reduced [CompactSpace X] [T2Space X] {x₀ : X} {ξ : KRing X} (h : ξ ∈ reduced x₀) :
    ∃ E : Bun X, ξ = cls E - cls (triv X (Module.finrank ℂ (E.Fib x₀))) := by
  obtain ⟨E, n, rfl⟩ := exists_sub_triv ξ
  rw [mem_reduced, map_sub, rankAt_cls, rankAt_cls, sub_eq_zero, Nat.cast_inj,
    trivial_hasRank (K := ℂ) n x₀] at h
  exact ⟨E, by rw [h]⟩

/-- `dim_{y₀} ∘ h^* = dim_{x₀}`. -/
lemma rankAt_comp_pullHom (h : C(Y, X)) (y₀ : Y) :
    (rankAt y₀).comp (pullHom h) = rankAt (h y₀) :=
  ringHom_ext fun E => by rw [RingHom.comp_apply, pullHom_cls, rankAt_cls, rankAt_cls]; rfl

lemma pullHom_mem_reduced (h : C(Y, X)) {y₀ : Y} {ξ : KRing X} (hξ : ξ ∈ reduced (h y₀)) :
    pullHom h ξ ∈ reduced y₀ := by
  rw [mem_reduced] at *
  rw [← hξ, ← rankAt_comp_pullHom h y₀, RingHom.comp_apply]

/-! ### Step 2: contractible spaces -/

/-- `n ↦ n [1]` is bijective over a space whose identity is homotopic to a constant map. -/
theorem bijective_of_contraction [CompactSpace X] [T2Space X] {y₀ : X}
    (h : (ContinuousMap.id X).Homotopic (ContinuousMap.const X y₀)) :
    Function.Bijective fun n : ℤ => n • cls (triv X 1) := by
  constructor
  · intro m n hmn
    have := congrArg (rankAt y₀) hmn
    simpa only [cls_one, map_zsmul, map_one, smul_eq_mul, mul_one] using this
  · intro ξ
    obtain ⟨E, n, rfl⟩ := exists_sub_triv ξ
    obtain ⟨m, hm⟩ := VectorBundles.Homotopy.isTrivial_of_contraction h E
    refine ⟨(m : ℤ) - n, ?_⟩
    change ((m : ℤ) - n) • cls (triv X 1) = _
    rw [cls_one, cls_isom hm, cls_triv, cls_triv]
    simp

/-- `top.bundles.k-maps.proof`: parts (a), (b) and (c). -/
theorem kMaps (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ((∀ (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y],
        (∀ h : C(Y, X), (∀ E : Bun X, pullHom h (cls E) = cls (E.pull h)) ∧
          ∀ α : KRing X →+* KRing Y, (∀ E : Bun X, α (cls E) = cls (E.pull h)) →
            α = pullHom h) ∧
        (∀ (Z : Type w) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (h : C(Y, X))
          (g : C(Z, Y)), pullHom (h.comp g) = (pullHom g).comp (pullHom h)) ∧
        (∀ h h' : C(Y, X), h.Homotopic h' → pullHom h = pullHom h') ∧
        ∀ (h : C(Y, X)) (g : C(X, Y)), (h.comp g).Homotopic (.id X) →
          (g.comp h).Homotopic (.id Y) → Function.Bijective (pullHom h)) ∧
      pullHom (.id X) = RingHom.id (KRing X)) ∧
    ((∀ x₀ : X, (ContinuousMap.id X).Homotopic (ContinuousMap.const X x₀) →
        ∃ e : ℤ ≃+* KRing X, ∀ n : ℤ, e n = n • cls (triv X 1)) ∧
      (Nonempty X → Subsingleton X → ∃ e : ℤ ≃+* KRing X, ∀ n : ℤ, e n = n • cls (triv X 1))) ∧
    ∀ x₀ : X, (∀ E : Bun X, rankAt x₀ (cls E) = Module.finrank ℂ (E.Fib x₀)) ∧
      (∀ ξ, ξ ∈ reduced x₀ ↔ rankAt x₀ ξ = 0) ∧
      (∀ η : KRing X, ∃! p : ℤ × KRing X, p.2 ∈ reduced x₀ ∧ η = p.1 • cls (triv X 1) + p.2) ∧
      (∀ ξ ∈ reduced x₀, ∃ E : Bun X, ξ = cls E - cls (triv X (Module.finrank ℂ (E.Fib x₀)))) ∧
      ∀ (Y : Type v) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (h : C(Y, X)) (y₀ : Y),
        h y₀ = x₀ → ∀ ξ ∈ reduced x₀, pullHom h ξ ∈ reduced y₀ := by
  have hb : ∀ x₀ : X, (ContinuousMap.id X).Homotopic (ContinuousMap.const X x₀) →
      ∃ e : ℤ ≃+* KRing X, ∀ n : ℤ, e n = n • cls (triv X 1) := fun x₀ h => by
    have h1 : ⇑(Int.castRingHom (KRing X)) = fun n : ℤ => n • cls (triv X 1) :=
      funext fun n => by rw [cls_one, zsmul_one]; rfl
    exact ⟨RingEquiv.ofBijective (Int.castRingHom (KRing X))
      (h1 ▸ bijective_of_contraction h), congrFun h1⟩
  refine ⟨⟨fun Y _ _ _ => ⟨fun h => ⟨pullHom_cls h, fun α hα => ringHom_ext fun E => ?_⟩,
    fun Z _ _ _ => pullHom_comp, fun _ _ => pullHom_homotopic,
    fun h g hg gh => (pullEquiv h g hg gh).bijective⟩, pullHom_id⟩, ⟨hb, fun ⟨x⟩ _ => hb x ?_⟩,
    fun x₀ => ⟨rankAt_cls x₀, fun _ => mem_reduced, existsUnique_split x₀,
      fun _ => exists_reduced, ?_⟩⟩
  · rw [hα, pullHom_cls]
  · rw [show ContinuousMap.id X = ContinuousMap.const X x from
      ContinuousMap.ext fun y => Subsingleton.elim y x]
  · rintro Y _ _ _ h y₀ rfl ξ hξ
    exact pullHom_mem_reduced h hξ

end

end Arche.Lessons.KTheory.Maps
