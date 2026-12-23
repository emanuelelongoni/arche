import Mathlib
import Arche.Lessons.Simplicial.Chains

import Arche.Lessons.Simplicial.Boundary
noncomputable section
namespace Arche.Lessons.Simplicial.Euler
open Arche.Lessons.Simplicial.Chains
variable {V W : Type} {R : Type} [Field R]
open LinearMap Module Arche.Lessons.Simplicial.Boundary

section splitting
variable {A M N : Type} [AddCommGroup A] [Module R A] [FiniteDimensional R A]
  [AddCommGroup M] [Module R M] [FiniteDimensional R M]
  [AddCommGroup N] [Module R N] [FiniteDimensional R N]

lemma splitTrace (i : A →ₗ[R] M) (p : M →ₗ[R] N)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (ex : ∀ x, p x = 0 ↔ ∃ y, i y = x)
    (u : A →ₗ[R] A) (v : M →ₗ[R] M) (w : N →ₗ[R] N)
    (h : ∀ a, v (i a) = i (u a)) (g : ∀ x, p (v x) = w (p x)) :
    trace R M v = trace R A u + trace R N w ∧
    finrank R M = finrank R A + finrank R N := by
  obtain ⟨l,hl⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  have li (a) : l (i a) = a := DFunLike.congr_fun hl a
  have ps (b) : p (s b) = b := DFunLike.congr_fun hs b
  let r := l.comp (LinearMap.id - s.comp p)
  have proj (x) : i (r x) = x - s (p x) := by
    obtain ⟨a,ha⟩ := (ex (x - s (p x))).mp (by rw [map_sub,ps,sub_self])
    change i (l (x - s (p x))) = _
    rw [← ha,li]
  have ri (a) : r (i a) = a := by
    apply hi
    rw [proj,(ex _).mpr ⟨a,rfl⟩,map_zero,sub_zero]
  constructor
  · have short : v = (v.comp i).comp r + (v.comp s).comp p := by
      apply LinearMap.ext
      intro x
      simp [proj]
    have hu : r.comp (v.comp i) = u := by ext a; simp [h,ri]
    have hw : p.comp (v.comp s) = w := by ext b; simp [g,ps]
    rw [short,map_add,trace_comp_comm' r (v.comp i),trace_comp_comm' p (v.comp s),hu,hw]
  · have he : ker p = range i := by ext x; exact ex x
    have hr := p.finrank_range_add_finrank_ker
    rw [he,finrank_range_of_inj hi,range_eq_top.mpr hp,finrank_top] at hr
    exact hr.symm.trans (Nat.add_comm _ _)
end splitting

variable [LinearOrder V] [Finite V] {K : Chains.Complex V} {f : V → V}
variable (R) (hf : IsMap K K f) (k : ℕ)

local instance finiteE : Module.Finite R (E R V) := Module.Finite.of_basis (basis R)

include hf
def onC : C R K k →ₗ[R] C R K k :=
  (push R f).toLinearMap.restrict fun _ hx => preserves R hf hx

def onB : B R K false k →ₗ[R] B R K false k :=
  (push R f).toLinearMap.restrict fun _ hx => by
    obtain ⟨x,hx,rfl⟩ := hx
    exact ⟨_,preserves R hf hx,commute R f false hx⟩

def onZ : Z R K false k →ₗ[R] Z R K false k :=
  (push R f).toLinearMap.restrict fun _ hx =>
    ⟨preserves R hf hx.1,mem_ker.mpr ((commute R f false hx.1).trans
      (by rw [mem_ker.mp hx.2,map_zero]))⟩

def incB : B R K false k →ₗ[R] Z R K false k :=
  (B R K false k).subtype.codRestrict _ fun x => by
    obtain ⟨y,hy,he⟩ := x.property
    change x.val ∈ Z R K false k
    rw [← he]
    refine ⟨?_,mem_ker.mpr (by simpa using square R false hy)⟩
    unfold diff
    split
    · exact d_mem R hy
    · simp

def ontoB : C R K (k+1) →ₗ[R] B R K false k :=
  ((diff R false (k+1)).comp (C R K (k+1)).subtype).codRestrict _
    fun x => ⟨_,x.property,rfl⟩

lemma degree :
    trace R _ (onC R hf (k+1)) =
      trace R _ (onB R hf (k+1)) + trace R _ (induced R hf false (k+1)) +
      trace R _ (onB R hf k) ∧
    finrank R (C R K (k+1)) = finrank R (B R K false (k+1)) +
      finrank R (H R K false (k+1)) + finrank R (B R K false k) := by
  let j := k+1
  let i : Z R K false j →ₗ[R] C R K j :=
    (Z R K false j).subtype.codRestrict _ fun x => x.property.1
  have a := splitTrace i (ontoB R (K := K) k)
    (fun _ _ h => Subtype.ext (congrArg (fun x : C R K j => x.val) h))
    (by
      intro y
      obtain ⟨x,hx,e⟩ := y.property
      exact ⟨⟨x,hx⟩,Subtype.ext e⟩)
    (by
      intro x
      constructor
      · intro h
        exact ⟨⟨x.val,x.property,mem_ker.mpr (congrArg Subtype.val h)⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        exact Subtype.ext (mem_ker.mp y.property.2))
    (onZ R hf j) (onC R hf j) (onB R hf k)
    (fun _ => rfl) (fun x => Subtype.ext (commute R f false x.property))
  let P := (B R K false j).comap (Z R K false j).subtype
  have b := splitTrace (incB R (K := K) j) P.mkQ
    (fun _ _ h => Subtype.ext (congrArg (fun x : Z R K false j => x.val) h)) P.mkQ_surjective
    (by
      intro x
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      constructor
      · exact fun h => ⟨⟨_,h⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        exact y.property)
    (onB R hf j) (onZ R hf j) (induced R hf false j)
    (fun _ => rfl) (fun _ => rfl)
  exact ⟨a.1.trans (congrArg (· + _) b.1),a.2.trans (congrArg (· + _) b.2)⟩

omit hf
def alt {D : Type} [CommRing D] (n : ℕ) (a : ℕ → D) :=
  ∑ i ∈ Finset.range n, (-1 : D)^i * a i

lemma cancel {D : Type} [CommRing D] (n : ℕ) (c h b : ℕ → D)
    (step : ∀ i, c i = b (i+1) + h i + b i) (lo : b 0 = 0) (hi : b n = 0) :
    alt n c = alt n h := by
  have aux (m : ℕ) : alt m c = alt m h - (-1)^m * b m := by
    induction m with
    | zero => simp [alt,lo]
    | succ i ih =>
      unfold alt at *
      rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,step i,pow_succ]
      ring
  rw [aux,hi,mul_zero,sub_zero]

lemma ends (j : ℕ) (hj : j = 0 ∨ Nat.card V ≤ j) :
    Subsingleton (B R K false j) := by
  suffices ∀ x : B R K false j, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨y,hy,e⟩ := x.property
  apply Subtype.ext
  rw [← e]
  rcases hj with rfl|hj
  · simp [diff]
  · have empty : IsEmpty (Face K (j+1)) := by
      refine ⟨fun t => ?_⟩
      have hh := Nat.card_le_card_of_injective (fun a : ↥t.val => (a.val : V))
        Subtype.val_injective
      rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hh
      have ht := t.property.2
      omega
    rw [← span_faces] at hy
    rw [Set.range_eq_empty,Submodule.span_empty] at hy
    have he : y = 0 := hy
    rw [he,map_zero]; rfl

variable (K) in
/-- top.simplicial.euler.proof, integer Euler characteristic in every characteristic. -/
theorem dimensions :
    alt (Nat.card V) (fun n => (Nat.card (Face K (n+1)) : ℤ)) =
    alt (Nat.card V) (fun n => (finrank R (H R K false (n+1)) : ℤ)) := by
  have idmap : IsMap K K _root_.id := by intro s hs; simpa using hs
  apply cancel _ _ _ (fun i => (finrank R (B R K false i) : ℤ))
  · intro i
    have e := (degree R idmap i).2
    let := Fintype.ofFinite (Face K (i+1))
    rw [finrank_eq_card_basis (faceBasis R K (i+1))] at e
    rw [Nat.card_eq_fintype_card,e]
    push_cast
    rfl
  · let := ends R (K := K) 0 (.inl rfl)
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  · let := ends R (K := K) _ (.inr le_rfl)
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

include hf
/-- top.simplicial.euler.proof, alternating trace on chains and homology. -/
theorem traces :
    alt (Nat.card V) (fun n => trace R _ (onC R hf (n+1))) =
    alt (Nat.card V) (fun n => trace R _ (induced R hf false (n+1))) := by
  have z (i : ℕ) (hi : i = 0 ∨ Nat.card V ≤ i) : trace R _ (onB R hf i) = 0 := by
    let := ends R (K := K) i hi
    rw [show onB R hf i = 0 from Subsingleton.elim _ _,map_zero]
  exact cancel _ _ _ (fun i => trace R _ (onB R hf i)) (fun i => (degree R hf i).1)
    (z _ (.inl rfl)) (z _ (.inr le_rfl))

end Arche.Lessons.Simplicial.Euler

namespace Arche.Lessons.Simplicial.Euler
open Arche.Lessons.Simplicial.Chains
open LinearMap Module Arche.Lessons.Simplicial.Boundary
local instance {V R : Type} [Finite V] [LinearOrder V] [Field R] :
    Module.Finite R (E R V) := Module.Finite.of_basis (basis R)

/-- top.simplicial.euler.proof. Integral dimensions and field-valued traces. -/
theorem certificate {V : Type} [Finite V] [LinearOrder V] (R : Type) [Field R]
    (K : Chains.Complex V) :
    alt (Nat.card V) (fun n => (Nat.card (Face K (n+1)) : ℤ)) =
      alt (Nat.card V) (fun n => (finrank R (H R K false (n+1)) : ℤ)) ∧
    ∀ (f : V → V) (hf : IsMap K K f),
      alt (Nat.card V) (fun n => trace R _ (onC R hf (n+1))) =
      alt (Nat.card V) (fun n => trace R _ (induced R hf false (n+1))) :=
  ⟨dimensions R K,fun _ hf => traces R hf⟩
end Arche.Lessons.Simplicial.Euler
