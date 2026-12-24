import Mathlib

namespace Arche.Lessons.Colourings.Expansions

open Relation Finset
open scoped Classical
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] (a b : E → V)

def link (s : Finset E) (x y : V) := ∃ e ∈ s, a e = x ∧ b e = y
abbrev comp (s : Finset E) := EqvGen.setoid (link a b s)
def blocks (r : Setoid V) := Fintype.card (Quotient r)

local instance : Fintype (Setoid V) :=
  Fintype.ofInjective (fun r : Setoid V => {p : V × V | r.r p.1 p.2})
    (fun _ _ h => Setoid.ext fun x y => Set.ext_iff.mp h (x,y))

def valid (r : Setoid V) := ∀ e, ¬r.r (a e) (b e)
def proper (q : ℕ) := univ.filter (fun f : V → Fin q => valid a b (Setoid.ker f))

lemma assign (r : Setoid V) (q : ℕ) :
    (univ.filter fun f : V → Fin q => Setoid.ker f = r).card =
      q.descFactorial (blocks r) := by
  let T := {f : V → Fin q // Setoid.ker f = r}
  let g : (Quotient r ↪ Fin q) → T := fun i =>
    ⟨fun x => i (Quotient.mk r x), Setoid.ext fun x y =>
      i.injective.eq_iff.trans Quotient.eq⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j h
      apply Function.Embedding.ext
      intro z
      induction z using Quotient.inductionOn with
      | _ x => exact congrFun (congrArg Subtype.val h) x
    · rintro ⟨f,rfl⟩
      let i := Quotient.lift (s := Setoid.ker f) f (fun _ _ h => h)
      have inj : Function.Injective i := by
        intro x y
        induction x using Quotient.inductionOn with
        | _ x =>
          induction y using Quotient.inductionOn with
          | _ y => exact fun h => Quotient.sound h
      exact ⟨⟨i,inj⟩,rfl⟩
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective g bij),
    Fintype.card_embedding_eq, Fintype.card_fin]
  rfl

def parts := univ.filter (valid a b)

omit [Fintype E] in
lemma classes (q : ℕ) : (proper a b q).card =
    ∑ k ∈ range (Fintype.card V + 1),
      ((parts a b).filter fun r => blocks r = k).card * q.descFactorial k := by
  have h : ∀ f ∈ proper a b q, Setoid.ker f ∈ parts a b :=
    fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩
  have count : (proper a b q).card = ∑ r ∈ parts a b, q.descFactorial (blocks r) := by
    have e := sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))
    rw [← show ∑ _ ∈ proper a b q, (1 : ℕ) = (proper a b q).card by simp, ← e]
    apply sum_congr rfl
    intro r hr
    rw [← assign]
    simp only [sum_const, smul_eq_mul, mul_one]
    congr 1
    ext f
    simp only [proper,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun eq => eq.symm ▸ (mem_filter.mp hr).2
  have bound : ∀ r ∈ parts a b, blocks r ∈ range (Fintype.card V + 1) :=
    fun r _ => mem_range.mpr (Nat.lt_succ_of_le (Fintype.card_quotient_le r))
  rw [count, ← sum_fiberwise_of_maps_to bound]
  apply sum_congr rfl
  intro k _
  rw [← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun r hr => congrArg _ (mem_filter.mp hr).2

def bad {q : ℕ} (f : V → Fin q) := univ.filter fun e => f (a e) = f (b e)

lemma constantOn (s : Finset E) (q : ℕ) :
    (univ.filter fun f : V → Fin q => s ⊆ bad a b f).card =
      q ^ blocks (comp a b s) := by
  let r := comp a b s
  let g : (Quotient r → Fin q) → {f : V → Fin q // s ⊆ bad a b f} :=
    fun i => ⟨fun x => i (Quotient.mk r x), fun e he =>
      mem_filter.mpr ⟨mem_univ _,congrArg i (Quotient.sound (EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩))⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j h
      funext z
      induction z using Quotient.inductionOn with
      | _ x => exact congrFun (congrArg Subtype.val h) x
    · rintro ⟨f,hf⟩
      have respects : ∀ x y, EqvGen (link a b s) x y → f x = f y := by
        intro x y h
        induction h with
        | rel x y e =>
          obtain ⟨i,hi,rfl,rfl⟩ := e
          exact (mem_filter.mp (hf hi)).2
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ij => exact ih.trans ij
      exact ⟨Quotient.lift f respects,rfl⟩
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective g bij),
    Fintype.card_fun, Fintype.card_fin]
  rfl

lemma exclude (q : ℕ) : ((proper a b q).card : ℤ) =
    ∑ s ∈ (univ : Finset E).powerset, (-1 : ℤ)^s.card * (q : ℤ)^blocks (comp a b s) := by
  symm
  calc
    _ = ∑ s ∈ (univ : Finset E).powerset, ∑ f : V → Fin q,
        if s ⊆ bad a b f then (-1 : ℤ)^s.card else 0 := by
      apply sum_congr rfl
      intro s _
      rw [← sum_filter,sum_const,nsmul_eq_mul,constantOn,Nat.cast_pow,mul_comm]
    _ = ∑ f : V → Fin q, if valid a b (Setoid.ker f) then (1 : ℤ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      have eq : ((univ : Finset E).powerset.filter fun s => s ⊆ bad a b f) =
          (bad a b f).powerset := by ext; simp
      rw [← sum_filter,eq]
      have h := prod_one_add (f := fun _ : E => (-1 : ℤ)) (bad a b f)
      simp only [prod_const,add_neg_cancel] at h
      rw [← h]
      by_cases good : valid a b (Setoid.ker f)
      · have empty : bad a b f = ∅ := by
          exact eq_empty_iff_forall_notMem.mpr fun e he => good e (mem_filter.mp he).2
        simp [empty,good]
      · simp only [good, ↓reduceIte]
        unfold valid at good
        push Not at good
        obtain ⟨e,he⟩ := good
        exact zero_pow (card_pos.mpr (show (bad a b f).Nonempty from ⟨e,mem_filter.mpr ⟨mem_univ e,he⟩⟩)).ne'
    _ = _ := sum_boole _ _

/-- comb.chromatic.expansions.proof -/
theorem expansions (q : ℕ) :
    (proper a b q).card = ∑ k ∈ range (Fintype.card V + 1),
      ((parts a b).filter fun r => blocks r = k).card * q.descFactorial k ∧
    ((proper a b q).card : ℤ) =
      ∑ s ∈ (univ : Finset E).powerset, (-1 : ℤ)^s.card * (q : ℤ)^blocks (comp a b s) :=
  ⟨classes a b q, exclude a b q⟩
end

end Arche.Lessons.Colourings.Expansions
