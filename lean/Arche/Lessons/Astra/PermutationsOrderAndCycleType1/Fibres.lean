import Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Shared

namespace Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Fibres
open Shared Equiv
noncomputable section
variable {n : ℕ} {m : Fin n → ℕ}

abbrev Fill (m : Fin n → ℕ) := Slot m ≃ Fin n
abbrev Kind (m : Fin n → ℕ) := {σ : Perm (Fin n) // HasType m σ}
abbrev Deck (m : Fin n → ℕ) := {e : Perm (Slot m) // ∀ x, e (rot m x) = rot m (e x)}
abbrev Shuffle (m : Fin n → ℕ) := ∀ i, Perm (Fin (m i))

def Root (e : Fill m) := ∀ i j k, e ⟨i,j,0⟩ ≤ e ⟨i,j,k⟩

def read (e : Fill m) : Kind m :=
  ⟨(e.symm.trans (rot m)).trans e, e, fun x => by simp⟩

lemma reads {σ : Kind m} {e : Fill m} :
    read e = σ ↔ ∀ x, e (rot m x) = σ.val (e x) := by
  constructor
  · rintro rfl x
    simp [read]
  · intro h
    apply Subtype.ext
    ext x
    simp [read,h]

def change (f g : Fill m) (h : read f = read g) : Deck m :=
  ⟨f.trans g.symm,fun x => by
    apply g.injective
    simp only [trans_apply,apply_symm_apply]
    rw [(reads.mp h) x, (reads.mp (rfl : read g = read g)) (g.symm (f x)),apply_symm_apply]⟩

lemma same (f : Fill m) (d : Deck m) : read (d.val.trans f) = read f := by
  apply reads.mpr
  intro x
  simp only [trans_apply,d.property,reads.mp (rfl : read f = read f) (d.val x)]

def base (σ : Kind m) : Fill m := σ.property.choose
lemma base_read (σ : Kind m) : read (base σ) = σ := reads.mpr σ.property.choose_spec

theorem all (m : Fin n → ℕ) : Nat.card (Fill m) = number m * Nat.card (Deck m) := by
  let F : Kind m × Deck m → Fill m := fun a => a.2.val.trans (base a.1)
  have readF (a) : read (F a) = a.1 := (same _ _).trans (base_read _)
  have hf : Function.Bijective F := by
    constructor
    · rintro ⟨s,a⟩ ⟨t,b⟩ eq
      have st : s = t := (readF (s,a)).symm.trans ((congrArg read eq).trans (readF (t,b)))
      subst t
      congr 1
      apply Subtype.ext
      apply Equiv.ext
      intro x
      exact (base s).injective (congrArg (fun e : Fill m => e x) eq)
    · intro e
      refine ⟨(read e,change e (base (read e)) (base_read _).symm),?_⟩
      apply Equiv.ext
      intro x
      simp [F,change]
  exact (Nat.card_congr (Equiv.ofBijective F hf).symm).trans (Nat.card_prod _ _)

def shift (t : ∀ i, Fin (m i) → ZMod (i.val+1)) : Deck m :=
  ⟨{ toFun := fun x => ⟨x.1,x.2.1,x.2.2 + t x.1 x.2.1⟩
     invFun := fun x => ⟨x.1,x.2.1,x.2.2 - t x.1 x.2.1⟩
     left_inv := fun x => by simp
     right_inv := fun x => by simp },
   fun x => by simp [rot,add_right_comm]⟩

lemma rooted (σ : Kind m) : ∃ e : Fill m, Root e ∧ read e = σ := by
  have min (i : Fin n) (j : Fin (m i)) : ∃ t : ZMod (i.val+1),
      ∀ k, base σ ⟨i,j,t⟩ ≤ base σ ⟨i,j,k⟩ := by
    obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ
      (fun k : ZMod (i.val+1) => base σ ⟨i,j,k⟩) Finset.univ_nonempty
    exact ⟨t,fun k => ht k (Finset.mem_univ _)⟩
  choose t ht using min
  refine ⟨(shift t).val.trans (base σ),?_,(same _ _).trans (base_read _)⟩
  intro i j k
  simpa [shift] using ht i j (k + t i j)

def rootBase (σ : Kind m) : Fill m := (rooted σ).choose

def shuffle (f : Shuffle m) : Deck m :=
  ⟨{ toFun := fun x => ⟨x.1,f x.1 x.2.1,x.2.2⟩
     invFun := fun x => ⟨x.1,(f x.1).symm x.2.1,x.2.2⟩
     left_inv := fun x => by simp
     right_inv := fun x => by simp },fun _ => rfl⟩

lemma normCard (m : Fin n → ℕ)
    (reindex : ∀ d : Deck m, ∃ f : Shuffle m, ∃ t : ∀ i, Fin (m i) → ZMod (i.val+1),
      ∀ i j k, d.val ⟨i,j,k⟩ = ⟨i,f i j,k+t i j⟩) :
    Nat.card {e : Fill m // Root e} = number m * ∏ i, (m i).factorial := by
  have good (s : Kind m) : Root (rootBase s) ∧ read (rootBase s) = s :=
    (rooted s).choose_spec
  let F : Kind m × Shuffle m → {e : Fill m // Root e} := fun a =>
    ⟨(shuffle a.2).val.trans (rootBase a.1),fun i j k => (good a.1).1 i (a.2 i j) k⟩
  have readF (a) : read (F a).val = a.1 := (same _ _).trans (good a.1).2
  have hf : Function.Bijective F := by
    constructor
    · rintro ⟨s,a⟩ ⟨t,b⟩ eq
      have st : s = t := (readF (s,a)).symm.trans
        ((congrArg (fun x => read x.val) eq).trans (readF (t,b)))
      subst t
      congr 1
      funext i
      apply Equiv.ext
      intro j
      have z : (⟨i,a i j,0⟩ : Slot m) = ⟨i,b i j,0⟩ :=
        (rootBase s).injective (congrArg (fun e => e.val ⟨i,j,0⟩) eq)
      simpa using z
    · rintro ⟨e,he⟩
      let g := rootBase (read e)
      obtain ⟨f,t,ht⟩ := reindex (change e g (good (read e)).2.symm)
      have v (i : Fin n) (j : Fin (m i)) (k : ZMod (i.val+1)) :
          e ⟨i,j,k⟩ = g ⟨i,f i j,k+t i j⟩ := by
        simpa [change] using congrArg g (ht i j k)
      refine ⟨(read e,f),Subtype.ext ?_⟩
      apply Equiv.ext
      rintro ⟨i,j,k⟩
      have l := he i j (-t i j)
      rw [v,v,zero_add,neg_add_cancel] at l
      have z := g.injective (le_antisymm l ((good (read e)).1 i (f i j) (t i j)))
      have eq : t i j = 0 := by simpa using z
      change g ⟨i,f i j,k⟩ = e ⟨i,j,k⟩
      rw [v,eq,add_zero]
  rw [← Nat.card_congr (Equiv.ofBijective F hf),Nat.card_prod]
  simp [Shuffle,Fintype.card_perm,number,Kind]
end
end Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Fibres
