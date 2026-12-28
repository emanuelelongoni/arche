import Arche.Lessons.Astra.ClaimsHard1.Guests

namespace Arche.Lessons.Astra.ClaimsHard1.Row

open Arche.Lessons.Astra.ClaimsHard1.Guests

variable {A : Type} {E : A → A → Prop} {s t : A}

/-- Follow successors. A rank upper bound supplies finite fuel. -/
lemma suffix (p : Path E s t) (M : ℤ) (hM : ∀ a, p.rank a ≤ M) (N : ℕ)
    (x : A) (hx : M - p.rank x ≤ N) :
    ∃ l : List A, (x::l).Nodup ∧ (x::l).IsChain E ∧
      (∀ a ∈ x::l, p.rank x ≤ p.rank a) ∧
      (∀ a ∈ x::l, ∀ b, p.step a b → b ∈ x::l) := by
  induction N generalizing x with
  | zero =>
    refine ⟨[],by simp,by simp,by simp,?_⟩
    intro a ha b hb
    obtain rfl : a = x := by simpa using ha
    have := p.up hb
    have := hM b
    omega
  | succ N ih =>
    by_cases eq : x = t
    · subst x
      refine ⟨[],by simp,by simp,by simp,?_⟩
      intro a ha b hb
      obtain rfl : a = t := by simpa using ha
      exact False.elim (p.last b hb)
    obtain ⟨y,hy⟩ := p.nxt x eq
    have hu := p.up hy
    obtain ⟨l,nd,ch,rnk,cl⟩ := ih y (by omega)
    refine ⟨y::l, List.nodup_cons.mpr ⟨fun e => hu.not_ge (rnk x e),nd⟩,
      List.isChain_cons_cons.mpr ⟨p.sub hy,ch⟩,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact le_rfl
      exact hu.le.trans (rnk a ha)
    · intro a ha b hb
      rcases List.mem_cons.mp ha with rfl|ha
      · simp [p.nj hb hy]
      exact List.mem_cons_of_mem _ (cl a ha b hb)

theorem asList [Finite A] (h : Guests.Row E) :
    ∃ l : List A, l.Nodup ∧ (∀ a, a ∈ l) ∧ l.IsChain E := by
  obtain ⟨s,t,⟨p⟩⟩ := h
  obtain ⟨a,_,ma⟩ := Set.exists_max_image Set.univ p.rank (Set.toFinite _) ⟨s,Set.mem_univ _⟩
  obtain ⟨l,nd,ch,_,cl⟩ := suffix p (p.rank a) (fun b => ma b (Set.mem_univ _))
    (p.rank a - p.rank s).toNat s (by omega)
  refine ⟨s::l,nd,?_,ch⟩
  intro b
  by_contra hb
  let absent := {x | x ∉ s::l}
  obtain ⟨u,hu,m⟩ := Set.exists_min_image absent p.rank absent.toFinite ⟨b,hb⟩
  have ne : u ≠ s := by intro e; exact hu (by simp [e])
  obtain ⟨v,hv⟩ := p.pre u ne
  exact (p.up hv).not_ge (m v (fun h => hu (cl v h u hv)))

lemma fromList [Nonempty A] (l : List A) (nd : l.Nodup) (all : ∀ a, a ∈ l) (ch : l.IsChain E) :
    Guests.Row E := by
  classical
  have onto : Function.Surjective l.get := by
    intro x
    have lt := List.idxOf_lt_length_iff.mpr (all x)
    exact ⟨⟨_,lt⟩,List.idxOf_get lt⟩
  let e : Fin l.length ≃ A :=
    Equiv.ofBijective l.get ⟨List.nodup_iff_injective_get.mp nd,onto⟩
  let pos := fun x => (e.symm x).val
  have pinj : Function.Injective pos := fun _ _ h => e.symm.injective (Fin.ext h)
  have bound (x : A) : pos x < l.length := (e.symm x).isLt
  have get (i : ℕ) (hi : i < l.length) : pos l[i] = i := by
    change (e.symm (e ⟨i,hi⟩)).val = i
    rw [Equiv.symm_apply_apply]
  have poslen : 0 < l.length := Nat.zero_lt_of_lt (bound (Classical.arbitrary A))
  let s := l[0]
  let t := l[l.length - 1]
  have hs : pos s = 0 := get 0 _
  have ht : pos t = l.length - 1 := get _ _
  refine ⟨s,t,⟨⟨fun x y => pos x + 1 = pos y,fun x => pos x,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro x y h
    have hy := bound y
    have hi : pos x + 1 < l.length := by omega
    have e₁ : l[pos x] = x := pinj (get _ _)
    have e₂ : l[pos x + 1] = y := pinj ((get _ hi).trans h)
    simpa only [e₁,e₂] using ch.getElem (pos x) hi
  · intro x y h; omega
  · intro x ne
    have h := bound x
    have n : pos x ≠ pos t := fun h => ne (pinj h)
    have hi : pos x + 1 < l.length := by omega
    exact ⟨l[pos x+1], (get _ hi).symm⟩
  · intro x ne
    have h := bound x
    have n : pos x ≠ pos s := fun h => ne (pinj h)
    have hi : pos x - 1 < l.length := by omega
    refine ⟨l[pos x-1],?_⟩
    rw [get _ hi]
    omega
  · intro x y z h k; exact pinj (h.symm.trans k)
  · intro x y z h k; exact pinj (Nat.add_right_cancel (h.trans k.symm))
  · intro x; omega
  · intro x; have := bound x; omega

theorem row_iff [Finite A] [Nonempty A] :
    Guests.Row E ↔ ∃ l : List A, l.Nodup ∧ (∀ a, a ∈ l) ∧ l.IsChain E :=
  ⟨asList,by rintro ⟨l,h,k,e⟩; exact fromList l h k e⟩

deriving instance Fintype for Guest

theorem certificate (n m : ℕ) (W : Wishes n m) :
    (∃ l : List (Guest (V n m)), l.Nodup ∧ (∀ a, a ∈ l) ∧
      l.IsChain (know (lane W))) ↔ Sat W := by
  let : Nonempty (Guest (V n m)) := ⟨.enter source⟩
  rw [← row_iff, Guests.certificate]

end Arche.Lessons.Astra.ClaimsHard1.Row
