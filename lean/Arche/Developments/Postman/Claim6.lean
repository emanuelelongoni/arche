import Arche.Lessons.First.W1Numbers.Recursion

set_option autoImplicit false

namespace Arche.Developments.Postman.Claim6

/-!
Certificate for the claim `m6` of `dev.set.numbers.recursion.postman`, the problem "The towns with
nothing left over". The house after `n` steps is `s^[n] zero`.
-/

open Function Arche.Lessons.First.W1Numbers.Recursion

section
variable {X : Type*} {zero : X} {s : X → X}

/-- `n` is the least number of steps after which the postman comes to a house again, and `m` is an
earlier visit to this house. -/
def FirstReturn (zero : X) (s : X → X) (n m : ℕ) : Prop :=
  m < n ∧ s^[n] zero = s^[m] zero ∧ ∀ k < n, ∀ j < k, s^[k] zero ≠ s^[j] zero

theorem step (n : ℕ) : s^[n + 1] zero = s (s^[n] zero) := iterate_succ_apply' s n zero

/-- Every house is visited. -/
theorem visits (ind : SubsetInduction zero s) (x : X) : ∃ n, s^[n] zero = x := by
  refine ind.prop (P := fun x => ∃ n, s^[n] zero = x) ⟨0, rfl⟩ ?_ x
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, step n⟩

/-- If some house is visited twice, there is a first return. -/
theorem exists_first (h : ¬ Injective fun n => s^[n] zero) : ∃ n m, FirstReturn zero s n m := by
  classical
  have ex : ∃ n, ∃ m < n, s^[n] zero = s^[m] zero := by
    obtain ⟨a, b, e, hne⟩ := not_injective_iff.1 h
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    exacts [⟨b, a, hl, e.symm⟩, ⟨a, b, hl, e⟩]
  obtain ⟨m, hm, e⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, m, hm, e, fun k hk j hj e' => Nat.find_min ex hk ⟨j, hj, e'⟩⟩

variable {n m : ℕ}

/-- The houses before the first return are different. -/
theorem FirstReturn.inj (h : FirstReturn zero s n m) {i j : ℕ} (hi : i < n) (hj : j < n)
    (e : s^[i] zero = s^[j] zero) : i = j := by
  rcases Nat.lt_trichotomy i j with hl | hl | hl
  · exact absurd e.symm (h.2.2 j hj i hl)
  · exact hl
  · exact absurd e (h.2.2 i hi j hl)

/-- The next house of one of the first `n` houses is one of them. -/
theorem FirstReturn.next (h : FirstReturn zero s n m) {i : ℕ} (hi : i < n) :
    (i + 1 < n ∧ s (s^[i] zero) = s^[i + 1] zero) ∨ (i + 1 = n ∧ s (s^[i] zero) = s^[m] zero) := by
  rcases Nat.lt_or_ge (i + 1) n with hl | hl
  · exact .inl ⟨hl, (step i).symm⟩
  · have e : i + 1 = n := by omega
    exact .inr ⟨e, by rw [← step (s := s) (zero := zero), e, h.2.1]⟩

/-- The first `n` houses are the whole town. -/
theorem FirstReturn.all (ind : SubsetInduction zero s) (h : FirstReturn zero s n m) (x : X) :
    ∃ i < n, s^[i] zero = x := by
  refine ind.prop (P := fun x => ∃ i < n, s^[i] zero = x) ⟨0, Nat.zero_lt_of_lt h.1, rfl⟩ ?_ x
  rintro _ ⟨i, hi, rfl⟩
  rcases h.next hi with ⟨hl, e⟩ | ⟨-, e⟩
  exacts [⟨i + 1, hl, e.symm⟩, ⟨m, h.1, e.symm⟩]

theorem FirstReturn.card (ind : SubsetInduction zero s) (h : FirstReturn zero s n m) :
    Nat.card X = n := by
  have b : Bijective fun i : Fin n => s^[i] zero :=
    ⟨fun i j e => Fin.ext (h.inj i.2 j.2 e), fun x =>
      let ⟨i, hi, e⟩ := h.all ind x
      ⟨⟨i, hi⟩, e⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ b), Nat.card_fin]

/-- `m = 0`: the town is a circle. -/
theorem FirstReturn.circle (ind : SubsetInduction zero s) (h : FirstReturn zero s n 0) :
    Injective s ∧ ∃ x, s x = zero := by
  have hn := h.1
  refine ⟨fun x y e => ?_, s^[n - 1] zero, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := h.all ind x
    obtain ⟨j, hj, rfl⟩ := h.all ind y
    rcases h.next hi with ⟨li, ei⟩ | ⟨li, ei⟩ <;> rcases h.next hj with ⟨lj, ej⟩ | ⟨lj, ej⟩ <;>
      rw [ei, ej] at e
    · rw [Nat.succ_injective (h.inj li lj e)]
    · exact absurd (h.inj li hn e) (Nat.succ_ne_zero i)
    · exact absurd (h.inj hn lj e).symm (Nat.succ_ne_zero j)
    · rw [Nat.succ_injective (li.trans lj.symm)]
  · rw [← step (s := s) (zero := zero), Nat.sub_add_cancel hn, h.2.1, iterate_zero, id]

/-- `m ≥ 1`: two houses have the same next house, and the post office is not a next house. -/
theorem FirstReturn.tail (ind : SubsetInduction zero s) (h : FirstReturn zero s n m) (hm : 1 ≤ m) :
    ¬ Injective s ∧ ∀ x, s x ≠ zero := by
  have hn := h.1
  refine ⟨fun hs => ?_, fun x e => ?_⟩
  · have e : s (s^[n - 1] zero) = s (s^[m - 1] zero) := by
      rw [← step (s := s) (zero := zero), ← step (s := s) (zero := zero),
        Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hm, h.2.1]
    have := h.inj (by omega) (by omega) (hs e)
    omega
  · obtain ⟨i, hi, rfl⟩ := h.all ind x
    rcases h.next hi with ⟨li, ei⟩ | ⟨-, ei⟩
    · exact h.2.2 (i + 1) li 0 (Nat.succ_pos i) (ei.symm.trans e)
    · exact h.2.2 m hn 0 hm (ei.symm.trans e)

/-- If no house is visited twice, the first two postulates hold. -/
theorem of_injective (ind : SubsetInduction zero s) (h : Injective fun n => s^[n] zero) :
    (∀ x, s x ≠ zero) ∧ Injective s := by
  refine ⟨fun x e => ?_, fun x y e => ?_⟩
  · obtain ⟨i, rfl⟩ := visits ind x
    exact Nat.succ_ne_zero i (h ((step i).trans e : s^[i + 1] zero = s^[0] zero))
  · obtain ⟨i, rfl⟩ := visits ind x
    obtain ⟨j, rfl⟩ := visits ind y
    have : i + 1 = j + 1 := h ((step i).trans (e.trans (step j).symm))
    rw [Nat.succ_injective this]

end

/-- The claim `m6`. -/
theorem certificate (X : Type*) (zero : X) (s : X → X) (ind : SubsetInduction zero s) (r : ℕ → X)
    (hr : ∀ n, r n = s^[n] zero) :
    -- every house is visited
    Surjective r ∧
    -- if `r` is not injective, there is a least `n` with `r n = r m` for some `m < n`
    (¬ Injective r → ∃ n, (∃ m < n, r n = r m) ∧ ∀ k < n, ¬ ∃ j < k, r k = r j) ∧
    -- let `n` be this number, and `m < n` with `r n = r m`
    (∀ n m, m < n → r n = r m → (∀ k < n, ¬ ∃ j < k, r k = r j) →
      -- `X` has exactly the `n` elements `r 0, ..., r (n - 1)`
      (Nat.card X = n ∧ (∀ i < n, ∀ j < n, r i = r j → i = j) ∧ ∀ x, ∃ i < n, r i = x) ∧
      -- the signs lead from `r 0` on to `r (n - 1)`, and from there back to `r m`
      ((∀ i, i + 1 < n → s (r i) = r (i + 1)) ∧ s (r (n - 1)) = r m) ∧
      (m = 0 → Injective s ∧ ∃ x, s x = zero) ∧
      (1 ≤ m → ¬ Injective s ∧ ∀ x, s x ≠ zero)) ∧
    -- if `r` is injective, both of the first two postulates hold
    (Injective r → (∀ x, s x ≠ zero) ∧ Injective s) ∧
    -- at least one of them always holds, and both hold exactly if `r` is injective
    ((∀ x, s x ≠ zero) ∨ Injective s) ∧
    (((∀ x, s x ≠ zero) ∧ Injective s) ↔ Injective r) := by
  obtain rfl : r = fun n => s^[n] zero := funext hr
  have key : ¬ Injective (fun n => s^[n] zero) →
      (Injective s ∧ ∃ x, s x = zero) ∨ (¬ Injective s ∧ ∀ x, s x ≠ zero) := fun h => by
    obtain ⟨n, m, hf⟩ := exists_first h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    exacts [.inl (hf.circle ind), .inr (hf.tail ind hm)]
  refine ⟨visits ind, fun h => ?_, fun n m hm e least => ?_, of_injective ind, ?_, ?_,
    of_injective ind⟩
  · obtain ⟨n, m, hf⟩ := exists_first h
    exact ⟨n, ⟨m, hf.1, hf.2.1⟩, fun k hk ⟨j, hj, e⟩ => hf.2.2 k hk j hj e⟩
  · have hf : FirstReturn zero s n m := ⟨hm, e, fun k hk j hj e' => least k hk ⟨j, hj, e'⟩⟩
    refine ⟨⟨hf.card ind, fun i hi j hj => hf.inj hi hj, hf.all ind⟩,
      ⟨fun i _ => (step i).symm, ?_⟩, ?_, hf.tail ind⟩
    · rcases hf.next (i := n - 1) (by omega) with ⟨hl, -⟩ | ⟨-, e'⟩
      exacts [by omega, e']
    · rintro rfl
      exact hf.circle ind
  · by_cases h : Injective fun n => s^[n] zero
    · exact .inl (of_injective ind h).1
    · exact (key h).elim (fun k => .inr k.1) fun k => .inl k.2
  · rintro ⟨h1, h2⟩
    by_contra h
    exact (key h).elim (fun ⟨_, x, hx⟩ => h1 x hx) fun k => k.1 h2

end Arche.Developments.Postman.Claim6
