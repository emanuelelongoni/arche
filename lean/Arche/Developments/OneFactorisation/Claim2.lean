import Arche.Lessons.First.W8Division.Factorisation

set_option autoImplicit false

namespace Arche.Developments.OneFactorisation.Claim2

open Arche.Lessons.First.W8Division.Factorisation (IsSystem Indecomposable exists_indecomposables)

/-!
Certificate for the claim `m2` of `dev.nt.division.exponents.one-factorisation`, stated in the pause
after the theorem and in the note "A tool, or the thing itself?".

`IsSystem M` says that `M` is a set of positive integers that contains 1 and all products of its
members. `Indecomposable M c` says that `c` is a member other than 1 and not a product of two
members other than 1: it "cannot be split". "Up to order" is `List.Perm`.
-/

/-- `m` divides `n` in `M`: `n = m * k` with `k` in `M`. -/
def DvdIn (M : Set ℕ) (m n : ℕ) : Prop := ∃ k ∈ M, n = m * k

/-- A product of members is a member. -/
theorem prod_mem {M : Set ℕ} (hM : IsSystem M) :
    ∀ l : List ℕ, (∀ a ∈ l, a ∈ M) → l.prod ∈ M
  | [], _ => by simpa using hM.one
  | a :: l, h => by
      rw [List.prod_cons]
      exact hM.mul a (h a (by simp)) _ (prod_mem hM l fun b hb => h b (by simp [hb]))

/-- A factor in a list of members divides the product in `M`. -/
theorem dvdIn_prod {M : Set ℕ} (hM : IsSystem M) {c : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, a ∈ M)
    (hc : c ∈ l) : DvdIn M c l.prod :=
  ⟨(l.erase c).prod, prod_mem hM _ fun a ha => hl a (List.mem_of_mem_erase ha),
    (List.prod_erase hc).symm⟩

/-- Members that cannot be split divide one of the factors. -/
def DividesAFactor (M : Set ℕ) : Prop :=
  ∀ c, Indecomposable M c → ∀ a ∈ M, ∀ b ∈ M, DvdIn M c (a * b) → DvdIn M c a ∨ DvdIn M c b

/-- Every member is a product of members that cannot be split in at most one way up to order. -/
def OneWay (M : Set ℕ) : Prop :=
  ∀ n ∈ M, ∀ l l' : List ℕ, (∀ a ∈ l, Indecomposable M a) → (∀ a ∈ l', Indecomposable M a) →
    l.prod = n → l'.prod = n → l.Perm l'

theorem divides_of_oneWay {M : Set ℕ} (hM : IsSystem M) (h : OneWay M) : DividesAFactor M := by
  rintro c hc a ha b hb ⟨k, hk, hab⟩
  obtain ⟨la, hla, rfl⟩ := exists_indecomposables hM a ha
  obtain ⟨lb, hlb, rfl⟩ := exists_indecomposables hM b hb
  obtain ⟨lk, hlk, rfl⟩ := exists_indecomposables hM k hk
  have hperm : (c :: lk).Perm (la ++ lb) :=
    h _ (hM.mul _ ha _ hb) (c :: lk) (la ++ lb) (by simpa using ⟨hc, hlk⟩)
      (fun x hx => (List.mem_append.mp hx).elim (hla x) (hlb x)) (by rw [List.prod_cons, hab])
      List.prod_append
  rcases List.mem_append.mp (hperm.subset (List.mem_cons_self ..)) with hmem | hmem
  · exact Or.inl (dvdIn_prod hM (fun x hx => (hla x hx).1) hmem)
  · exact Or.inr (dvdIn_prod hM (fun x hx => (hlb x hx).1) hmem)

/-- With more than two factors, split off one at a time. -/
theorem mem_of_dvdIn {M : Set ℕ} (hM : IsSystem M) (h : DividesAFactor M) {c : ℕ}
    (hc : Indecomposable M c) :
    ∀ l : List ℕ, (∀ a ∈ l, Indecomposable M a) → DvdIn M c l.prod → c ∈ l
  | [], _, ⟨k, _, hk⟩ => absurd (Nat.eq_one_of_mul_eq_one_right (by simpa using hk.symm)) hc.2.1
  | a :: l, hl, hd => by
      rw [List.prod_cons] at hd
      have ha := hl a (by simp)
      rcases h c hc a ha.1 _ (prod_mem hM l fun b hb => (hl b (by simp [hb])).1) hd with h1 | h1
      · obtain ⟨k, hk, hak⟩ := h1
        -- `a = c * k` cannot be split, so `k = 1`
        have hk1 : k = 1 := by
          by_contra hk1
          exact ha.2.2 ⟨c, hc.1, k, hk, hc.2.1, hk1, hak⟩
        simp [hak, hk1]
      · exact List.mem_cons_of_mem _
          (mem_of_dvdIn hM h hc l (fun b hb => hl b (by simp [hb])) h1)

theorem perm_of_divides {M : Set ℕ} (hM : IsSystem M) (h : DividesAFactor M) :
    ∀ l l' : List ℕ, (∀ a ∈ l, Indecomposable M a) → (∀ a ∈ l', Indecomposable M a) →
      l.prod = l'.prod → l.Perm l'
  | [], [], _, _, _ => List.Perm.refl _
  | [], b :: l', _, hl', he =>
      absurd (Nat.eq_one_of_mul_eq_one_right (by simpa using he.symm)) (hl' b (by simp)).2.1
  | c :: l, l', hl, hl', he => by
      have hc := hl c (by simp)
      have hlM : ∀ a ∈ l, Indecomposable M a := fun a ha => hl a (by simp [ha])
      have hmem : c ∈ l' := mem_of_dvdIn hM h hc l' hl'
        ⟨l.prod, prod_mem hM l fun a ha => (hlM a ha).1, by rw [← he, List.prod_cons]⟩
      have hprod : l.prod = (l'.erase c).prod := by
        refine Nat.eq_of_mul_eq_mul_left (hM.pos c hc.1) ?_
        rw [List.prod_erase hmem, ← he, List.prod_cons]
      exact ((perm_of_divides hM h l (l'.erase c) hlM
        (fun a ha => hl' a (List.mem_of_mem_erase ha)) hprod).cons c).trans
        (List.perm_cons_erase hmem).symm

/-- The claim `m2`, for every set `M` of positive integers that contains 1 and all products of its
members. -/
theorem certificate (M : Set ℕ) (hpos : ∀ m ∈ M, 0 < m) (hone : 1 ∈ M)
    (hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) :
    -- every member is a product of members that cannot be split
    (∀ n ∈ M, ∃ l : List ℕ, (∀ a ∈ l, Indecomposable M a) ∧ l.prod = n) ∧
    -- this is so in only one way up to order, for all members, if and only if ...
    ((∀ n ∈ M, ∀ l l' : List ℕ, (∀ a ∈ l, Indecomposable M a) → (∀ a ∈ l', Indecomposable M a) →
        l.prod = n → l'.prod = n → l.Perm l') ↔
      -- ... every member that cannot be split and divides in `M` a product of two members divides
      -- in `M` one of the two
      ∀ c, Indecomposable M c → ∀ a ∈ M, ∀ b ∈ M,
        DvdIn M c (a * b) → DvdIn M c a ∨ DvdIn M c b) := by
  have hM : IsSystem M := ⟨hpos, hone, hmul⟩
  exact ⟨exists_indecomposables hM, divides_of_oneWay hM, fun h _ _ l l' hl hl' e e' =>
    perm_of_divides hM h l l' hl hl' (e.trans e'.symm)⟩

end Arche.Developments.OneFactorisation.Claim2
