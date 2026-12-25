import Arche.Lessons.ProjectivePlanes.Order

set_option autoImplicit false

namespace Arche.Developments.OnePicture.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.projective.order.one-picture-in-common`, stated in the
opening and in the section "How many cards?".

A deck is a type `P` of pictures (points), a type `L` of cards (lines) and a relation `I p c`: the
picture `p` is on the card `c`.
-/

open Arche.Lessons.ProjectivePlanes.Order (Frame)

/-- The first rule: two different cards have exactly one picture in common. -/
def RuleOne {P L : Type*} (I : P → L → Prop) : Prop :=
  ∀ c d : L, c ≠ d → ∃! p, I p c ∧ I p d

/-- The second rule: two different pictures are together on exactly one card. -/
def RuleTwo {P L : Type*} (I : P → L → Prop) : Prop :=
  ∀ p q : P, p ≠ q → ∃! c, I p c ∧ I q c

/-- The third rule: there are four different pictures, no three of them on one card. -/
def RuleThree {P L : Type*} (I : P → L → Prop) : Prop :=
  ∃ a b c d, Frame I a b c d

/-- A projective plane: the three rules of the page. -/
def IsPlane {P L : Type*} (I : P → L → Prop) : Prop :=
  RuleOne I ∧ RuleTwo I ∧ RuleThree I

/-- The deck of the picture: the card `i` shows the pictures `i`, `i + 1` and `i + 3` modulo 7. -/
def seven (p i : ZMod 7) : Prop := p = i ∨ p = i + 1 ∨ p = i + 3

instance (p i : ZMod 7) : Decidable (seven p i) := by unfold seven; infer_instance

/-- A silly deck: a picture `none` and `k` others. The card `some i` shows `none` and `some i`, and
the card `none` shows all pictures except `none`. -/
def silly (k : ℕ) : Option (Fin k) → Option (Fin k) → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some i, some j => i = j

theorem seven_plane : IsPlane seven := by
  refine ⟨?_, ?_, 0, 1, 2, 5, ?_⟩
  · unfold RuleOne ExistsUnique; decide
  · unfold RuleTwo ExistsUnique; decide
  · unfold Frame; decide

theorem silly_one (k : ℕ) : RuleOne (silly k) := by
  rintro (_ | c) (_ | d) h
  · exact absurd rfl h
  · refine ⟨some d, ⟨trivial, rfl⟩, ?_⟩
    rintro (_ | p) ⟨h1, h2⟩
    · exact h1.elim
    · exact congrArg some h2
  · refine ⟨some c, ⟨rfl, trivial⟩, ?_⟩
    rintro (_ | p) ⟨h1, h2⟩
    · exact h2.elim
    · exact congrArg some h1
  · refine ⟨none, ⟨trivial, trivial⟩, ?_⟩
    rintro (_ | p) ⟨h1, h2⟩
    · rfl
    · exact absurd (congrArg some (Eq.trans (Eq.symm h1) h2)) h

theorem silly_symm (k : ℕ) (p c : Option (Fin k)) : silly k p c ↔ silly k c p := by
  cases p <;> cases c <;> simp [silly, eq_comm]

theorem silly_two (k : ℕ) : RuleTwo (silly k) := by
  intro p q h
  simpa only [silly_symm k p, silly_symm k q] using silly_one k p q h

theorem silly_three (k : ℕ) : ¬ RuleThree (silly k) := by
  rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h⟩
  have := h none
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [silly]

section
variable {P L : Type*} {I : P → L → Prop}

/-- Two pictures of the first card `c` and two of the second card `d`, among four pictures of which
no three are on one card: the common picture of the cards `aa'` and `bb'` is on neither. -/
theorem cross (one : RuleOne I) (two : RuleTwo I) {a b a' b' : P} (F : Frame I a b a' b') {c d : L}
    (ac : I a c) (bc : I b c) (a'd : I a' d) (b'd : I b' d) :
    ∃ r s p, I a r ∧ I a' r ∧ I b s ∧ I b' s ∧ r ≠ s ∧ I p r ∧ I p s ∧
      ¬ I p c ∧ ¬ I p d := by
  obtain ⟨-, h1, -, -, h2, -, t⟩ := F
  obtain ⟨r, ⟨ar, a'r⟩, -⟩ := two a a' h1
  obtain ⟨s, ⟨bs, b's⟩, -⟩ := two b b' h2
  have rs : r ≠ s := by rintro rfl; exact (t r).1 ⟨ar, bs, a'r⟩
  obtain ⟨p, ⟨pr, ps⟩, -⟩ := one r s rs
  have rc : r ≠ c := by rintro rfl; exact (t r).1 ⟨ac, bc, a'r⟩
  have rd : r ≠ d := by rintro rfl; exact (t r).2.2.1 ⟨ar, a'd, b'd⟩
  refine ⟨r, s, p, ar, a'r, bs, b's, rs, pr, ps, fun pc => ?_, fun pd => ?_⟩
  · have e : p = a := (one r c rc).unique ⟨pr, pc⟩ ⟨ar, ac⟩
    subst e
    exact (t s).2.1 ⟨ps, bs, b's⟩
  · have e : p = a' := (one r d rd).unique ⟨pr, pd⟩ ⟨a'r, a'd⟩
    subst e
    exact (t s).2.2.2 ⟨bs, ps, b's⟩

/-- If each of the four pictures is on `c` or `d`, then two are only on `c` and two only on `d`. In
the six cases the four pictures are named again, so that `a`, `b` are on `c` and `a'`, `b'` on `d`. -/
theorem split {q : Fin 4 → P} (F : Frame I (q 0) (q 1) (q 2) (q 3)) {c d : L}
    (h : ∀ i, I (q i) c ∨ I (q i) d) :
    ∃ s : Equiv.Perm (Fin 4), Frame I (q (s 0)) (q (s 1)) (q (s 2)) (q (s 3)) ∧
      (I (q (s 0)) c ∧ ¬ I (q (s 0)) d) ∧ (I (q (s 1)) c ∧ ¬ I (q (s 1)) d) ∧
      (I (q (s 2)) d ∧ ¬ I (q (s 2)) c) ∧ (I (q (s 3)) d ∧ ¬ I (q (s 3)) c) := by
  have pick (i j k l : Fin 4) (e : Function.Bijective ![i, j, k, l])
      (G : Frame I (q i) (q j) (q k) (q l))
      (u : I (q i) c ∧ I (q j) c ∧ I (q k) d ∧ I (q l) d) :
      ∃ s : Equiv.Perm (Fin 4), Frame I (q (s 0)) (q (s 1)) (q (s 2)) (q (s 3)) ∧
        (I (q (s 0)) c ∧ ¬ I (q (s 0)) d) ∧ (I (q (s 1)) c ∧ ¬ I (q (s 1)) d) ∧
        (I (q (s 2)) d ∧ ¬ I (q (s 2)) c) ∧ (I (q (s 3)) d ∧ ¬ I (q (s 3)) c) := by
    obtain ⟨u1, u2, u3, u4⟩ := u
    have tc := G.2.2.2.2.2.2 c
    have td := G.2.2.2.2.2.2 d
    exact ⟨Equiv.ofBijective _ e, G, ⟨u1, fun x => td.2.2.1 ⟨x, u3, u4⟩⟩,
      ⟨u2, fun x => td.2.2.2 ⟨x, u3, u4⟩⟩, ⟨u3, fun x => tc.1 ⟨u1, u2, x⟩⟩,
      ⟨u4, fun x => tc.2.1 ⟨u1, u2, x⟩⟩⟩
  have key : ((I (q 0) c ∧ I (q 1) c ∧ I (q 2) d ∧ I (q 3) d) ∨
      (I (q 0) c ∧ I (q 2) c ∧ I (q 1) d ∧ I (q 3) d) ∨
      (I (q 0) c ∧ I (q 3) c ∧ I (q 1) d ∧ I (q 2) d) ∨
      (I (q 1) c ∧ I (q 2) c ∧ I (q 0) d ∧ I (q 3) d) ∨
      (I (q 1) c ∧ I (q 3) c ∧ I (q 0) d ∧ I (q 2) d) ∨
      (I (q 2) c ∧ I (q 3) c ∧ I (q 0) d ∧ I (q 1) d)) := by
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have tc := F.2.2.2.2.2.2 c
    have td := F.2.2.2.2.2.2 d
    clear pick h F
    grind
  rcases key with u | u | u | u | u | u
  · exact pick 0 1 2 3 (by decide) F u
  · exact pick 0 2 1 3 (by decide) (by clear pick u h; unfold Frame at *; grind) u
  · exact pick 0 3 1 2 (by decide) (by clear pick u h; unfold Frame at *; grind) u
  · exact pick 1 2 0 3 (by decide) (by clear pick u h; unfold Frame at *; grind) u
  · exact pick 1 3 0 2 (by decide) (by clear pick u h; unfold Frame at *; grind) u
  · exact pick 2 3 0 1 (by decide) (by clear pick u h; unfold Frame at *; grind) u

/-- For two cards there is a picture on neither. -/
theorem neither (h : IsPlane I) (c d : L) : ∃ p, ¬ I p c ∧ ¬ I p d := by
  obtain ⟨one, two, a, b, a', b', F⟩ := h
  exact Lessons.ProjectivePlanes.Order.outside two one F c d

/-- For each picture there is a card without it. -/
theorem without (h : IsPlane I) (p : P) : ∃ c, ¬ I p c := by
  obtain ⟨one, two, a, b, c, d, ab, ac, ad, bc, bd, cd, t⟩ := h
  by_contra! on
  have key (x y z : P) (xy : x ≠ y) (xz : x ≠ z) (px : p ≠ x)
      (col : ∀ l, ¬ (I x l ∧ I y l ∧ I z l)) : False := by
    obtain ⟨r, ⟨xr, yr⟩, -⟩ := two x y xy
    obtain ⟨s, ⟨xs, zs⟩, -⟩ := two x z xz
    have e : r = s := (two p x px).unique ⟨on r, xr⟩ ⟨on s, xs⟩
    subst e
    exact col r ⟨xr, yr, zs⟩
  by_cases e : p = a
  · exact key b c d bc bd (e ▸ ab) fun l => (t l).2.2.2
  · exact key a b c ab ac e fun l => (t l).1

/-- The two maps of the exercise. -/
theorem maps (one : RuleOne I) (two : RuleTwo I) (p : P) (c : L) (h : ¬ I p c) :
    ∃ e : {l // I p l} ≃ {q // I q c},
      (∀ l, I (e l).1 l.1) ∧ ∀ q, I q.1 (e.symm q).1 := by
  have meet (l : {l // I p l}) := one l.1 c (fun e => h (e ▸ l.2))
  have line (q : {q // I q c}) := two p q.1 (fun e => h (e ▸ q.2))
  choose f hf uf using meet
  choose g hg ug using line
  refine ⟨⟨fun l => ⟨f l, (hf l).2⟩, fun q => ⟨g q, (hg q).1⟩, fun l => Subtype.ext ?_,
    fun q => Subtype.ext ?_⟩, fun l => (hf l).1, fun q => (hg q).2⟩
  · exact (ug ⟨f l, (hf l).2⟩ l.1 ⟨l.2, (hf l).1⟩).symm
  · exact (uf ⟨g q, (hg q).1⟩ q.1 ⟨(hg q).2, q.2⟩).symm

/-- Two cards with the same pictures are the same card. -/
theorem ext (h : IsPlane I) : Function.Injective fun c : L => {p | I p c} := by
  intro c d e
  by_contra ne
  have same (p : P) : I p c ↔ I p d := Set.ext_iff.mp e p
  obtain ⟨x, ⟨xc, xd⟩, ux⟩ := h.1 c d ne
  obtain ⟨m, hm⟩ := without h x
  have cm : c ≠ m := fun e => hm (e ▸ xc)
  obtain ⟨y, ⟨yc, ym⟩, -⟩ := h.1 c m cm
  exact hm (ux y ⟨yc, (same y).mp yc⟩ ▸ ym)

/-- The order of a plane with finitely many points. -/
theorem order [Finite P] (h : IsPlane I) :
    ∃ n : ℕ, 2 ≤ n ∧ (∀ c, Nat.card {p // I p c} = n + 1) ∧
      (∀ p, Nat.card {c // I p c} = n + 1) ∧ Nat.card P = n ^ 2 + n + 1 ∧
      Nat.card L = n ^ 2 + n + 1 :=
  Lessons.ProjectivePlanes.Order.certificate h.2.1 h.1 (ext h) h.2.2

end

/-- The claim `m1`. -/
theorem certificate :
    -- the seven cards `{i, i + 1, i + 3}` modulo 7 form a projective plane, three pictures on each
    (IsPlane seven ∧ (∀ i, Nat.card {p // seven p i} = 3) ∧ Nat.card (ZMod 7) = 7) ∧
    -- let `P`, `L`, `I` be a projective plane with finitely many points
    (∀ (P L : Type*) (I : P → L → Prop), Finite P → IsPlane I →
      -- if `p` is not on `c`: send a card through `p` to the picture that it shares with `c`, and a
      -- picture `q` on `c` to the card with `p` and `q`; these maps undo each other
      (∀ p c, ¬ I p c →
        (∃ e : {l // I p l} ≃ {q // I q c},
          (∀ l, I (e l).1 l.1) ∧ ∀ q, I q.1 (e.symm q).1) ∧
        Nat.card {l // I p l} = Nat.card {q // I q c}) ∧
      -- for any two cards there is a picture on neither
      (∀ c d, ∃ p, ¬ I p c ∧ ¬ I p d) ∧
      -- the note: if each of four pictures, no three on one card, is on `c` or `d`, then two, `a` and
      -- `b`, are only on `c`, and two, `a'` and `b'`, only on `d`
      (∀ (q : Fin 4 → P) (c d : L), Frame I (q 0) (q 1) (q 2) (q 3) →
        (∀ i, I (q i) c ∨ I (q i) d) →
        ∃ s : Equiv.Perm (Fin 4), Frame I (q (s 0)) (q (s 1)) (q (s 2)) (q (s 3)) ∧
          (I (q (s 0)) c ∧ ¬ I (q (s 0)) d) ∧ (I (q (s 1)) c ∧ ¬ I (q (s 1)) d) ∧
          (I (q (s 2)) d ∧ ¬ I (q (s 2)) c) ∧ (I (q (s 3)) d ∧ ¬ I (q (s 3)) c)) ∧
      -- and then the cards `aa'` and `bb'` have a common picture, and it is on neither `c` nor `d`
      (∀ (a b a' b' : P) (c d : L), Frame I a b a' b' → I a c → I b c → I a' d → I b' d →
        ∃ r s p, I a r ∧ I a' r ∧ I b s ∧ I b' s ∧ r ≠ s ∧ I p r ∧ I p s ∧
          ¬ I p c ∧ ¬ I p d) ∧
      -- for each picture there is a card without it
      (∀ p, ∃ c, ¬ I p c) ∧
      -- if all cards have `n + 1` pictures, then every picture is on `n + 1` cards, and there are
      -- `n ^ 2 + n + 1` pictures and as many cards
      (∀ n : ℕ, (∀ c, Nat.card {p // I p c} = n + 1) →
        2 ≤ n ∧ (∀ p, Nat.card {c // I p c} = n + 1) ∧ Nat.card P = n ^ 2 + n + 1 ∧
          Nat.card L = n ^ 2 + n + 1) ∧
      -- and there is such an `n`
      ∃! n : ℕ, ∀ c, Nat.card {p // I p c} = n + 1) ∧
    -- decks with the first two rules and not the third, in which the same picture is on all cards but
    -- one; there is one with `k + 1` pictures for every `k`
    (∀ k : ℕ, RuleOne (silly k) ∧ RuleTwo (silly k) ∧ ¬ RuleThree (silly k) ∧
      Nat.card (Option (Fin k)) = k + 1 ∧ ∃! c, ¬ silly k none c) ∧
    -- the number of elements of a finite field is a power of a prime, and no field has 6 elements
    ∀ (K : Type*) [Field K], (Finite K → IsPrimePow (Nat.card K)) ∧ Nat.card K ≠ 6 := by
  refine ⟨⟨seven_plane, ?_, by simp⟩, ?_, ?_, ?_⟩
  · simp only [Nat.card_eq_fintype_card]
    decide
  · intro P L I fin h
    obtain ⟨n, h2, hl, hp, cp, cl⟩ := order h
    obtain ⟨c0⟩ : Nonempty L := by
      obtain ⟨a, -⟩ := h.2.2
      exact (without h a).nonempty
    refine ⟨fun p c hpc => ?_, neither h, fun q c d F H => split F H,
      fun a b a' b' c d F h1 h2 h3 h4 => cross h.1 h.2.1 F h1 h2 h3 h4, without h,
      fun k hk => ?_, n, hl, fun k hk => ?_⟩
    · obtain ⟨e, he⟩ := maps h.1 h.2.1 p c hpc
      exact ⟨⟨e, he⟩, Nat.card_congr e⟩
    · have e : k = n := by have := hk c0; have := hl c0; omega
      subst e
      exact ⟨h2, hp, cp, cl⟩
    · have := hk c0
      have := hl c0
      omega
  · intro k
    refine ⟨silly_one k, silly_two k, silly_three k, by simp, none, fun h => h, ?_⟩
    rintro (_ | c) hc
    · rfl
    · exact absurd trivial hc
  · intro K _
    have pp : Finite K → IsPrimePow (Nat.card K) := fun _ => by
      have := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]
      exact Fintype.isPrimePow_card_of_field
    refine ⟨pp, fun h => ?_⟩
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have h6 := pp this
    rw [h, isPrimePow_nat_iff_bounded] at h6
    revert h6
    decide

end Arche.Developments.OnePicture.Claim1
