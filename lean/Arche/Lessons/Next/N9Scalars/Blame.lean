import Arche.Lessons.Next.N9Scalars.Lost

/-! Who is to blame for what a subgroup loses modulo `n` (x.mod.scalars.blame). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.Blame

open Arche.Lessons.Next.N9Scalars.Lost

noncomputable section

/-- The subgroup of all multiples of `g` in `ℤ²`. -/
abbrev mult (g : ℤ × ℤ) : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {g}

/-- `ℤ²[n] = 0`. -/
theorem square_free {n : ℕ} (hn : 1 ≤ n) {b : ℤ × ℤ} (h : (n : ℤ) • b = 0) : b = 0 :=
  (smul_eq_zero.mp h).resolve_left (by exact_mod_cast (by omega : n ≠ 0))

/-- If `n` kills only `0` in `ℤ²`, then `D = 0`. -/
theorem image_zero {n : ℕ} (hn : 1 ≤ n) (A : Submodule ℤ (ℤ × ℤ)) {c : killed (n : ℤ) (_ ⧸ A)}
    (h : c ∈ image (n : ℤ) A.mkQ) : (c : (ℤ × ℤ) ⧸ A) = 0 := by
  obtain ⟨b, hb, e⟩ := h
  have b0 : b = 0 := square_free hn hb
  rw [← Submodule.subtype_apply, ← e, b0, map_zero]

/-- Step 1. If `n (x, y) = k (2, 4)`, then `(x, y) = x (1, 2)` and `n x = 2 k`. -/
theorem shape {n : ℕ} (hn : 1 ≤ n) {b : ℤ × ℤ} (h : (n : ℤ) • b ∈ mult (2, 4)) :
    b = b.1 • (1, 2) ∧ ∃ k : ℤ, n * b.1 = 2 * k := by
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h
  have h1 : k * 2 = n * b.1 := congrArg Prod.fst hk
  have h2 : k * 4 = n * b.2 := congrArg Prod.snd hk
  have h3 : b.2 = b.1 * 2 := mul_left_cancel₀ (a := (n : ℤ))
    (by exact_mod_cast (by omega : n ≠ 0)) (by rw [← h2, ← mul_assoc, ← h1]; ring)
  exact ⟨Prod.ext (by simp) h3, k, by rw [← h1, mul_comm]⟩

/-- `x (1, 2)` lies in `A` if and only if `x` is even. -/
theorem even_mem (x : ℤ) : x • ((1, 2) : ℤ × ℤ) ∈ mult (2, 4) ↔ Even x := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : k * 2 = x * 1 := congrArg Prod.fst hk
    exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Prod.ext (by change k * 2 = (k + k) * 1; ring)
      (by change k * 4 = (k + k) * 2; ring)⟩

/-- Step 1, odd `n`: then `x` is even, so `C[n] = 0`. -/
theorem odd_case {n : ℕ} (hn : 1 ≤ n) (odd : Odd n) :
    Function.Injective (reduced (n : ℤ) (mult (2, 4))) := by
  refine injective_of_killed _ _ fun c hc => ?_
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc
  obtain ⟨e, k, hk⟩ := shape hn hc
  have even : Even b.1 := by
    have : Even ((n : ℤ) * b.1) := ⟨k, by omega⟩
    exact (Int.even_mul.mp this).resolve_left (by
      rw [Int.even_natCast, Nat.not_even_iff_odd]; exact odd)
  rw [Submodule.Quotient.mk_eq_zero, e]
  exact (even_mem _).mpr even

/-- The element `(n/2)(2, 4)` of `A`, for `n = 2 t`. -/
def lostElement (t : ℕ) : mult (2, 4) :=
  ⟨(t : ℤ) • (2, 4), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

/-- Step 1, even `n = 2 t`: the classes in `C[n]` are those of `0` and `(1, 2)`, and the lost
element is `n (1, 2) = (n/2) (2, 4)`. -/
theorem even_case {t : ℕ} (ht : 1 ≤ t) :
    (Submodule.Quotient.mk (lostElement t) : _ ⧸ multiples ((2 * t : ℕ) : ℤ) (mult (2, 4))) ≠ 0 ∧
    ∀ x, reduced ((2 * t : ℕ) : ℤ) (mult (2, 4)) x = 0 ↔
      x = 0 ∨ x = Submodule.Quotient.mk (lostElement t) := by
  have hn : 1 ≤ 2 * t := by omega
  obtain ⟨E, hE⟩ := kernel_iso ((2 * t : ℕ) : ℤ) (mult (2, 4))
  have name : ((2 * t : ℕ) : ℤ) • ((1, 2) : ℤ × ℤ) = (t : ℤ) • (2, 4) := by
    refine Prod.ext ?_ ?_
    · change ((2 * t : ℕ) : ℤ) * 1 = t * 2
      push_cast; ring
    · change ((2 * t : ℕ) : ℤ) * 2 = t * 4
      push_cast; ring
  have hA : ((2 * t : ℕ) : ℤ) • ((1, 2) : ℤ × ℤ) ∈ mult (2, 4) := name ▸ (lostElement t).2
  have eq : lostElement t = ⟨_, hA⟩ := Subtype.ext name.symm
  have lost : reduced ((2 * t : ℕ) : ℤ) (mult (2, 4))
      (Submodule.Quotient.mk (lostElement t)) = 0 :=
    (reduced_eq_zero _ _ _).mpr ⟨(1, 2), name⟩
  have hC : (mult (2, 4)).mkQ (1, 2) ∈ killed ((2 * t : ℕ) : ℤ) (_ ⧸ mult (2, 4)) := by
    rw [mem_killed, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hA
  have value : E ⟨Submodule.Quotient.mk (lostElement t), lost⟩ =
      Submodule.Quotient.mk ⟨(mult (2, 4)).mkQ (1, 2), hC⟩ := by
    have := hE (1, 2) hA (by rw [← eq]; exact lost) hC
    rw [← this]
    exact congrArg E (Subtype.ext (congrArg Submodule.Quotient.mk eq))
  refine ⟨fun h => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · -- the class of `(1, 2)` is not `0`
    have z : E ⟨Submodule.Quotient.mk (lostElement t), lost⟩ = 0 := by
      rw [show (⟨Submodule.Quotient.mk (lostElement t), lost⟩ :
        LinearMap.ker (reduced _ (mult (2, 4)))) = 0 from Subtype.ext h, map_zero]
    rw [value, Submodule.Quotient.mk_eq_zero] at z
    have m := (Submodule.Quotient.mk_eq_zero _).mp (image_zero hn _ z)
    have := (even_mem 1).mp (by rwa [one_smul])
    exact Int.not_even_one this
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, hb⟩ := (reduced_eq_zero _ _ _).mp hx
    have hbA : ((2 * t : ℕ) : ℤ) • b ∈ mult (2, 4) := hb ▸ a.2
    have ea : a = ⟨_, hbA⟩ := Subtype.ext hb.symm
    subst ea
    have hbC : (mult (2, 4)).mkQ b ∈ killed ((2 * t : ℕ) : ℤ) (_ ⧸ mult (2, 4)) := by
      rw [mem_killed, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hbA
    have vb := hE b hbA hx hbC
    obtain ⟨e, -⟩ := shape hn hbA
    rcases Int.even_or_odd b.1 with ev | ⟨j, hj⟩
    · left
      have z : (mult (2, 4)).mkQ b = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (e ▸ (even_mem _).mpr ev)
      have : E ⟨_, hx⟩ = 0 := by
        rw [vb, Submodule.Quotient.mk_eq_zero]
        exact (show (⟨_, hbC⟩ : killed _ (_ ⧸ mult (2, 4))) = 0 from Subtype.ext z) ▸ zero_mem _
      exact congrArg Subtype.val ((E.map_eq_zero_iff).mp this)
    · right
      have z : (mult (2, 4)).mkQ b = (mult (2, 4)).mkQ (1, 2) := by
        refine (Submodule.Quotient.eq _).mpr ?_
        have : b - (1, 2) = (b.1 - 1) • (1, 2) := by rw [sub_smul, one_smul, ← e]
        rw [this]
        exact (even_mem _).mpr ⟨j, by omega⟩
      have : E ⟨_, hx⟩ = E ⟨Submodule.Quotient.mk (lostElement t), lost⟩ := by
        rw [vb, value]
        exact congrArg _ (Subtype.ext z)
      exact congrArg Subtype.val (E.injective this)
  · rintro (rfl | rfl)
    · exact map_zero _
    · exact lost

/-- Step 2. If `n (x, y) = k (2, 3)`, then `n` divides `2k` and `3k`, so it divides `k`. -/
theorem second {n : ℕ} (hn : 1 ≤ n) : Function.Injective (reduced (n : ℤ) (mult (2, 3))) := by
  refine injective_of_killed _ _ fun c hc => ?_
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hc
  have h1 : k * 2 = n * b.1 := congrArg Prod.fst hk
  have h2 : k * 3 = n * b.2 := congrArg Prod.snd hk
  obtain ⟨j, hj⟩ : (n : ℤ) ∣ k := ⟨b.2 - b.1, by rw [mul_sub, ← h1, ← h2]; ring⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  refine ⟨j, smul_right_injective _ (r := (n : ℤ)) (by exact_mod_cast (by omega : n ≠ 0)) ?_⟩
  change (n : ℤ) • j • ((2, 3) : ℤ × ℤ) = (n : ℤ) • b
  rw [← hk, hj, mul_smul]

/-! ### Step 3 -/

/-- `A = {0, 2}` in `ℤ/4`. -/
def A : Submodule ℤ (ZMod 4) := Submodule.span ℤ {2}

theorem mem_A (x : ZMod 4) : x ∈ A ↔ x = 0 ∨ x = 2 := by
  rw [A, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    rw [zsmul_eq_mul]
    generalize (k : ZMod 4) = c
    revert c; decide
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

theorem two_smul_four (x : ZMod 4) : (2 : ℤ) • x = 2 * x := by rw [zsmul_eq_mul]; rfl

/-- `A` has two elements. -/
theorem card_A : Nat.card A = 2 := by
  have : (A : Set (ZMod 4)) = {0, 2} := by
    ext x; exact mem_A x
  change Nat.card (A : Set (ZMod 4)) = 2
  rw [this, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

/-- `C` has two elements. -/
theorem card_C : Nat.card (ZMod 4 ⧸ A) = 2 := by
  have h := A.card_eq_card_quotient_mul_card
  rw [card_A, Nat.card_zmod] at h
  omega

/-- `2A = 0`. -/
theorem two_A : multiples (2 : ℤ) A = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  rw [Submodule.mem_bot]
  refine Subtype.ext ?_
  change (2 : ℤ) • x = 0
  rw [two_smul_four]
  rcases (mem_A x).mp hx with rfl | rfl <;> decide

/-- `2B = A`. -/
theorem two_B : multiples (2 : ℤ) (ZMod 4) = A := by
  ext x
  rw [mem_multiples, mem_A]
  simp only [two_smul_four]
  revert x; decide

/-- Step 3. All of `A/2A = A` goes to `0`. -/
theorem ker_top : LinearMap.ker (reduced (2 : ℤ) A) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : (a : ZMod 4) ∈ multiples (2 : ℤ) (ZMod 4) := two_B.symm ▸ a.2
  exact (reduced_eq_zero _ _ _).mpr (mem_multiples.mp h)

theorem card_left : Nat.card (LinearMap.ker (reduced (2 : ℤ) A)) = 2 := by
  rw [ker_top, Nat.card_congr (Submodule.topEquiv.trans
    (Submodule.quotEquivOfEqBot _ two_A)).toEquiv, card_A]

/-- `C[2] = C`. -/
theorem killed_top : killed (2 : ℤ) (ZMod 4 ⧸ A) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [mem_killed, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← two_B]
  exact ⟨b, rfl⟩

/-- The elements of `B` that `2` kills are `0` and `2`. -/
theorem killed_B (x : ZMod 4) : (2 : ℤ) • x = 0 ↔ x = 0 ∨ x = 2 := by
  rw [two_smul_four]; revert x; decide

theorem image_bot : image (2 : ℤ) A.mkQ = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨b, hb, e⟩
  rw [Submodule.mem_bot]
  refine Subtype.ext ?_
  rw [← Submodule.subtype_apply, ← e]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_A b).mpr ((killed_B b).mp hb))

theorem card_right : Nat.card (killed (2 : ℤ) (ZMod 4 ⧸ A) ⧸ image (2 : ℤ) A.mkQ) = 2 := by
  rw [Nat.card_congr (Submodule.quotEquivOfEqBot _ image_bot).toEquiv, killed_top,
    Nat.card_congr Submodule.topEquiv.toEquiv, card_C]

/-- No element of `1 + A` is killed by `2`. -/
theorem to_blame (b : ZMod 4) (hb : b - 1 ∈ A) : (2 : ℤ) • b ≠ 0 := by
  rw [mem_A] at hb
  rw [two_smul_four]
  revert b; decide

/-! ### Step 4 -/

/-- `ℤ ⊕ 0` in `ℤ ⊕ ℤ/2`. -/
def first : Submodule ℤ (ℤ × ZMod 2) := LinearMap.ker (LinearMap.snd ℤ ℤ (ZMod 2))

/-- Step 4. If `a ∈ A` and `a = n b`, then `a = n a'` with the first part `a'` of `b`. -/
theorem innocent (n : ℤ) : Function.Injective (reduced n first) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, hb⟩ := (reduced_eq_zero _ _ _).mp hx
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨(b.1, 0), rfl⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change n • b.1 = a.1
    exact congrArg Prod.fst hb
  · exact (smul_zero n).trans (show a.2 = 0 from ha).symm

/-- `B/A ≅ ℤ/2`. -/
theorem quotient_two : ∃ E : ((ℤ × ZMod 2) ⧸ first) ≃ₗ[ℤ] ZMod 2,
    ∀ b, E (Submodule.Quotient.mk b) = b.2 :=
  ⟨(LinearMap.snd ℤ ℤ (ZMod 2)).quotKerEquivOfSurjective LinearMap.snd_surjective, fun _ => rfl⟩

/-- x.mod.scalars.blame.solution, parts (a) to (d). -/
theorem blame :
    -- (a)
    ((∀ n : ℕ, 1 ≤ n → (Function.Injective (reduced (n : ℤ) (mult (2, 4))) ↔ Odd n)) ∧
      ∀ t : ℕ, 1 ≤ t →
        (Submodule.Quotient.mk (lostElement t) :
          _ ⧸ multiples ((2 * t : ℕ) : ℤ) (mult (2, 4))) ≠ 0 ∧
        ∀ x, reduced ((2 * t : ℕ) : ℤ) (mult (2, 4)) x = 0 ↔
          x = 0 ∨ x = Submodule.Quotient.mk (lostElement t)) ∧
    -- (b)
    (∀ n : ℕ, 1 ≤ n → Function.Injective (reduced (n : ℤ) (mult (2, 3)))) ∧
    -- (c)
    ((∀ x, x ∈ A ↔ x = 0 ∨ x = 2) ∧ ¬ Function.Injective (reduced (2 : ℤ) A) ∧
      Nat.card (LinearMap.ker (reduced (2 : ℤ) A)) = 2 ∧
      Nat.card (killed (2 : ℤ) (ZMod 4 ⧸ A) ⧸ image (2 : ℤ) A.mkQ) = 2 ∧
      (2 : ℤ) • (Submodule.Quotient.mk 1 : ZMod 4 ⧸ A) = 0 ∧
      ∀ b : ZMod 4, b - 1 ∈ A → (2 : ℤ) • b ≠ 0) ∧
    -- (d)
    ((∀ n : ℕ, 1 ≤ n → Function.Injective (reduced (n : ℤ) first)) ∧
      (∃ E : ((ℤ × ZMod 2) ⧸ first) ≃ₗ[ℤ] ZMod 2, ∀ b, E (Submodule.Quotient.mk b) = b.2) ∧
      (Submodule.Quotient.mk (0, 1) : (ℤ × ZMod 2) ⧸ first) ≠ 0 ∧
      (2 : ℤ) • ((0, 1) : ℤ × ZMod 2) = 0 ∧
      ¬ ∀ (B : Type) [AddCommGroup B] (A : Submodule ℤ B),
        (∀ n : ℕ, 1 ≤ n → Function.Injective (reduced (n : ℤ) A)) →
        ∀ n : ℕ, 1 ≤ n → ∀ c : B ⧸ A, (n : ℤ) • c = 0 → c = 0) := by
  have nonzero : (Submodule.Quotient.mk (0, 1) : (ℤ × ZMod 2) ⧸ first) ≠ 0 := fun h =>
    one_ne_zero (α := ZMod 2) ((Submodule.Quotient.mk_eq_zero _).mp h)
  have killed2 : (2 : ℤ) • ((0, 1) : ℤ × ZMod 2) = 0 := by decide
  refine ⟨⟨fun n hn => ⟨fun h => ?_, odd_case hn⟩, fun t ht => even_case ht⟩,
    fun n hn => second hn, ⟨mem_A, fun h => ?_, card_left, card_right, ?_, to_blame⟩,
    fun n _ => innocent n, quotient_two, nonzero, killed2, fun h => nonzero ?_⟩
  · by_contra hodd
    obtain ⟨t, rfl⟩ := (Nat.not_odd_iff_even.mp hodd).two_dvd
    obtain ⟨ne, iff⟩ := even_case (t := t) (by omega)
    exact ne (h (((iff _).mpr (Or.inr rfl)).trans (map_zero _).symm))
  · have := card_left
    rw [LinearMap.ker_eq_bot.mpr h, Nat.card_unique] at this
    omega
  · exact (show Submodule.Quotient.mk 1 ∈ killed (2 : ℤ) (ZMod 4 ⧸ A) from
      killed_top ▸ Submodule.mem_top)
  · refine h _ first (fun n _ => innocent n) 2 one_le_two _ ?_
    change (2 : ℤ) • (Submodule.Quotient.mk (0, 1) : (ℤ × ZMod 2) ⧸ first) = 0
    rw [← Submodule.Quotient.mk_smul, killed2, Submodule.Quotient.mk_zero]

end

end Arche.Lessons.Next.N9Scalars.Blame
