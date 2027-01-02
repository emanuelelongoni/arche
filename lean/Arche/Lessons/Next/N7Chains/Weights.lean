import Arche.Lessons.Next.N7Chains.Shared
import Arche.Lessons.Counting.Signs

namespace Arche.Lessons.Next.N7Chains.Weights
open Finset Matchings.Mobius Shared

/-! ## One layer between a least and a greatest element -/

/-- A least element, a greatest element, and `k` elements between them. -/
inductive Flat (k : ℕ) | bot | mid (i : Fin k) | top
deriving DecidableEq

namespace Flat
variable {k : ℕ}

def equiv (k : ℕ) : Option (Option (Fin k)) ≃ Flat k where
  toFun | none => bot | some none => top | some (some i) => mid i
  invFun | bot => none | top => some none | mid i => some (some i)
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

instance : Fintype (Flat k) := Fintype.ofEquiv _ (equiv k)

/-- Two different elements are comparable only if one of them is an end. -/
instance : PartialOrder (Flat k) where
  le x y := x = bot ∨ y = top ∨ x = y
  le_refl _ := .inr (.inr rfl)
  le_trans := by rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) <;> simp; grind
  le_antisymm := by rintro (_ | _ | _) (_ | _ | _) <;> simp; grind

lemma le_def (x y : Flat k) : x ≤ y ↔ x = bot ∨ y = top ∨ x = y := Iff.rfl
instance : DecidableLE (Flat k) := fun x y => decidable_of_iff _ (le_def x y).symm
instance : DecidableLT (Flat k) := fun _ _ => decidable_of_iff _ lt_iff_le_not_ge.symm
instance : LocallyFiniteOrder (Flat k) := Fintype.toLocallyFiniteOrder
instance : LocallyFiniteOrderBot (Flat k) :=
  LocallyFiniteOrderBot.ofIic' _ (fun n => univ.filter (· ≤ n)) (by simp)

lemma sum {M : Type*} [AddCommMonoid M] (f : Flat k → M) :
    ∑ z, f z = f bot + (f top + ∑ i, f (mid i)) := by
  rw [← (equiv k).sum_comp]
  simp [Fintype.sum_option, equiv]

lemma sum_Icc {M : Type*} [AddCommMonoid M] (f : Flat k → M) (y x : Flat k) :
    ∑ z ∈ Icc y x, f z = ∑ z, if y ≤ z ∧ z ≤ x then f z else 0 := by
  rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl

lemma sum_Iic {M : Type*} [AddCommMonoid M] (f : Flat k → M) (x : Flat k) :
    ∑ z ∈ Iic x, f z = ∑ z, if z ≤ x then f z else 0 := by
  rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl

lemma chains_bot (m : ℕ) : chains (bot : Flat k) m bot = if m = 0 then 1 else 0 := by
  cases m <;> simp [chains]

lemma chains_mid (m : ℕ) (i : Fin k) :
    chains (bot : Flat k) (m + 1) (mid i) = if m = 0 then 1 else 0 := by
  rw [chains, sum_Icc, sum, ← chains_bot (k := k)]
  simp [le_def]

lemma chains_top (m : ℕ) :
    chains (bot : Flat k) (m + 1) top = chains (bot : Flat k) m bot
      + ∑ i, chains (bot : Flat k) m (mid i) := by
  rw [chains, sum_Icc, sum]
  simp [le_def]

/-- One chain with one step, `k` with two steps, and no others. -/
lemma counts (k : ℕ) : chains (bot : Flat k) 0 top = 0 ∧ chains (bot : Flat k) 1 top = 1 ∧
    chains (bot : Flat k) 2 top = k ∧ ∀ m, 3 ≤ m → chains (bot : Flat k) m top = 0 := by
  refine ⟨by simp [chains], ?_, ?_, ?_⟩
  · rw [chains_top, chains_bot]; simp [chains]
  · rw [chains_top, chains_bot]; simp [chains_mid]
  · intro m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show m + 3 = (m + 2) + 1 from rfl, chains_top, chains_bot]
    simp [chains_mid]

/-- The weight by part (b) of `comb.order.mobius`. -/
lemma weight (k : ℕ) : mu (bot : Flat k) top = -1 + k := by
  obtain ⟨c0, c1, c2, c3⟩ := counts k
  rw [mu_chains bot top _ (le_max_left _ 3),
    ← sum_subset (range_mono (le_max_right #(Iic (top : Flat k)) 3)) fun m _ hm => by
      rw [c3 m (by simpa using hm)]; simp]
  simp [sum_range_succ, c0, c1, c2]

end Flat

/-! ## Ways up of different length -/

/-- The order `x < a < b < y`, `x < c < y` with `c` comparable with neither `a` nor `b`. -/
inductive Five | x | a | b | c | y
deriving DecidableEq, Fintype

namespace Five
instance : PartialOrder Five where
  le s t := s = x ∨ t = y ∨ s = t ∨ (s = a ∧ t = b)
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
instance : DecidableLE Five := fun s t =>
  inferInstanceAs (Decidable (s = x ∨ t = y ∨ s = t ∨ (s = a ∧ t = b)))
instance : DecidableLT Five := fun _ _ => decidable_of_iff _ lt_iff_le_not_ge.symm
instance : LocallyFiniteOrder Five := Fintype.toLocallyFiniteOrder
instance : LocallyFiniteOrderBot Five :=
  LocallyFiniteOrderBot.ofIic' _ (fun n => univ.filter (· ≤ n)) (by simp)
end Five

/-- comb.chains.eg-workshop. The totals, the weight of a layer, and ways up of different length. -/
theorem workshop :
    -- the totals: hours `g`, workshop `bot`, departments `mid i`, head office `top`
    (∀ g : Flat 3 → ℚ, ∑ u ∈ Iic Flat.bot, g u = 20 → ∑ u ∈ Iic (Flat.mid 0), g u = 40 →
      ∑ u ∈ Iic (Flat.mid 1), g u = 50 → ∑ u ∈ Iic (Flat.mid 2), g u = 60 →
      ∑ u ∈ Iic Flat.top, g u = 140 →
      140 - 40 - 50 - 60 = g Flat.top - 2 * g Flat.bot ∧
      g Flat.top = 140 - 40 - 50 - 60 + 2 * 20 ∧ g Flat.top = 30 ∧ g Flat.bot = 20 ∧
      g (Flat.mid 0) = 20 ∧ g (Flat.mid 1) = 30 ∧ g (Flat.mid 2) = 40) ∧
    (20 + 20 + 30 + 40 + 30 = 140) ∧
    -- the weight, for every `k`
    (∀ k : ℕ, (∀ i j : Fin k, i ≠ j → ¬ Flat.mid i ≤ Flat.mid j) ∧
      chains (Flat.bot : Flat k) 0 Flat.top = 0 ∧ chains (Flat.bot : Flat k) 1 Flat.top = 1 ∧
      chains (Flat.bot : Flat k) 2 Flat.top = k ∧
      (∀ m, 3 ≤ m → chains (Flat.bot : Flat k) m Flat.top = 0) ∧
      mu (Flat.bot : Flat k) Flat.top = -1 + k) ∧
    mu (Flat.bot : Flat 3) Flat.top = 2 ∧
    -- ways up of different length
    ((Five.x < Five.a ∧ Five.a < Five.b ∧ Five.b < Five.y ∧ Five.x < Five.c ∧ Five.c < Five.y ∧
        ¬ Five.a ≤ Five.c ∧ ¬ Five.c ≤ Five.a ∧ ¬ Five.b ≤ Five.c ∧ ¬ Five.c ≤ Five.b) ∧
      chains Five.x 0 Five.y = 0 ∧ chains Five.x 1 Five.y = 1 ∧ chains Five.x 2 Five.y = 3 ∧
      chains Five.x 3 Five.y = 1 ∧ (∀ m, 4 ≤ m → chains Five.x m Five.y = 0) ∧
      mu Five.x Five.y = 1 ∧
      -- two saturated ways up, with three steps and with two
      (Five.x ⋖ Five.a ∧ Five.a ⋖ Five.b ∧ Five.b ⋖ Five.y) ∧ Five.x ⋖ Five.c ∧ Five.c ⋖ Five.y) := by
  refine ⟨?_, by norm_num, fun k => ⟨?_, (Flat.counts k).1, (Flat.counts k).2.1,
    (Flat.counts k).2.2.1, (Flat.counts k).2.2.2, Flat.weight k⟩, ?_, by decide, ?_⟩
  · intro g h0 h1 h2 h3 h4
    simp only [Flat.sum_Iic, Flat.sum, Fin.sum_univ_three] at h0 h1 h2 h3 h4
    simp [Flat.le_def] at h0 h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro i j h; simpa [Flat.le_def] using h
  · rw [Flat.weight]; norm_num
  · have c0 : chains Five.x 0 Five.y = 0 := by decide
    have c1 : chains Five.x 1 Five.y = 1 := by decide
    have c2 : chains Five.x 2 Five.y = 3 := by decide
    have c3 : chains Five.x 3 Five.y = 1 := by decide
    have c4 : chains Five.x 4 Five.y = 0 := by decide
    have many (m : ℕ) (hm : 4 ≤ m) : chains Five.x m Five.y = 0 := by
      rcases hm.eq_or_lt with rfl | hm
      · exact c4
      have v := signed m Five.x Five.y
      rw [vanish m _ _ (le_trans (by decide) hm)] at v
      simpa using v.symm
    refine ⟨c0, c1, c2, c3, many, ?_, ?_⟩
    · rw [mu_chains _ _ 5 (by decide)]
      simp [sum_range_succ, c0, c1, c2, c3, c4]
    · simp only [CovBy]; decide

/-- A chain from `y` to `x` with `m` steps that cannot be refined. -/
inductive Unrefinable {P : Type*} [PartialOrder P] (y : P) : ℕ → P → Prop
  | start : Unrefinable y 0 y
  | step {m : ℕ} {z x : P} : Unrefinable y m z → z ⋖ x → Unrefinable y (m + 1) x

lemma two_steps {m : ℕ} : Unrefinable (Flat.bot : Flat 3) m Flat.top ↔ m = 2 := by
  have cbot (z : Flat 3) : ¬ z ⋖ Flat.bot := by
    rintro ⟨h, _⟩; revert h; cases z <;> simp [lt_iff_le_not_ge, Flat.le_def]
  have cmid (z : Flat 3) (i : Fin 3) : z ⋖ Flat.mid i ↔ z = Flat.bot := by
    simp only [CovBy, lt_iff_le_not_ge]; revert z i; simp only [(Flat.equiv 3).symm.forall_congr_left]; decide
  have ctop (z : Flat 3) : z ⋖ Flat.top ↔ ∃ i, z = Flat.mid i := by
    simp only [CovBy, lt_iff_le_not_ge]; revert z; decide
  constructor
  · intro h
    cases h with
    | step h c =>
      obtain ⟨i, rfl⟩ := (ctop _).mp c
      cases h with
      | step h c =>
        obtain rfl := (cmid _ i).mp c
        cases h with
        | start => rfl
        | step h c => exact (cbot _ c).elim
  · rintro rfl
    exact .step (.step .start ((cmid _ 0).mpr rfl)) ((ctop _).mpr ⟨0, rfl⟩)

/-- comb.chains.false-level-signs.witness. The layer of three elements refutes the claim; the
second paragraph on subsets and on `k` elements between. -/
theorem levelSigns :
    (¬ ∀ (P : Type) [PartialOrder P] [Fintype P] [LocallyFiniteOrder P] [LocallyFiniteOrderBot P]
      [DecidableEq P] [DecidableLE P] (y x : P) (k : ℕ), y ≤ x →
      (∀ m, Unrefinable y m x → m = k) → mu y x = (-1) ^ k) ∧
    (∀ m, Unrefinable (Flat.bot : Flat 3) m Flat.top ↔ m = 2) ∧
    mu (Flat.bot : Flat 3) Flat.top = 2 ∧ (-1 : ℤ) ^ 2 = 1 ∧
    -- subsets
    (∀ (α : Type) [DecidableEq α] (s t : Finset α), s ⊆ t → mu s t = (-1) ^ (#t - #s)) ∧
    (∀ (α : Type) [DecidableEq α] (s t : Finset α), s ⊆ t → #t = #s + 2 → #(Ioo s t) = 2) ∧
    -- `k` elements between
    (∀ k : ℕ, mu (Flat.bot : Flat k) Flat.bot + k * (-1) + mu (Flat.bot : Flat k) Flat.top = 0 ∧
      (∀ i : Fin k, mu Flat.bot (Flat.mid i) = -1) ∧
      mu (Flat.bot : Flat k) Flat.top = k - 1 ∧
      (mu (Flat.bot : Flat k) Flat.top = 1 ↔ k = 2)) := by
  have w : mu (Flat.bot : Flat 3) Flat.top = 2 := by rw [Flat.weight]; norm_num
  refine ⟨?_, fun m => two_steps, w, by norm_num, ?_, ?_, ?_⟩
  · intro h
    have := h (Flat 3) Flat.bot Flat.top 2 (.inl rfl) fun m => two_steps.mp
    rw [w] at this
    norm_num at this
  · intro α _ s t h
    rw [row_unique s (fun c => (-1) ^ #(c \ s)) (fun x hx => subsets s x hx) t h,
      card_sdiff_of_subset h]
  · intro α _ s t h e
    rw [card_Ioo_finset h, e]; simp
  · intro k
    have m (i : Fin k) : mu Flat.bot (Flat.mid i) = -1 := by
      have r := mu_row (show (Flat.bot : Flat k) ≤ Flat.mid i from .inl rfl)
      rw [Flat.sum_Icc, Flat.sum] at r
      simp [Flat.le_def] at r
      linarith
    have r := mu_row (show (Flat.bot : Flat k) ≤ Flat.top from .inl rfl)
    rw [Flat.sum_Icc, Flat.sum] at r
    simp [Flat.le_def, m] at r
    refine ⟨by rw [mu_self]; linarith, m, by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have : (k : ℤ) = 2 := by linarith
      exact_mod_cast this
    · subst h; push_cast at r; linarith

/-! ## Whole numbers -/

section Numbers
open PowerSeries

lemma convolution {R : Type*} [CommRing R] (a b : ℕ → R) (i j : ℕ) (h : i ≤ j) :
    ∑ k ∈ Icc i j, a (k - i) * b (j - k) = coeff (j - i) (mk a * mk b) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply sum_nbij' (fun r => i + r) (fun k => k - i)
  · intro r hr; have := mem_range.mp hr; exact mem_Icc.mpr (by omega)
  · intro k hk; have := mem_Icc.mp hk; exact mem_range.mpr (by omega)
  · intro r _; omega
  · intro k hk; have := mem_Icc.mp hk; omega
  · intro r hr
    have := mem_range.mp hr
    simp only [coeff_mk]
    congr 2 <;> omega

/-- comb.chains.numbers.proof. The coefficients of a product, and `(1 - X)(1 + X + ⋯) = 1`. -/
theorem numbers :
    (∀ (R : Type*) [CommRing R] (a b : ℕ → R) (i j : ℕ), i ≤ j →
      ∑ k ∈ Icc i j, a (k - i) * b (j - k) = coeff (j - i) (mk a * mk b)) ∧
    (∀ i : ℕ, mu i i = 1 ∧ mu i (i + 1) = -1 ∧ ∀ j, i + 2 ≤ j → mu i j = 0) ∧
    (∀ (A : Type*) [AddCommGroup A] (f g : ℕ → A), (∀ n, f n = ∑ k ∈ Iic n, g k) ↔
      g 0 = f 0 ∧ ∀ n, 1 ≤ n → g n = f n - f (n - 1)) := by
  refine ⟨fun R _ a b i j h => convolution a b i j h, ?_⟩
  let a : ℕ → ℤ := fun n => if n = 0 then 1 else if n = 1 then -1 else 0
  have sa : mk a = 1 - X := by
    ext n
    rcases n with _ | _ | n <;> simp [a, coeff_X, coeff_one]
  have prod : mk a * mk (fun _ => (1 : ℤ)) = 1 := by
    rw [sa, mul_comm]; exact mk_one_mul_one_sub_eq_one ℤ
  have value (i j : ℕ) (h : i ≤ j) : mu i j = a (j - i) := by
    refine row_unique i (fun j => a (j - i)) (fun x hx => ?_) j h
    have c := convolution a (fun _ => 1) i x hx
    simp only [mul_one] at c
    rw [c, prod, coeff_one]
    exact if_congr (by omega) rfl rfl
  have v1 (i : ℕ) : mu i (i + 1) = -1 := by rw [value _ _ (by omega)]; simp [a]
  have v2 (i j : ℕ) (h : i + 2 ≤ j) : mu i j = 0 := by
    rw [value _ _ (by omega)]; simp only [a]; split_ifs <;> omega
  refine ⟨fun i => ⟨mu_self i, v1 i, v2 i⟩, fun A _ f g => ?_⟩
  rw [invert]
  have last (n : ℕ) : ∑ y ∈ Iic (n + 1), mu y (n + 1) • f y = f (n + 1) - f n := by
    rw [← sum_subset (s₁ := {n, n + 1}) (by intro; simp; omega) fun y hy hn => by
      simp at hy hn; rw [v2 _ _ (by omega), zero_smul], sum_pair (by omega), v1, mu_self]
    simp [sub_eq_neg_add]
  have first : ∑ y ∈ Iic 0, mu y 0 • f y = f 0 := by
    rw [show Iic 0 = {0} by ext; simp, sum_singleton, mu_self, one_smul]
  constructor
  · intro h
    refine ⟨by rw [h 0, first], fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [h, last]; rfl
  · rintro ⟨h0, h⟩ (_ | n)
    · rw [first, h0]
    · rw [last, h _ (by omega)]; rfl

end Numbers

/-! ## Every whole number is a weight -/

/-- A least and a greatest element, and two layers with `k` and `l` elements between them. -/
inductive Two (k l : ℕ) | bot | low (i : Fin k) | high (i : Fin l) | top
deriving DecidableEq

namespace Two
variable {k l : ℕ}

def equiv (k l : ℕ) : Option (Option (Fin k ⊕ Fin l)) ≃ Two k l where
  toFun | none => bot | some none => top | some (some (.inl i)) => low i
        | some (some (.inr i)) => high i
  invFun | bot => none | top => some none | low i => some (some (.inl i))
         | high i => some (some (.inr i))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance : Fintype (Two k l) := Fintype.ofEquiv _ (equiv k l)

/-- Every element of the first layer lies below every element of the second. -/
def below : Two k l → Two k l → Prop
  | bot, _ => True
  | _, top => True
  | low i, low j => i = j
  | low _, high _ => True
  | high i, high j => i = j
  | _, _ => False

instance : PartialOrder (Two k l) where
  le := below
  le_refl := by rintro (_ | _ | _ | _) <;> simp [below]
  le_trans := by rintro (_ | _ | _ | _) (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [below] <;> grind
  le_antisymm := by rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [below] <;> grind

lemma le_def (x y : Two k l) : x ≤ y ↔ below x y := Iff.rfl
noncomputable instance : DecidableLE (Two k l) := Classical.decRel _
noncomputable instance : DecidableLT (Two k l) := Classical.decRel _
noncomputable instance : LocallyFiniteOrder (Two k l) := Fintype.toLocallyFiniteOrder
noncomputable instance : LocallyFiniteOrderBot (Two k l) :=
  LocallyFiniteOrderBot.ofIic' _ (fun n => univ.filter (· ≤ n)) (by simp)

lemma sum_Icc {M : Type*} [AddCommMonoid M] (f : Two k l → M) (y x : Two k l) :
    ∑ z ∈ Icc y x, f z = (if y ≤ bot ∧ bot ≤ x then f bot else 0) +
      ((if y ≤ top ∧ top ≤ x then f top else 0) +
      (∑ i, (if y ≤ low i ∧ low i ≤ x then f (low i) else 0) +
       ∑ i, if y ≤ high i ∧ high i ≤ x then f (high i) else 0)) := by
  rw [sum_congr (show Icc y x = univ.filter (fun z => y ≤ z ∧ z ≤ x) by ext; simp) fun _ _ => rfl,
    sum_filter, ← (equiv k l).sum_comp]
  simp only [Fintype.sum_option, Fintype.sum_sum_type]
  rfl

/-- The values from the bottom: `1`, `-1`, `k - 1` and `-(k - 1)(l - 1)`. -/
lemma values : (∀ i : Fin k, mu (bot : Two k l) (low i) = -1) ∧
    (∀ i : Fin l, mu (bot : Two k l) (high i) = k - 1) ∧
    mu (bot : Two k l) top = -((k - 1) * (l - 1)) := by
  have a (i : Fin k) : mu (bot : Two k l) (low i) = -1 := by
    have r := mu_row (show (bot : Two k l) ≤ low i from trivial)
    rw [sum_Icc] at r
    simp [le_def, below] at r
    linarith
  have b (i : Fin l) : mu (bot : Two k l) (high i) = k - 1 := by
    have r := mu_row (show (bot : Two k l) ≤ high i from trivial)
    rw [sum_Icc] at r
    simp [le_def, below, a] at r
    linarith
  have r := mu_row (show (bot : Two k l) ≤ top from trivial)
  rw [sum_Icc] at r
  simp [le_def, below, a, b] at r
  exact ⟨a, b, by linarith⟩

end Two

section Firm
variable {P : Type*} [PartialOrder P] [Fintype P] [LocallyFiniteOrder P] [LocallyFiniteOrderBot P]
  [DecidableEq P] [DecidableLE P]

/-- The weights are unique, since the hours can be any numbers. -/
lemma weights_unique (x : P) (w : P → ℤ)
    (h : ∀ g : P → ℤ, g x = ∑ y, w y * ∑ z ∈ Iic y, g z) (y : P) : w y = mu y x := by
  let f : P → ℤ := Pi.single y 1
  let g : P → ℤ := fun x => ∑ z ∈ Iic x, mu z x • f z
  have e := (invert f g).mpr fun _ => rfl
  have q := h g
  simp only [← e] at q
  have r : g x = mu y x := by
    simp only [g, f, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_Iic]
    split_ifs with l
    · rfl
    · exact (mu_not_le l).symm
  rw [r] at q
  simpa [f, Pi.single_apply] using q.symm

omit [Fintype P] [LocallyFiniteOrder P] [LocallyFiniteOrderBot P] [DecidableEq P]
  [DecidableLE P] in
/-- Every unit below `x` is at or below exactly one unit that reports directly to `x`. -/
lemma one_report (r : P) (boss : P → P) (other : ∀ y, y ≠ r → boss y ≠ y)
    (hle : ∀ y x, y ≤ x ↔ Relation.ReflTransGen (fun a b => a ≠ r ∧ boss a = b) y x)
    {y x : P} (h : y < x) : ∃! z, (z ≠ r ∧ boss z = x) ∧ y ≤ z := by
  have uni : Relator.RightUnique (fun a b => a ≠ r ∧ boss a = b) :=
    fun _ _ _ h k => h.2.symm.trans k.2
  -- a report `u` of `x` that lies strictly below a report `v` has its boss `x` at or below `v`
  have key {u v : P} (hu : u ≠ r ∧ boss u = x) (hv : v ≠ r ∧ boss v = x) (l : u ≤ v) : u = v := by
    rcases Relation.ReflTransGen.cases_head ((hle _ _).mp l) with e | ⟨c, s, t⟩
    · exact e
    · have a : x ≤ v := by rw [← hu.2, s.2]; exact (hle _ _).mpr t
      have b : v ≤ x := (hle _ _).mpr (.single hv)
      exact (other v hv.1 (hv.2.trans (le_antisymm a b))).elim
  rcases Relation.ReflTransGen.cases_tail ((hle _ _).mp h.le) with e | ⟨z, hy, hz⟩
  · exact (h.ne e.symm).elim
  refine ⟨z, ⟨hz, (hle _ _).mpr hy⟩, ?_⟩
  rintro z' ⟨hz', hy'⟩
  rcases Relation.ReflTransGen.total_of_right_unique uni hy ((hle _ _).mp hy') with t | t
  · exact (key hz hz' ((hle _ _).mpr t)).symm
  · exact key hz' hz ((hle _ _).mpr t)

omit [LocallyFiniteOrder P] [DecidableLE P] in
/-- The hours of `x` are its total minus the totals of its direct reports. -/
lemma firm (r : P) (boss : P → P) (other : ∀ y, y ≠ r → boss y ≠ y)
    (hle : ∀ y x, y ≤ x ↔ Relation.ReflTransGen (fun a b => a ≠ r ∧ boss a = b) y x)
    (x : P) (g : P → ℤ) :
    g x = ∑ z ∈ Iic x, g z - ∑ y with y ≠ r ∧ boss y = x, ∑ z ∈ Iic y, g z := by
  have once : ∑ y with y ≠ r ∧ boss y = x, ∑ z ∈ Iic y, g z = ∑ z ∈ Iio x, g z := by
    have dis : Set.PairwiseDisjoint (↑(univ.filter fun y => y ≠ r ∧ boss y = x)) (Iic : P → _) := by
      intro u hu v hv n
      refine disjoint_left.mpr fun z a b => n ?_
      have hu' : u ≠ r ∧ boss u = x := by simpa using hu
      have hv' : v ≠ r ∧ boss v = x := by simpa using hv
      have l : u < x := lt_of_le_of_ne ((hle _ _).mpr (.single hu'))
        fun e => other u hu'.1 (hu'.2.trans e.symm)
      exact (one_report r boss other hle ((mem_Iic.mp a).trans_lt l)).unique
        ⟨hu', mem_Iic.mp a⟩ ⟨hv', mem_Iic.mp b⟩
    rw [← sum_biUnion dis]
    refine sum_congr ?_ fun _ _ => rfl
    ext z
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨u, hu, l⟩
      exact l.trans_lt (lt_of_le_of_ne ((hle _ _).mpr (.single hu))
        fun e => other u hu.1 (hu.2.trans e.symm))
    · intro h
      obtain ⟨u, ⟨hu, l⟩, -⟩ := one_report r boss other hle h
      exact ⟨u, hu, l⟩
  rw [once, ← insert_Iio, sum_insert (by simp)]
  ring

end Firm

/-- x.comb.chains.every-number.solution. Weights in a tree of reports, and orders with a
prescribed weight. -/
theorem everyNumber :
    -- (a) `boss y` is the unit to which `y ≠ r` reports, and `r` is the head office
    (∀ (P : Type*) [PartialOrder P] [Fintype P] [LocallyFiniteOrder P] [LocallyFiniteOrderBot P]
      [DecidableEq P] [DecidableLE P] (r : P) (boss : P → P), (∀ y, y ≠ r → boss y ≠ y) →
      (∀ y x, y ≤ x ↔ Relation.ReflTransGen (fun a b => a ≠ r ∧ boss a = b) y x) → ∀ x : P,
      (∀ y, y < x → ∃! z, (z ≠ r ∧ boss z = x) ∧ y ≤ z) ∧
      (∀ g : P → ℤ, g x = ∑ z ∈ Iic x, g z - ∑ y with y ≠ r ∧ boss y = x, ∑ z ∈ Iic y, g z) ∧
      ∀ w : P → ℤ, (∀ g : P → ℤ, g x = ∑ y, w y * ∑ z ∈ Iic y, g z) ↔
        ∀ y, w y = if y = x then 1 else if y ≠ r ∧ boss y = x then -1 else 0) ∧
    -- (b)
    (∀ c : ℤ, -1 ≤ c → (Flat.bot : Flat (c + 1).toNat) ≠ Flat.top ∧
      (∀ z : Flat (c + 1).toNat, Flat.bot ≤ z ∧ z ≤ Flat.top) ∧
      mu (Flat.bot : Flat (c + 1).toNat) Flat.top = c) ∧
    (∀ k l : ℕ, (∀ i : Fin k, mu (Two.bot : Two k l) (Two.low i) = -1) ∧
      (∀ i : Fin l, mu (Two.bot : Two k l) (Two.high i) = k - 1) ∧
      mu (Two.bot : Two k l) Two.top = -((k - 1) * (l - 1))) ∧
    (∀ c : ℤ, c ≤ -1 → (Two.bot : Two (1 - c).toNat 2) ≠ Two.top ∧
      (∀ z : Two (1 - c).toNat 2, Two.bot ≤ z ∧ z ≤ Two.top) ∧
      mu (Two.bot : Two (1 - c).toNat 2) Two.top = c) := by
  refine ⟨?_, ?_, fun k l => Two.values, ?_⟩
  · intro P _ _ _ _ _ _ r boss other hle x
    have f := firm r boss other hle x
    refine ⟨fun y h => one_report r boss other hle h, f, ?_⟩
    let v : P → ℤ := fun y => if y = x then 1 else if y ≠ r ∧ boss y = x then -1 else 0
    have hv (g : P → ℤ) : g x = ∑ y, v y * ∑ z ∈ Iic y, g z := by
      have split (y : P) : v y * ∑ z ∈ Iic y, g z = (if y = x then ∑ z ∈ Iic y, g z else 0)
          - if y ≠ r ∧ boss y = x then ∑ z ∈ Iic y, g z else 0 := by
        by_cases e : y = x
        · subst e
          have : ¬ (y ≠ r ∧ boss y = y) := fun h => other y h.1 h.2
          simp [v, this]
        · by_cases b : y ≠ r ∧ boss y = x <;> simp [v, e, b]
      rw [sum_congr rfl fun y _ => split y, sum_sub_distrib, ← sum_filter, ← sum_filter]
      simpa [filter_eq'] using f g
    intro w
    constructor
    · intro h y
      rw [weights_unique x w h y, ← weights_unique x v hv y]
    · intro h g
      rw [hv g]
      exact sum_congr rfl fun y _ => by rw [h y]
  · intro c hc
    refine ⟨by simp, fun z => ⟨.inl rfl, .inr (.inl rfl)⟩, ?_⟩
    rw [Flat.weight, Int.toNat_of_nonneg (by omega)]; ring
  · intro c hc
    refine ⟨by simp, fun z => ⟨trivial, by cases z <;> trivial⟩, ?_⟩
    rw [Two.values.2.2, Int.toNat_of_nonneg (by omega)]; push_cast; ring

/-! ## Sets with a common core -/

lemma by_size {n : ℕ} (f : Finset (Fin n) → ℤ) :
    ∑ I, f I = f ∅ + ∑ i, f {i} + ∑ I with 2 ≤ #I, f I := by
  have a := sum_filter_add_sum_filter_not univ (fun I : Finset (Fin n) => 2 ≤ #I) f
  have b := sum_filter_add_sum_filter_not (univ.filter fun I : Finset (Fin n) => ¬ 2 ≤ #I)
    (fun I => #I = 1) f
  have c : (univ.filter fun I : Finset (Fin n) => ¬ 2 ≤ #I).filter (fun I => #I = 1)
      = univ.map ⟨singleton, singleton_injective⟩ := by
    ext I
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨x, rfl⟩ := card_eq_one.mp h
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      simp
  have d : (univ.filter fun I : Finset (Fin n) => ¬ 2 ≤ #I).filter (fun I => ¬ #I = 1) = {∅} := by
    ext I; simp only [mem_filter, mem_univ, true_and, mem_singleton, ← card_eq_zero]; omega
  rw [c, d, sum_map, sum_singleton] at b
  simp only [Function.Embedding.coeFn_mk] at b
  linarith

/-- x.comb.chains.common-core.solution. Inclusion and exclusion with a common core, and the same
number as a weight in an order of `n + 2` places. -/
theorem commonCore {α : Type*} [DecidableEq α] {n : ℕ} (hn : 2 ≤ n) (X D : Finset α)
    (A : Fin n → Finset α) (hA : ∀ i, A i ⊆ X) (hD : ∀ i j, i ≠ j → A i ∩ A j = D) :
    -- the answer
    (#{x ∈ X | ∀ i, x ∉ A i} : ℤ) = #X - ∑ i, (#(A i) : ℤ) + (n - 1) * #D ∧
    (∀ I : Finset (Fin n), 2 ≤ #I → {x ∈ X | ∀ i ∈ I, x ∈ A i} = D) ∧
    #{I : Finset (Fin n) | 2 ≤ #I} = 2 ^ n - n - 1 ∧
    ∑ I : Finset (Fin n) with 2 ≤ #I, (-1 : ℤ) ^ #I = n - 1 ∧
    ∑ I : Finset (Fin n) with 2 ≤ #I, (-1 : ℤ) ^ #I * #{x ∈ X | ∀ i ∈ I, x ∈ A i}
      = (n - 1) * #D ∧
    -- the order of the places `D`, `A i`, `X`, with the sizes of the sets as totals
    ∃ place : α → Flat n,
      (∀ x ∈ X, (place x = Flat.bot ↔ x ∈ D) ∧ (∀ i, place x = Flat.mid i ↔ x ∈ A i ∧ x ∉ D) ∧
        (place x = Flat.top ↔ ∀ i, x ∉ A i)) ∧
      #{x ∈ X | place x ≤ Flat.bot} = #D ∧ (∀ i, #{x ∈ X | place x ≤ Flat.mid i} = #(A i)) ∧
      #{x ∈ X | place x ≤ Flat.top} = #X ∧
      (#{x ∈ X | place x = Flat.top} : ℤ) =
        ∑ q, mu q Flat.top * (#{x ∈ X | place x ≤ q} : ℤ) ∧
      mu (Flat.bot : Flat n) Flat.top = n - 1 := by
  have core (i : Fin n) : D ⊆ A i := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← hD i j hj.symm]; exact inter_subset_left
  have big (I : Finset (Fin n)) (h : 2 ≤ #I) : {x ∈ X | ∀ i ∈ I, x ∈ A i} = D := by
    obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp h
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨-, h⟩
      rw [← hD i j ne]; exact mem_inter.mpr ⟨h i hi, h j hj⟩
    · exact fun h => ⟨hA i (core i h), fun k _ => core k h⟩
  -- the signs of all `I` add up to `0`
  have signs : ∑ I : Finset (Fin n) with 2 ≤ #I, (-1 : ℤ) ^ #I = n - 1 := by
    have all := parity (univ : Finset (Fin n))
    have ne : (univ : Finset (Fin n)) ≠ ∅ := by
      rw [ne_empty_iff_nonempty]; exact ⟨⟨0, by omega⟩, mem_univ _⟩
    rw [powerset_univ, ite_eq_right ne, by_size] at all
    simp at all
    linarith
  have number : #{I : Finset (Fin n) | 2 ≤ #I} = 2 ^ n - n - 1 := by
    have all := by_size (n := n) fun _ => 1
    simp at all
    have : (2 ^ n : ℤ) = 1 + n + #{I : Finset (Fin n) | 2 ≤ #I} := by simpa using all
    have : 2 ^ n = 1 + n + #{I : Finset (Fin n) | 2 ≤ #I} := by exact_mod_cast this
    omega
  have together : ∑ I : Finset (Fin n) with 2 ≤ #I,
      (-1 : ℤ) ^ #I * #{x ∈ X | ∀ i ∈ I, x ∈ A i} = (n - 1) * #D := by
    rw [sum_congr rfl fun I hI => by rw [big I (mem_filter.mp hI).2], ← sum_mul, signs]
  refine ⟨?_, big, number, signs, together, ?_⟩
  · -- step 1
    have ie := Counting.Signs.singleElements X univ A
    have av (x : α) : Counting.Signs.avoids univ A x ↔ ∀ i, x ∉ A i := by
      simp [Counting.Signs.avoids]
    simp only [Counting.Signs.formula, powerset_univ, av, Counting.Signs.inside] at ie
    have one (i : Fin n) : {x ∈ X | x ∈ A i} = A i := by
      ext x; simpa using fun h => hA i h
    have goal : (#{x ∈ X | ∀ i, x ∉ A i} : ℤ) =
        ∑ I : Finset (Fin n), (-1 : ℤ) ^ #I * #{x ∈ X | ∀ i ∈ I, x ∈ A i} := by
      convert ie
      rfl
    rw [goal, by_size, together]
    simp [one]
    ring
  · -- step 2
    classical
    let place : α → Flat n := fun x =>
      if x ∈ D then Flat.bot else if h : ∃ i, x ∈ A i then Flat.mid h.choose else Flat.top
    have pb (x) : place x = Flat.bot ↔ x ∈ D := by
      simp only [place]; split_ifs <;> simp_all
    have pm (x) (i) : place x = Flat.mid i ↔ x ∈ A i ∧ x ∉ D := by
      simp only [place]
      split_ifs with h1 h2
      · simp [h1]
      · simp only [Flat.mid.injEq, h1, not_false_eq_true, and_true]
        refine ⟨fun e => e ▸ h2.choose_spec, fun hi => ?_⟩
        by_contra ne
        exact h1 (hD _ _ ne ▸ mem_inter.mpr ⟨h2.choose_spec, hi⟩)
      · simp only [false_iff]; exact fun h => h2 ⟨i, h.1⟩
    have pt (x) : place x = Flat.top ↔ ∀ i, x ∉ A i := by
      simp only [place]
      split_ifs with h1 h2
      · simpa using ⟨⟨0, by omega⟩, core _ h1⟩
      · simpa using h2
      · simpa using h2
    refine ⟨place, fun x _ => ⟨pb x, pm x, pt x⟩, ?_, ?_, ?_, ?_, ?_⟩
    · congr 1; ext x
      simp only [mem_filter, Flat.le_def, reduceCtorEq, false_or, pb, or_self]
      exact ⟨fun h => h.2, fun h => ⟨hA ⟨0, by omega⟩ (core _ h), h⟩⟩
    · intro i; congr 1; ext x
      simp only [mem_filter, Flat.le_def, reduceCtorEq, false_or, pb, pm]
      constructor
      · rintro ⟨-, h | h⟩
        · exact core i h
        · exact h.1
      · intro h; exact ⟨hA i h, by tauto⟩
    · congr 1; ext x; simp [Flat.le_def]
    · -- each element belongs to one place: sort by places, then invert
      have total (q : Flat n) : (#{x ∈ X | place x ≤ q} : ℤ) =
          ∑ p ∈ Iic q, (#{x ∈ X | place x = p} : ℤ) := by
        rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (f := place) (t := Iic q)
          (fun x hx => by simpa using (mem_filter.mp hx).2)]
        congr 1
        refine sum_congr rfl fun p hp => ?_
        rw [filter_filter]
        congr 1; ext x
        simp only [mem_filter]
        constructor
        · rintro ⟨a, -, b⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨a, b ▸ mem_Iic.mp hp, b⟩
      have inv := (invert _ _).mp total Flat.top
      rw [inv]
      refine (sum_congr (by ext z; simp [Flat.le_def]) fun _ _ => by simp)
    · rw [Flat.weight]; ring

end Arche.Lessons.Next.N7Chains.Weights
