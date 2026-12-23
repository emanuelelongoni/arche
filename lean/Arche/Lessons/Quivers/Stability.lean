import Arche.Lessons.Quivers.Levels

/-! Bar codes are stable: on the way `(1 - t) f + t g` the bars are matched between two changes of
the order, and the matchings are put together. -/

namespace Arche.Lessons.Quivers.Stability

open Finset Homology Reduction Ranks IntervalOrder Levels

universe u
variable {W : Type} [LinearOrder W]

/-- The ends of two bars differ by at most `δ`; an end `∞` is only close to `∞`. -/
def Close (δ : ℝ) (a b : Br) : Prop :=
  |a.1 - b.1| ≤ δ ∧ ((a.2 = ⊤ ∧ b.2 = ⊤) ∨
    ∃ p q : ℝ, a.2 = (p : WithTop ℝ) ∧ b.2 = (q : WithTop ℝ) ∧ |p - q| ≤ δ)

/-- The bar has at most the length `2 δ`. -/
def Short (δ : ℝ) (a : Br) : Prop := ∃ p : ℝ, a.2 = (p : WithTop ℝ) ∧ p - a.1 ≤ 2 * δ

/-- Some bars of `A` are matched with bars of `B` that are close, and the others are short. -/
inductive Match (δ : ℝ) : Multiset Br → Multiset Br → Prop
  | nil : Match δ 0 0
  | pair {a b : Br} {A B : Multiset Br} : Close δ a b → Match δ A B → Match δ (a ::ₘ A) (b ::ₘ B)
  | left {a : Br} {A B : Multiset Br} : Short δ a → Match δ A B → Match δ (a ::ₘ A) B
  | right {b : Br} {A B : Multiset Br} : Short δ b → Match δ A B → Match δ A (b ::ₘ B)

/-- The same with explicit families: the pairs `M` and the rests `U` and `V`. -/
lemma Match.explicit {δ : ℝ} {A B : Multiset Br} (h : Match δ A B) :
    ∃ (M : Multiset (Br × Br)) (U V : Multiset Br), A = M.map Prod.fst + U ∧
      B = M.map Prod.snd + V ∧ (∀ p ∈ M, Close δ p.1 p.2) ∧ (∀ a ∈ U, Short δ a) ∧
      ∀ b ∈ V, Short δ b := by
  induction h with
  | nil => exact ⟨0, 0, 0, by simp⟩
  | @pair a b A B hab _ ih =>
    obtain ⟨M, U, V, rfl, rfl, h1, h2, h3⟩ := ih
    refine ⟨(a, b) ::ₘ M, U, V, by simp, by simp, fun p hp => ?_, h2, h3⟩
    rcases Multiset.mem_cons.1 hp with rfl | hp
    exacts [hab, h1 p hp]
  | @left a A B ha _ ih =>
    obtain ⟨M, U, V, rfl, rfl, h1, h2, h3⟩ := ih
    refine ⟨M, a ::ₘ U, V, by simp, rfl, h1, fun p hp => ?_, h3⟩
    rcases Multiset.mem_cons.1 hp with rfl | hp
    exacts [ha, h2 p hp]
  | @right b A B hb _ ih =>
    obtain ⟨M, U, V, rfl, rfl, h1, h2, h3⟩ := ih
    refine ⟨M, U, b ::ₘ V, rfl, by simp, h1, h2, fun p hp => ?_⟩
    rcases Multiset.mem_cons.1 hp with rfl | hp
    exacts [hb, h3 p hp]

lemma Close.trans {δ δ' : ℝ} {a b c : Br} (h : Close δ a b) (h' : Close δ' b c) :
    Close (δ + δ') a c := by
  refine ⟨(abs_sub_le _ _ _).trans (add_le_add h.1 h'.1), ?_⟩
  rcases h.2 with ⟨h1, h2⟩ | ⟨p, q, h1, h2, h3⟩ <;>
    rcases h'.2 with ⟨h4, h5⟩ | ⟨p', q', h4, h5, h6⟩
  · exact .inl ⟨h1, h5⟩
  · rw [h2] at h4; exact absurd h4 WithTop.top_ne_coe
  · rw [h2] at h4; exact absurd h4 WithTop.coe_ne_top
  · rw [h2, WithTop.coe_inj] at h4
    subst h4
    exact .inr ⟨p, q', h1, h5, (abs_sub_le _ _ _).trans (add_le_add h3 h6)⟩

lemma Short.mono {δ δ' : ℝ} {a : Br} (h : Short δ a) (hd : δ ≤ δ') : Short δ' a := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h1, by linarith⟩

/-- A bar that is matched with a short one had a bounded length at the beginning. -/
lemma Short.close {δ δ' : ℝ} {a b : Br} (h : Close δ a b) (h' : Short δ' b) :
    Short (δ + δ') a := by
  obtain ⟨p, h1, h2⟩ := h'
  rcases h.2 with ⟨-, h4⟩ | ⟨q, p', h4, h5, h6⟩
  · rw [h1] at h4; exact absurd h4 WithTop.coe_ne_top
  · rw [h1, WithTop.coe_inj] at h5
    subst h5
    have h7 := abs_le.1 h.1
    have h8 := abs_le.1 h6
    exact ⟨q, h4, by linarith [h7.1, h8.2]⟩

lemma Close.symm {δ : ℝ} {a b : Br} (h : Close δ a b) : Close δ b a := by
  refine ⟨by rw [abs_sub_comm]; exact h.1, ?_⟩
  rcases h.2 with ⟨h1, h2⟩ | ⟨p, q, h1, h2, h3⟩
  · exact .inl ⟨h2, h1⟩
  · exact .inr ⟨q, p, h2, h1, by rwa [abs_sub_comm]⟩

/-- Follow one bar of the first family. -/
lemma Match.follow {δ : ℝ} {b : Br} {B C D : Multiset Br} (h : Match δ D C) (hD : D = b ::ₘ B) :
    (∃ c C', C = c ::ₘ C' ∧ Close δ b c ∧ Match δ B C') ∨ (Short δ b ∧ Match δ B C) := by
  induction h generalizing B with
  | nil => exact absurd hD.symm (Multiset.cons_ne_zero)
  | @pair a c A C hac hAC ih =>
    rcases Multiset.cons_eq_cons.1 hD with ⟨rfl, rfl⟩ | ⟨-, T, rfl, rfl⟩
    · exact .inl ⟨c, C, rfl, hac, hAC⟩
    · rcases ih rfl with ⟨c', C', rfl, h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨c', c ::ₘ C', Multiset.cons_swap _ _ _, h1, .pair hac h2⟩
      · exact .inr ⟨h1, .pair hac h2⟩
  | @left a A C ha hAC ih =>
    rcases Multiset.cons_eq_cons.1 hD with ⟨rfl, rfl⟩ | ⟨-, T, rfl, rfl⟩
    · exact .inr ⟨ha, hAC⟩
    · rcases ih rfl with ⟨c', C', rfl, h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨c', C', rfl, h1, .left ha h2⟩
      · exact .inr ⟨h1, .left ha h2⟩
  | @right c A C hc hAC ih =>
    rcases ih hD with ⟨c', C', rfl, h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨c', c ::ₘ C', Multiset.cons_swap _ _ _, h1, .right hc h2⟩
    · exact .inr ⟨h1, .right hc h2⟩

/-- Two matchings can be put together. -/
lemma Match.trans {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {A B C : Multiset Br}
    (h : Match δ A B) (h' : Match δ' B C) : Match (δ + δ') A C := by
  induction h generalizing C with
  | nil =>
    generalize hB : (0 : Multiset Br) = B at h'
    induction h' with
    | nil => exact .nil
    | pair _ _ _ => exact absurd hB.symm Multiset.cons_ne_zero
    | left _ _ _ => exact absurd hB.symm Multiset.cons_ne_zero
    | right hc _ ih => exact .right (hc.mono (by linarith)) (ih hB)
  | pair hab _ ih =>
    rcases h'.follow rfl with ⟨c, C', rfl, h1, h2⟩ | ⟨h1, h2⟩
    · exact .pair (hab.trans h1) (ih h2)
    · exact .left (Short.close hab h1) (ih h2)
  | left ha _ ih => exact .left (ha.mono (by linarith)) (ih h')
  | right hb _ ih =>
    rcases h'.follow rfl with ⟨c, C', rfl, h1, h2⟩ | ⟨h1, h2⟩
    · exact .right (by rw [add_comm]; exact Short.close h1.symm hb) (ih h2)
    · exact ih h2

/-! ### Step 2: between two changes of the order -/

variable {K : Type u} [Field K] {X : Finset (Finset W)}

/-- If one order fits to both functions, the bars of the same pairs of simplices are matched. -/
lemma match_of_fits {f g : Finset W → ℝ} {δ : ℝ} (hfg : ∀ t ∈ X, |f t - g t| ≤ δ) {N : ℕ}
    {σ : Fin N → Finset W} (hf : Fits X f σ) (hg : Fits X g σ) {B C : Multiset Br}
    (hB : IsBarcode K X f B) (hC : IsBarcode K X g C) : Match δ B C := by
  classical
  obtain ⟨r, lo, hi, h1, h2⟩ := (Interval.interval_decomposition up_line).2.2
    (homRep K (stage σ) (stage_mono σ))
  rw [barcode_unique hB ⟨N, σ, r, lo, hi, hf, h1, h2, rfl⟩,
    barcode_unique hC ⟨N, σ, r, lo, hi, hg, h1, h2, rfl⟩]
  have hσ (i : Fin N) : |f (σ i) - g (σ i)| ≤ δ := hfg _ ((hf.mem _).2 ⟨i, rfl⟩)
  generalize (univ : Finset (Fin r)).val = s
  induction s using Multiset.induction_on with
  | empty => exact .nil
  | cons x s ih =>
    have hclose : Close δ (bar f σ (lo x) (hi x)) (bar g σ (lo x) (hi x)) := by
      refine ⟨hσ _, ?_⟩
      by_cases hN : (hi x : ℕ) + 1 < N
      · simp only [bar, dite_eq_left hN]
        exact .inr ⟨_, _, rfl, rfl, hσ _⟩
      · simp only [bar, dite_eq_right hN]
        exact .inl (by simp)
    -- a bar of length `0` is short for the other function
    have hshort {b : Br} (hb : ¬ Long b) : Short 0 b := ⟨b.1, not_not.1 hb, by simp⟩
    simp only [Multiset.map_cons]
    by_cases hl : Long (bar f σ (lo x) (hi x)) <;> by_cases hl' : Long (bar g σ (lo x) (hi x))
    · rw [Multiset.filter_cons_of_pos _ hl, Multiset.filter_cons_of_pos _ hl']
      exact .pair hclose ih
    · rw [Multiset.filter_cons_of_pos _ hl, Multiset.filter_cons_of_neg _ hl']
      exact .left (by simpa using Short.close hclose (hshort hl')) ih
    · rw [Multiset.filter_cons_of_neg _ hl, Multiset.filter_cons_of_pos _ hl']
      exact .right (by simpa using Short.close hclose.symm (hshort hl)) ih
    · rw [Multiset.filter_cons_of_neg _ hl, Multiset.filter_cons_of_neg _ hl']
      exact ih

/-! ### Step 3: the whole way -/

/-- The function `f_t = (1 - t) f + t g`. -/
def path (f g : Finset W → ℝ) (t : ℝ) (s : Finset W) : ℝ := (1 - t) * f s + t * g s

omit [LinearOrder W] in
lemma path_grows {f g : Finset W → ℝ} (hf : Grows X f) (hg : Grows X g) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : Grows X (path f g t) := fun s hs s' hs' h =>
  add_le_add (mul_le_mul_of_nonneg_left (hf s hs s' hs' h) (by linarith))
    (mul_le_mul_of_nonneg_left (hg s hs s' hs' h) h0)

/-- The moment at which the values at `s` and `s'` agree, if they do not always or never agree. -/
noncomputable def moment (f g : Finset W → ℝ) (s s' : Finset W) : ℝ :=
  (f s - f s') / ((f s - f s') - (g s - g s'))

omit [LinearOrder W] in
/-- If no difference of two values vanishes inside `(a, b)` without vanishing always, one order
fits for `a` and for `b`. -/
lemma exists_common {f g : Finset W → ℝ} (hf : Grows X f) (hg : Grows X g) {a b : ℝ} (h0 : 0 ≤ a)
    (hab : a ≤ b) (h1 : b ≤ 1)
    (h : ∀ s ∈ X, ∀ s' ∈ X, ¬ (a < moment f g s s' ∧ moment f g s s' < b)) :
    ∃ σ : Fin X.card → Finset W, Fits X (path f g a) σ ∧ Fits X (path f g b) σ := by
  obtain ⟨σ, hσ⟩ := exists_fits (path_grows hf hg (t := (a + b) / 2) (by linarith) (by linarith))
  -- the sign at the middle is the sign at both ends
  have key : ∀ i j, i ≤ j → path f g a (σ i) ≤ path f g a (σ j) ∧
      path f g b (σ i) ≤ path f g b (σ j) := by
    intro i j hij
    have hm := hσ.mono i j hij
    have h2 := h _ ((hσ.mem _).2 ⟨i, rfl⟩) _ ((hσ.mem _).2 ⟨j, rfl⟩)
    unfold path moment at *
    generalize hp : f (σ i) - f (σ j) = p at h2
    generalize hq : g (σ i) - g (σ j) = q at h2
    -- the linear function `(1 - t) p + t q` is `≤ 0` in the middle
    have hm' : (1 - (a + b) / 2) * p + (a + b) / 2 * q ≤ 0 := by
      rw [← hp, ← hq]; nlinarith [hm]
    have goal : (1 - a) * p + a * q ≤ 0 ∧ (1 - b) * p + b * q ≤ 0 := by
      by_contra hc
      apply h2
      have hab' : a < b := by
        refine lt_of_le_of_ne hab ?_
        rintro rfl
        have e : (a + a) / 2 = a := by ring
        rw [e] at hm'
        exact hc ⟨hm', hm'⟩
      rcases not_and_or.1 hc with h3 | h3
      · have h3 := not_le.1 h3
        have hpq : 0 < p - q := by nlinarith
        constructor
        · rw [lt_div_iff₀ hpq]; nlinarith
        · rw [div_lt_iff₀ hpq]; nlinarith
      · have h3 := not_le.1 h3
        have hpq : p - q < 0 := by nlinarith
        constructor
        · rw [lt_div_iff_of_neg hpq]; nlinarith
        · rw [div_lt_iff_of_neg hpq]; nlinarith
    rw [← hp, ← hq] at goal
    constructor <;> nlinarith [goal.1, goal.2]
  exact ⟨σ, ⟨hσ.inj, hσ.mem, fun i j h => (key i j h).1, hσ.face⟩,
    ⟨hσ.inj, hσ.mem, fun i j h => (key i j h).2, hσ.face⟩⟩

/-- `ring.quivers.stability.proof`, step 3, by induction on the number of the moments between `a`
and `b` at which the order changes. -/
lemma match_path {f g : Finset W → ℝ} (hf : Grows X f) (hg : Grows X g) {ε : ℝ} (hε : 0 ≤ ε)
    (hfg : ∀ t ∈ X, |f t - g t| ≤ ε) : ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      (((X ×ˢ X).image fun p => moment f g p.1 p.2).filter fun t => a < t ∧ t < b).card = n →
      ∀ B C, IsBarcode K X (path f g a) B → IsBarcode K X (path f g b) C →
        Match ((b - a) * ε) B C := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b h0 hab h1 hn B C hB hC
    set T := (X ×ˢ X).image fun p => moment f g p.1 p.2 with hT
    by_cases hc : ∃ c ∈ T, a < c ∧ c < b
    · obtain ⟨c, hcT, hac, hcb⟩ := hc
      obtain ⟨D, hD⟩ := exists_barcode K (path_grows hf hg (t := c) (by linarith) (by linarith))
      have less {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (h : ¬ (a' < c ∧ c < b')) :
          (T.filter fun t => a' < t ∧ t < b').card < n := by
        rw [← hn]
        refine card_lt_card ⟨fun t ht => ?_, fun hs => ?_⟩
        · rw [mem_filter] at ht ⊢
          exact ⟨ht.1, ha.trans_lt ht.2.1, ht.2.2.trans_le hb⟩
        · exact h (mem_filter.1 (hs (mem_filter.2 ⟨hcT, hac, hcb⟩))).2
      have m1 := ih _ (less le_rfl hcb.le fun h => lt_irrefl _ h.2) a c h0 hac.le (by linarith) rfl
        B D hB hD
      have m2 := ih _ (less hac.le le_rfl fun h => lt_irrefl _ h.1) c b (by linarith) hcb.le h1 rfl
        D C hD hC
      have := m1.trans (mul_nonneg (by linarith) hε) (mul_nonneg (by linarith) hε) m2
      rwa [show (c - a) * ε + (b - c) * ε = (b - a) * ε by ring] at this
    · push Not at hc
      obtain ⟨σ, h2, h3⟩ := exists_common hf hg h0 hab h1 fun s hs s' hs' h =>
        absurd h.2 (not_lt.2 (hc _ (mem_image.2 ⟨(s, s'), mem_product.2 ⟨hs, hs'⟩, rfl⟩) h.1))
      refine match_of_fits (fun t ht => ?_) h2 h3 hB hC
      have e : path f g a t - path f g b t = (b - a) * (f t - g t) := by simp only [path]; ring
      rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 hab)]
      exact mul_le_mul_of_nonneg_left (hfg t ht) (by linarith)

/-- Certifies `ring.quivers.stability.proof`.

Every order that fits to `f` builds up the complex through complexes, so that
`ring.quivers.barcode` applies to it.

(a) Every function that grows from faces to simplices has a bar code, and it does not depend on
the order chosen for simplices with equal values.

(b) If `ε` is the maximum of `|f - g|` on the simplices, some bars of `f` can be matched with bars
of `g` such that the ends of matched bars differ by at most `ε`, and the bars that are not matched
have at most the length `2 ε`. -/
theorem stability (hX : IsComplex X) :
    (∀ (f : Finset W → ℝ) (N : ℕ) (σ : Fin N → Finset W), Fits X f σ → Filtration σ) ∧
    (∀ f : Finset W → ℝ, Grows X f → (∃ B, IsBarcode K X f B) ∧
      ∀ B B', IsBarcode K X f B → IsBarcode K X f B' → B = B') ∧
    ∀ f g : Finset W → ℝ, Grows X f → Grows X g → ∀ (hne : X.Nonempty) (ε : ℝ),
      ε = X.sup' hne (fun t => |f t - g t|) → ∀ B C, IsBarcode K X f B → IsBarcode K X g C →
        ∃ (M : Multiset (Br × Br)) (U V : Multiset Br), B = M.map Prod.fst + U ∧
          C = M.map Prod.snd + V ∧ (∀ p ∈ M, Close ε p.1 p.2) ∧ (∀ a ∈ U, Short ε a) ∧
          ∀ b ∈ V, Short ε b := by
  refine ⟨fun f N σ h => h.filtration hX,
    fun f hf => ⟨exists_barcode K hf, fun B B' => barcode_unique⟩, ?_⟩
  intro f g hf hg hne ε hε B C hB hC
  have hle : ∀ t ∈ X, |f t - g t| ≤ ε := fun t ht => hε ▸ le_sup' (fun t => |f t - g t|) ht
  obtain ⟨t, ht⟩ := hne
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (hle t ht)
  have e0 : path f g 0 = f := by funext s; simp [path]
  have e1 : path f g 1 = g := by funext s; simp [path]
  have := match_path (K := K) hf hg h0 hle _ 0 1 le_rfl zero_le_one le_rfl rfl B C
    (by rwa [e0]) (by rwa [e1])
  rw [sub_zero, one_mul] at this
  exact this.explicit

end Arche.Lessons.Quivers.Stability
