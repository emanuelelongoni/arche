import Mathlib
import Arche.Lessons.FiniteChance.Entropy

noncomputable section
namespace Arche.Lessons.Entropy.Coins
open Finset Real
open Arche.Lessons.FiniteChance.Space
open Arche.Lessons.FiniteChance.Entropy (H mass bounds)
open scoped Classical
variable {C : Type}

/-- What the balance shows for the groups `L` and `R` if `c` is the light coin of weight `a` and
the other coins have the weight `b`: `lt` if `L` is lighter, `gt` if `R` is, `eq` otherwise. -/
def balance (a b : ℝ) (c : C) (L R : Finset C) : Ordering :=
  cmp (∑ x ∈ L, if x = c then a else b) (∑ x ∈ R, if x = c then a else b)

/-- A plan names a coin and stops, or weighs two groups and continues according to the result. -/
inductive Plan (C : Type) where
  | stop (c : C)
  | weigh (L R : Finset C) (next : Ordering → Plan C)

/-- The coin that the plan names if `c` is the light one. -/
def answer (a b : ℝ) (c : C) : Plan C → C
  | .stop d => d
  | .weigh L R next => answer a b c (next (balance a b c L R))

/-- The word of the results that occur if `c` is the light coin. -/
def word (a b : ℝ) (c : C) : Plan C → List Ordering
  | .stop _ => []
  | .weigh L R next => balance a b c L R :: word a b c (next (balance a b c L R))

/-- Every weighing compares two disjoint groups of equally many coins. -/
def Fair : Plan C → Prop
  | .stop _ => True
  | .weigh L R next => Disjoint L R ∧ #L = #R ∧ ∀ o, Fair (next o)

/-- Two equal groups: the result tells where the light coin is. -/
lemma equalGroups {a b : ℝ} (h : a < b) (c : C) {L R : Finset C} (d : Disjoint L R)
    (e : #L = #R) :
    (c ∈ L → balance a b c L R = .lt) ∧ (c ∈ R → balance a b c L R = .gt) ∧
    (c ∉ L → c ∉ R → balance a b c L R = .eq) := by
  have w (S : Finset C) : (∑ x ∈ S, if x = c then a else b) =
      #S * b - if c ∈ S then b - a else 0 := by
    have (x : C) : (if x = c then a else b) = b - if x = c then b - a else 0 := by
      split <;> ring
    simp_rw [this]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
  unfold balance
  rw [w, w, e]
  refine ⟨fun l => ?_, fun r => ?_, fun l r => ?_⟩
  · rw [ite_eq_left l, ite_eq_right (disjoint_left.mp d l)]
    exact cmp_eq_lt_iff _ _ |>.mpr (by linarith)
  · rw [ite_eq_left r, ite_eq_right (disjoint_right.mp d r)]
    exact cmp_eq_gt_iff _ _ |>.mpr (by linarith)
  · rw [ite_eq_right l, ite_eq_right r]
    exact cmp_self_eq_eq _

/-- Step 1 for a group in which the light coin is known to be. -/
lemma thirds (k : ℕ) : ∀ S : Finset C, #S = 3 ^ k → ∃ T : Plan C, Fair T ∧
    ∀ a b : ℝ, a < b → ∀ c ∈ S, answer a b c T = c ∧ (word a b c T).length = k := by
  induction k with
  | zero =>
    intro S h
    obtain ⟨d, rfl⟩ := card_eq_one.mp h
    exact ⟨.stop d, trivial, fun a b _ c hc => ⟨(mem_singleton.mp hc).symm, rfl⟩⟩
  | succ k ih =>
    intro S h
    rw [pow_succ] at h
    obtain ⟨L, hL, cL⟩ := exists_subset_card_eq (s := S) (n := 3 ^ k) (by omega)
    have r1 : #(S \ L) = 2 * 3 ^ k := by rw [card_sdiff_of_subset hL]; omega
    obtain ⟨R, hR, cR⟩ := exists_subset_card_eq (s := S \ L) (n := 3 ^ k) (by omega)
    have cM : #((S \ L) \ R) = 3 ^ k := by rw [card_sdiff_of_subset hR]; omega
    obtain ⟨TL, fL, gL⟩ := ih L cL
    obtain ⟨TR, fR, gR⟩ := ih R cR
    obtain ⟨TM, fM, gM⟩ := ih _ cM
    have d : Disjoint L R := disjoint_left.mpr fun x l r => (mem_sdiff.mp (hR r)).2 l
    let next : Ordering → Plan C
      | .lt => TL
      | .gt => TR
      | .eq => TM
    refine ⟨.weigh L R next, ⟨d, cL.trans cR.symm, ?_⟩, fun a b ab c hc => ?_⟩
    · rintro (_ | _ | _)
      exacts [fL, fM, fR]
    obtain ⟨x, y, z⟩ := equalGroups ab c d (cL.trans cR.symm)
    by_cases l : c ∈ L
    · obtain ⟨u, v⟩ := gL a b ab c l
      simp [answer, word, x l, next, u, v]
    by_cases r : c ∈ R
    · obtain ⟨u, v⟩ := gR a b ab c r
      simp [answer, word, y r, next, u, v]
    · obtain ⟨u, v⟩ := gM a b ab c (by simp [hc, l, r])
      simp [answer, word, z l r, next, u, v]

/-- Words of a plan: if one is an initial part of another, the plan names the same coin. -/
lemma noInitialPart (a b : ℝ) (c d : C) (T : Plan C) (h : word a b c T <+: word a b d T) :
    answer a b c T = answer a b d T := by
  induction T with
  | stop e => rfl
  | weigh L R next ih =>
    obtain ⟨e, t⟩ := List.cons_prefix_cons.mp h
    simp only [answer]
    rw [e] at t ⊢
    exact ih _ t

variable [Fintype C]

/-- The extensions of the words to one length are different, so `∑ 3 ^ (-l) ≤ 1`. -/
lemma extensions (a b : ℝ) (T : Plan C) (h : ∀ c, answer a b c T = c) :
    ∑ c, ((1 / 3 : ℝ)) ^ (word a b c T).length ≤ 1 := by
  let l c := (word a b c T).length
  let L := univ.sup l
  have le (c) : l c ≤ L := le_sup (mem_univ c)
  let ext (z : Σ c, List.Vector Ordering (L - l c)) : List.Vector Ordering L :=
    ⟨word a b z.1 T ++ z.2.val, by
      rw [List.length_append, z.2.2]; exact Nat.add_sub_cancel' (le z.1)⟩
  have inj : Function.Injective ext := by
    rintro ⟨c, u⟩ ⟨d, v⟩ e
    have e : word a b c T ++ u.val = word a b d T ++ v.val := congrArg Subtype.val e
    have cd : c = d := by
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append _ _)
        (e ▸ List.prefix_append (word a b d T) v.val) with p | p
      · simpa [h] using noInitialPart a b c d T p
      · simpa [h] using (noInitialPart a b d c T p).symm
    subst cd
    rw [Sigma.mk.injEq]
    exact ⟨rfl, heq_of_eq (Subtype.ext (List.append_cancel_left e))⟩
  have n := Fintype.card_le_of_injective ext inj
  have o : Fintype.card Ordering = 3 := rfl
  simp only [Fintype.card_sigma, card_vector, o] at n
  have r : ∑ c, (3 : ℝ) ^ (L - l c) ≤ 3 ^ L := by exact_mod_cast n
  have t (c) : (1 / 3 : ℝ) ^ l c = 3 ^ (L - l c) / 3 ^ L := by
    rw [eq_div_iff (by positivity), one_div, inv_pow, pow_sub₀ _ (by norm_num) (le c)]
    ring
  change ∑ c, (1 / 3 : ℝ) ^ l c ≤ 1
  simp_rw [t]
  rw [← sum_div]
  exact (div_le_one (by positivity)).mpr r

/-- Step 2: the mean length is at least `k`, since `x ↦ 3 ^ (-x)` is convex. -/
lemma mean [Nonempty C] (k : ℕ) (n : Fintype.card C = 3 ^ k) (a b : ℝ) (T : Plan C)
    (h : ∀ c, answer a b c T = c) :
    (k : ℝ) ≤ E (uniform C) fun c => ((word a b c T).length : ℝ) := by
  have j := (convexOn_rpow_left (b := (1 / 3 : ℝ)) (by norm_num)).map_sum_le
    (t := univ) (w := (uniform C).w) (p := fun c => ((word a b c T).length : ℝ))
    (fun c _ => (uniform C).pos c) (uniform C).total (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, rpow_natCast] at j
  have m : ∑ c, (uniform C).w c * (1 / 3 : ℝ) ^ (word a b c T).length ≤ (1 / 3 : ℝ) ^ (k : ℝ) := by
    simp only [uniform, n, ← mul_sum, rpow_natCast]
    refine (mul_le_mul_of_nonneg_left (extensions a b T h) (by positivity)).trans_eq ?_
    simp
  have r := (rpow_le_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)).mp (j.trans m)
  simpa only [E, mul_comm] using r

/-- x.prob.entropy.coins.solution. One plan with `k` weighings of equal groups, for all weights
of the coins, and the lower bound for the mean of every plan that always finds the coin. -/
theorem solution [Nonempty C] (k : ℕ) (n : Fintype.card C = 3 ^ k) :
    (∃ T : Plan C, Fair T ∧ ∀ a b : ℝ, a < b → ∀ c,
      answer a b c T = c ∧ (word a b c T).length = k) ∧
    (∀ (T : Plan C) (a b : ℝ), a < b → (∀ c, answer a b c T = c) →
      (k : ℝ) ≤ E (uniform C) fun c => ((word a b c T).length : ℝ)) := by
  constructor
  · obtain ⟨T, f, g⟩ := thirds k (univ : Finset C) n
    exact ⟨T, f, fun a b h c => g a b h c (mem_univ c)⟩
  · exact fun T a b _ h => mean k n a b T h

/-- The remark at the end: the entropy of the coin, and of the result of one weighing. -/
theorem entropies [Nonempty C] (k : ℕ) (n : Fintype.card C = 3 ^ k) :
    H (uniform C) (fun c => c) = k * (log 3 / log 2) ∧
    ∀ (p : Law C) (a b : ℝ) (L R : Finset C),
      H p (fun c => balance a b c L R) ≤ log 3 / log 2 := by
  constructor
  · rw [(bounds (uniform C) fun c => c).2.2.mpr (by funext x; simp [mass, uniform]), n]
    push_cast
    rw [log_pow, mul_div_assoc]
  · intro p a b L R
    have o : Fintype.card Ordering = 3 := rfl
    have := (bounds p fun c => balance a b c L R).2.1
    rwa [o] at this
end Arche.Lessons.Entropy.Coins
