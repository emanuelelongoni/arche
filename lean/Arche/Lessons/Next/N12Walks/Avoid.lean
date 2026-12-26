import Arche.Lessons.Next.N12Walks.Shared
import Arche.Lessons.FiniteChance.NoReturn

/-!
# The walk that does not come back

The certificate of `prob.finite.no-return.proof` counts paths. Here its counts are read as chances
for the walk on a probability space: the walk is not at `0` at the times `1, …, 2n` with the chance
`a_n`. The file also has the events of the first return.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Avoid
open MeasureTheory ProbabilityTheory Finset
open Arche.Lessons.Next.N12Averages.Lead (FairTosses)
open Arche.Lessons.FiniteChance.NoReturn (safe side noReturn mirror probabilities)
open Shared

/-! ## Events that are read from the positions -/

/-- A condition on the positions up to the time `m` is settled by `m` steps. -/
lemma upto_pos {m : ℕ} {E : Set (ℕ → Bool)}
    (H : ∀ x y : ℕ → Bool, (∀ t ≤ m, pos x t = pos y t) → x ∈ E → y ∈ E) : Upto m E :=
  fun x y h => ⟨H x y fun _ ht => pos_congr h ht, H y x fun _ ht => (pos_congr h ht).symm⟩

/-- The walk is not at `0` at the times `1, …, 2n`. -/
def away (n : ℕ) : Set (ℕ → Bool) := {x | ∀ t, 1 ≤ t → t ≤ 2 * n → pos x t ≠ 0}

/-- The walk is at `0` after `k` steps for the first time since the start. -/
def first (k : ℕ) : Set (ℕ → Bool) := {x | pos x k = 0 ∧ ∀ t, 1 ≤ t → t < k → pos x t ≠ 0}

lemma away_upto (n : ℕ) : Upto (2 * n) (away n) :=
  upto_pos fun _ _ h k t h1 h2 => h t h2 ▸ k t h1 h2

lemma first_upto (k : ℕ) : Upto k (first k) :=
  upto_pos fun _ _ h i => ⟨h k le_rfl ▸ i.1, fun t h1 h2 => h t h2.le ▸ i.2 t h1 h2⟩

/-- A walk that starts above `0` and does not meet `0` stays above `0`. -/
lemma stay {x : ℕ → Bool} {s : ℤ} (hs : 0 < s) {m : ℕ} (h : ∀ t ≤ m, s + pos x t ≠ 0) :
    ∀ t ≤ m, 0 < s + pos x t := by
  intro t
  induction t with
  | zero => intro _; simpa using hs
  | succ t ih =>
    intro ht
    have a := ih (by omega)
    have b := h (t + 1) ht
    rw [pos_succ] at b ⊢
    split at b <;> rename_i c <;> simp only [c, ite_true] at b ⊢ <;> simp at b ⊢ <;> omega

lemma pos_one (x : ℕ → Bool) : pos x 1 = if x 0 then 1 else -1 := by simp [pos]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Bool}

/-- Disjoint cases: the chance of `E` is the sum over the cases. -/
lemma cases_sum {ι : Type*} (h : FairTosses μ X) {m : ℕ} (s : Finset ι)
    (F : ι → Set (ℕ → Bool)) (hF : ∀ i ∈ s, Upto m (F i)) {E : Set (ℕ → Bool)}
    (cover : ∀ x, x ∈ E ↔ ∃ i ∈ s, x ∈ F i)
    (disj : ∀ i ∈ s, ∀ j ∈ s, ∀ x, x ∈ F i → x ∈ F j → i = j) :
    μ.real (ev X E) = ∑ i ∈ s, μ.real (ev X (F i)) := by
  have e : ev X E = ⋃ i ∈ s, ev X (F i) := by
    ext ω
    simp only [ev, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, cover]
  rw [e, measureReal_biUnion_finset]
  · intro i hi j hj ne
    exact Set.disjoint_left.2 fun ω a b => ne (disj i hi j hj _ a b)
  · exact fun i hi => ev_meas h (hF i hi)

/-- Two disjoint cases. -/
lemma two_cases (h : FairTosses μ X) {m : ℕ} {E F G : Set (ℕ → Bool)} (hF : Upto m F)
    (hG : Upto m G) (cover : ∀ x, x ∈ E ↔ x ∈ F ∨ x ∈ G) (disj : ∀ x, x ∈ F → x ∉ G) :
    μ.real (ev X E) = μ.real (ev X F) + μ.real (ev X G) := by
  rw [cases_sum h (m := m) univ (fun b : Bool => if b then F else G)]
  · simp
  · intro i _; cases i <;> simpa
  · intro x; simp [cover, or_comm]
  · intro i _ j _ x
    cases i <;> cases j <;> simp <;> intro a b
    · exact disj x b a
    · exact disj x a b

omit [IsProbabilityMeasure μ] in
lemma never : μ.real (ev X ∅) = 0 := by simp [ev]

/-- The first toss has a given result and the later ones are in `B`. -/
lemma step (h : FairTosses μ X) (b : Bool) {n : ℕ} {B : Set (ℕ → Bool)} (hB : Upto n B) :
    μ.real (ev X {x | x 0 = b ∧ later 1 x ∈ B}) = 1 / 2 * μ.real (ev X B) := by
  have k := cut h (m := 1) (A := {x | x 0 = b}) (fun x y e => by simp [e 0]) hB
  rw [show ev X {x | x 0 = b ∧ later 1 x ∈ B} = ev X {x | x ∈ {x | x 0 = b} ∧ later 1 x ∈ B}
    from rfl, k]
  congr 1
  cases b
  · exact N12Averages.Lead.tail 0 h
  · exact h.heads 0

/-! ## The counts as chances -/

/-- From `s`, the walk does not meet `0` within `m` steps and ends at `b`. -/
def path (m : ℕ) (s b : ℤ) : Set (ℕ → Bool) :=
  {x | (∀ t ≤ m, s + pos x t ≠ 0) ∧ s + pos x m = b}

lemma path_upto (m : ℕ) (s b : ℤ) : Upto m (path m s b) :=
  upto_pos fun _ _ h i => ⟨fun t ht => h t ht ▸ i.1 t ht, h m le_rfl ▸ i.2⟩

lemma path_step (m : ℕ) (s b : ℤ) (hs : s ≠ 0) (x : ℕ → Bool) :
    x ∈ path (m + 1) s b ↔
      later 1 x ∈ path m (s + if x 0 then 1 else -1) b := by
  have k (t) : pos x (t + 1) = (if x 0 then 1 else -1) + pos (later 1 x) t := by
    rw [add_comm t 1, pos_add, pos_one]
  constructor
  · rintro ⟨u, v⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · have := u (t + 1) (by omega); rwa [k, ← add_assoc] at this
    · rwa [k, ← add_assoc] at v
  · rintro ⟨u, v⟩
    refine ⟨fun t ht => ?_, by rwa [k, ← add_assoc]⟩
    cases t with
    | zero => simpa using hs
    | succ t => rw [k, ← add_assoc]; exact u t (by omega)

/-- The chance of these paths is the number `safe` of the earlier certificate over `2^m`. -/
lemma path_chance (h : FairTosses μ X) (m : ℕ) (s b : ℤ) :
    μ.real (ev X (path m s b)) = safe m s b / 2 ^ m := by
  induction m generalizing s with
  | zero =>
    by_cases k : s ≠ 0 ∧ s = b
    · have : ev X (path 0 s b) = Set.univ := by ext ω; simpa [ev, path] using k
      rw [this, safe, ite_eq_left k]; simp
    · have : ev X (path 0 s b) = ∅ := by
        ext ω
        simp only [ev, path, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun u => k ⟨by simpa using u.1 0 le_rfl, by simpa using u.2⟩
      rw [this, safe, ite_eq_right k]; simp
  | succ m ih =>
    by_cases hs : s = 0
    · have : ev X (path (m + 1) s b) = ∅ := by
        ext ω
        simp only [ev, path, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun u => u.1 0 (by omega) (by simpa using hs)
      rw [this, safe, ite_eq_left hs]; simp
    have up (c : Bool) (s' : ℤ) : Upto (1 + m) {x | x 0 = c ∧ later 1 x ∈ path m s' b} :=
      fun x y e => by
        have := path_upto m s' b (later 1 x) (later 1 y) fun i hi => e (1 + i) (by omega)
        simp only [Set.mem_ofPred_eq, e 0 (by omega), this]
    rw [two_cases h (up true (s + 1)) (up false (s - 1)), step h true (path_upto _ _ _),
      step h false (path_upto _ _ _), ih, ih, safe, ite_eq_right hs]
    · push_cast; rw [pow_succ]; field_simp
    · intro x
      rw [path_step m s b hs]
      cases c : x 0 <;> simp [c, sub_eq_add_neg]
    · rintro x ⟨u, _⟩ ⟨v, _⟩
      simp [u] at v

/-- From `1` the walk does not meet `0` within `2n - 1` steps. It ends at one of `2, 4, …, 2n`. -/
lemma above_chance (h : FairTosses μ X) (n : ℕ) (hn : 1 ≤ n) :
    μ.real (ev X {x | ∀ t ≤ 2 * n - 1, 1 + pos x t ≠ 0}) = side n 1 / 2 ^ (2 * n - 1) := by
  rw [cases_sum h (range n) (fun j => path (2 * n - 1) 1 (1 * (2 * (j + 1 : ℤ))))
    fun _ _ => path_upto _ _ _]
  · simp_rw [path_chance h, side]
    push_cast
    rw [sum_div]
  · intro x
    constructor
    · intro u
      have p := stay one_pos u (2 * n - 1) le_rfl
      obtain ⟨k, hk⟩ := pos_parity x (2 * n - 1)
      have top : pos x (2 * n - 1) ≤ (2 * n - 1 : ℕ) := by
        refine (sum_le_sum (g := fun _ => (1 : ℤ)) fun i _ => ?_).trans (by simp)
        split <;> simp
      refine ⟨(n + k - 1 : ℤ).toNat, mem_range.2 (by omega), u, ?_⟩
      omega
    · rintro ⟨j, _, u, _⟩
      exact u
  · rintro i _ j _ x ⟨_, u⟩ ⟨_, v⟩
    omega

/-- The other side of `0`. -/
lemma below_chance (h : FairTosses μ X) (m : ℕ) :
    μ.real (ev X {x | ∀ t ≤ m, -1 + pos x t ≠ 0}) =
      μ.real (ev X {x | ∀ t ≤ m, 1 + pos x t ≠ 0}) := by
  rw [← symmetric h (m := m) (E := {x | ∀ t ≤ m, 1 + pos x t ≠ 0})
    (upto_pos fun _ _ e u t ht => e t ht ▸ u t ht)]
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq, pos_swap]
  exact forall₂_congr fun t _ => by omega

/-- `prob.finite.no-return` for the walk on a probability space: with the chance `a_n` it is not
at `0` at any of the times `1, …, 2n`. -/
theorem away_chance (h : FairTosses μ X) (n : ℕ) : μ.real (ev X (away n)) = a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ev X (away 0) = Set.univ := by
      ext ω; simp only [ev, away, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intros; omega
    simp [this, a]
  have up (c : Bool) (s : ℤ) :
      Upto (2 * n) {x | x 0 = c ∧ later 1 x ∈ {x | ∀ t ≤ 2 * n - 1, s + pos x t ≠ 0}} :=
    fun x y e => by
      have : ∀ t ≤ 2 * n - 1, pos (later 1 x) t = pos (later 1 y) t := fun t ht =>
        pos_congr (m := 2 * n - 1) (fun i hi => e (1 + i) (by omega)) ht
      simp only [Set.mem_ofPred_eq, e 0 (by omega)]
      exact and_congr_right fun _ => forall₂_congr fun t ht => by rw [this t ht]
  have up' (s : ℤ) : Upto (2 * n - 1) {x | ∀ t ≤ 2 * n - 1, s + pos x t ≠ 0} :=
    upto_pos fun _ _ e u t ht => e t ht ▸ u t ht
  have both : side n (-1) = side n 1 := by
    unfold side
    exact sum_congr rfl fun i _ => by rw [neg_mul, mirror]
  have two : (4 : ℝ) ^ n = 2 * 2 ^ (2 * n - 1) := by
    rw [← pow_succ', show 2 * n - 1 + 1 = 2 * n by omega, pow_mul]; norm_num
  rw [two_cases h (up true 1) (up false (-1)), step h true (up' 1), step h false (up' (-1)),
    below_chance h, above_chance h n hn, a, ← (probabilities n).2, noReturn, ite_eq_right (by omega),
    both, two]
  · push_cast; field_simp
  · intro x
    have k (t) (ht : 1 ≤ t) : pos x t = (if x 0 then 1 else -1) + pos (later 1 x) (t - 1) := by
      rw [← pos_one, ← pos_add, show 1 + (t - 1) = t by omega]
    have e : x ∈ away n ↔ ∀ t ≤ 2 * n - 1, (if x 0 then 1 else -1) + pos (later 1 x) t ≠ 0 := by
      constructor
      · intro u t ht
        have := u (t + 1) (by omega) (by omega)
        rwa [k _ (by omega)] at this
      · intro u t h1 h2
        rw [k t h1]; exact u _ (by omega)
    rw [e]
    cases c : x 0 <;> simp [c]
  · rintro x ⟨u, _⟩ ⟨v, _⟩
    simp [u] at v

end Arche.Lessons.Next.N12Walks.Avoid
