import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open Ordinal Order Filter Topology
noncomputable section
namespace Arche.Lessons.Next.N8Ordinals.Rounds
universe u v w

/-! ### Erasing, round after round -/

/-- What is left of `F` after `a` rounds, if a round erases the points `x` of the set `A` that is
left with `iso A x`: the recursion of logic.ordinals.erasing for any notion of isolated point. -/
def erase {T : Type v} (iso : Set T → T → Prop) (F : Set T) (a : Ordinal.{u}) : Set T :=
  limitRecOn a F (fun _ A => {x | x ∈ A ∧ ¬ iso A x}) (fun l _ A => ⋂ b, ⋂ h : b < l, A b h)

section erase
variable {T : Type v} {iso : Set T → T → Prop} {F : Set T}

lemma erase_zero : erase iso F (0 : Ordinal.{u}) = F := limitRecOn_zero _ _ _

lemma erase_add_one (a : Ordinal.{u}) :
    erase iso F (a + 1) = {x | x ∈ erase iso F a ∧ ¬ iso (erase iso F a) x} :=
  limitRecOn_add_one _ _ _ _

lemma erase_limit {l : Ordinal.{u}} (hl : IsSuccLimit l) :
    erase iso F l = ⋂ b, ⋂ _ : b < l, erase iso F b :=
  limitRecOn_limit _ _ _ _ hl

lemma mem_limit {l : Ordinal.{u}} (hl : IsSuccLimit l) {x : T} :
    x ∈ erase iso F l ↔ ∀ b < l, x ∈ erase iso F b := by
  rw [erase_limit hl]; simp

lemma erase_anti {a b : Ordinal.{u}} (h : a ≤ b) : erase iso F b ⊆ erase iso F a := by
  induction b using limitRecOn with
  | zero => rw [le_antisymm h zero_le]
  | add_one b ih =>
    rcases h.lt_or_eq with h | rfl
    · rw [erase_add_one]
      exact fun x hx => ih (lt_add_one_iff.mp h) hx.1
    · exact subset_rfl
  | limit b hb _ =>
    rcases h.lt_or_eq with h | rfl
    · exact fun x hx => (mem_limit hb).mp hx a h
    · exact subset_rfl

lemma erase_sub (a : Ordinal.{u}) : erase iso F a ⊆ F := by
  simpa only [erase_zero] using erase_anti (iso := iso) (F := F) (zero_le (a := a))

/-- The rounds take their course in a part `U` as in a copy `X` of what lies in this part. -/
lemma erase_copy {S : Type w} {iso' : Set S → S → Prop} {X : Set S} {U : Set T} {f : S → T}
    (inj : Set.InjOn f X) (start : F ∩ U = f '' X)
    (step : ∀ A ⊆ X, ∀ B ⊆ F, B ∩ U = f '' A → ∀ x ∈ A, (iso' A x ↔ iso B (f x)))
    (a : Ordinal.{u}) : erase iso F a ∩ U = f '' erase iso' X a := by
  induction a using limitRecOn with
  | zero => simpa only [erase_zero] using start
  | add_one a ih =>
    have key := step _ (erase_sub (iso := iso') (F := X) a) _ (erase_sub (iso := iso) (F := F) a) ih
    rw [erase_add_one, erase_add_one]
    ext y
    constructor
    · rintro ⟨⟨hy, hn⟩, hU⟩
      obtain ⟨x, hx, rfl⟩ := ih.subset ⟨hy, hU⟩
      exact ⟨x, ⟨hx, fun h => hn ((key x hx).mp h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      have := ih.superset ⟨x, hx, rfl⟩
      exact ⟨⟨this.1, fun h => hn ((key x hx).mpr h)⟩, this.2⟩
  | limit l hl ih =>
    ext y
    constructor
    · rintro ⟨hy, hU⟩
      rw [mem_limit hl] at hy
      obtain ⟨x, hx, rfl⟩ := (ih 0 hl.bot_lt).subset ⟨hy 0 hl.bot_lt, hU⟩
      refine ⟨x, (mem_limit hl).mpr fun b hb => ?_, rfl⟩
      obtain ⟨z, hz, e⟩ := (ih b hb).subset ⟨hy b hb, hU⟩
      rwa [← inj (erase_sub _ hz) (erase_sub _ hx) e]
    · rintro ⟨x, hx, rfl⟩
      rw [mem_limit hl] at hx
      exact ⟨(mem_limit hl).mpr fun b hb => ((ih b hb).superset ⟨x, hx b hb, rfl⟩).1,
        ((ih 0 hl.bot_lt).superset ⟨x, hx 0 hl.bot_lt, rfl⟩).2⟩
end erase

/-- `x` is isolated in `F`: an open interval contains `x` and no other point of `F`. -/
def Isolated (F : Set ℝ) (x : ℝ) : Prop :=
  x ∈ F ∧ ∃ p q, p < x ∧ x < q ∧ ∀ y ∈ F, p < y → y < q → y = x

/-- logic.ordinals.erasing: the set `F_a`, what is left of `F` after `a` rounds. -/
abbrev rounds (F : Set ℝ) (a : Ordinal.{0}) : Set ℝ := erase Isolated F a

/-- A small copy `c + d X` of `X` in an interval that contains nothing else of `F`. -/
lemma rounds_copy {F X : Set ℝ} {p q c d : ℝ} (hd : 0 < d)
    (start : F ∩ Set.Ioo p q = (fun x => c + d * x) '' X) (a : Ordinal.{0}) :
    rounds F a ∩ Set.Ioo p q = (fun x => c + d * x) '' rounds X a := by
  refine erase_copy (fun x _ y _ e => ?_) start (fun A _ B _ h x hx => ?_) a
  · have : d * x = d * y := by simpa using e
    exact mul_left_cancel₀ hd.ne' this
  · have hB := h.superset ⟨x, hx, rfl⟩
    constructor
    · rintro ⟨_, r, s, hr, hs, only⟩
      refine ⟨hB.1, max p (c + d * r), min q (c + d * s), max_lt hB.2.1 (by gcongr),
        lt_min hB.2.2 (by gcongr), fun y hy h1 h2 => ?_⟩
      rw [max_lt_iff] at h1
      rw [lt_min_iff] at h2
      obtain ⟨z, hz, rfl⟩ := h.subset ⟨hy, h1.1, h2.1⟩
      have h1 := h1.2
      have h2 := h2.2
      simp only [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hd] at h1 h2
      rw [only z hz h1 h2]
    · rintro ⟨_, r, s, hr, hs, only⟩
      refine ⟨hx, (r - c) / d, (s - c) / d, ?_, ?_, fun y hy h1 h2 => ?_⟩
      · rw [div_lt_iff₀ hd]; linarith
      · rw [lt_div_iff₀ hd]; linarith
      · rw [div_lt_iff₀ hd] at h1
        rw [lt_div_iff₀ hd] at h2
        have := only (c + d * y) (h.superset ⟨y, hy, rfl⟩).1 (by linarith) (by linarith)
        have : d * y = d * x := by simpa using this
        exact mul_left_cancel₀ hd.ne' this

/-! ### Sums of at most `k` unit fractions -/

def val (l : List ℕ) : ℝ := (l.map fun n : ℕ => (1 : ℝ) / (n : ℝ)).sum

/-- The set `S_k` of the sums of at most `k` fractions `1/n` with `n ≥ 1`. -/
def S (k : ℕ) : Set ℝ := {s | ∃ l : List ℕ, l.length ≤ k ∧ (∀ n ∈ l, 1 ≤ n) ∧ val l = s}

/-- A part of a sequence of positive integers is constant or tends to infinity. -/
lemma part (u : ℕ → ℕ) : ∃ g : ℕ → ℕ, StrictMono g ∧
    ((∃ c, ∀ n, u (g n) = c) ∨ Tendsto (u ∘ g) atTop atTop) := by
  by_cases h : ∃ c, ∃ᶠ n in atTop, u n = c
  · obtain ⟨c, hc⟩ := h
    obtain ⟨g, hg, e⟩ := extraction_of_frequently_atTop hc
    exact ⟨g, hg, Or.inl ⟨c, e⟩⟩
  · push Not at h
    refine ⟨id, strictMono_id, Or.inr (tendsto_atTop.mpr fun b => ?_)⟩
    have : ∀ᶠ n in atTop, ∀ c ∈ Set.Iio b, u n ≠ c :=
      (Set.finite_Iio b).eventually_all.mpr fun c _ => h c
    filter_upwards [this] with n hn
    by_contra hb
    exact hn (u n) (not_le.mp hb) rfl

/-- Pass to a part of a sequence of sums of `j` summands in which each summand is constant or
tends to `0`. The limit is the sum of the constant ones. -/
lemma passing (j : ℕ) (l : ℕ → List ℕ) (len : ∀ n, (l n).length = j)
    (pos : ∀ n, ∀ i ∈ l n, 1 ≤ i) : ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ m : List ℕ,
      (∀ i ∈ m, 1 ≤ i) ∧ Tendsto (fun n => val (l (g n))) atTop (𝓝 (val m)) ∧
      (m.length < j ∨ m.length = j ∧ ∀ n, val (l (g n)) = val m) := by
  induction j generalizing l with
  | zero =>
    have e : ∀ n, l n = [] := fun n => List.length_eq_zero_iff.mp (len n)
    exact ⟨id, strictMono_id, [], by simp, by simp [e], Or.inr ⟨rfl, by simp [e]⟩⟩
  | succ j ih =>
    have ex : ∀ n, ∃ a t, l n = a :: t := fun n =>
      List.exists_cons_of_length_eq_add_one (len n)
    choose a t e using ex
    obtain ⟨g, hg, m, hm, lim, alt⟩ := ih t (fun n => by simpa [e] using len n)
      (fun n i hi => pos n i (by simp [e, hi]))
    obtain ⟨g', hg', c⟩ := part (a ∘ g)
    have lim' : Tendsto (fun n => val (t (g (g' n)))) atTop (𝓝 (val m)) :=
      lim.comp hg'.tendsto_atTop
    have split : ∀ n, val (l n) = 1 / (a n : ℝ) + val (t n) := fun n => by simp [val, e]
    refine ⟨g ∘ g', hg.comp hg', ?_⟩
    rcases c with ⟨c, hc⟩ | inf
    · simp only [Function.comp] at hc
      refine ⟨c :: m, ?_, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · rw [← hc 0]
          exact pos (g (g' 0)) _ (by simp [e])
        · exact hm i hi
      · simp only [Function.comp, split, hc]
        simpa [val] using lim'.const_add (1 / (c : ℝ))
      · rcases alt with h | ⟨h, k⟩
        · exact Or.inl (by simpa using h)
        · exact Or.inr ⟨by simpa using h, fun n => by
            simp only [Function.comp, split, hc, k]; simp [val]⟩
    · refine ⟨m, hm, ?_, Or.inl ?_⟩
      · simp only [Function.comp, split]
        have z : Tendsto (fun n => 1 / ((a (g (g' n)) : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat.comp inf
        simpa using z.add lim'
      · rcases alt with h | ⟨h, _⟩ <;> omega

/-- The limit of a sequence in `S_k` is in `S_k`, and in `S_(k-1)` if it is not in the sequence. -/
lemma limits {k : ℕ} {u : ℕ → ℝ} {s : ℝ} (hu : ∀ n, u n ∈ S k) (lim : Tendsto u atTop (𝓝 s)) :
    s ∈ S k ∧ ((∀ n, u n ≠ s) → ∃ i, i < k ∧ s ∈ S i) := by
  choose l len pos eq using hu
  -- each point has the same number of summands
  obtain ⟨g, hg, c⟩ := part fun n => (l n).length
  obtain ⟨j, hj⟩ : ∃ j, ∀ n, (l (g n)).length = j := by
    rcases c with c | c
    · exact c
    · obtain ⟨n, hn⟩ := (c.eventually (eventually_gt_atTop k)).exists
      exact ((len (g n)).not_gt hn).elim
  have hjk : j ≤ k := hj 0 ▸ len _
  obtain ⟨g', hg', m, hm, lim', alt⟩ := passing j (l ∘ g) hj (fun n => pos (g n))
  simp only [Function.comp, eq] at lim' alt
  have es : val m = s := tendsto_nhds_unique lim' (lim.comp (hg.comp hg').tendsto_atTop)
  refine ⟨⟨m, by rcases alt with h | h <;> omega, hm, es⟩, fun ne => ?_⟩
  rcases alt with h | ⟨_, h⟩
  · exact ⟨m.length, by omega, m, le_rfl, hm, es⟩
  · exact (ne _ ((h 0).trans es)).elim

/-- `S_k` is closed. -/
lemma S_closed (k : ℕ) : IsClosed (S k) :=
  IsSeqClosed.isClosed fun _ _ hu lim => (limits hu lim).1

lemma S_mono {i k : ℕ} (h : i ≤ k) : S i ⊆ S k := fun _ ⟨l, a, b⟩ => ⟨l, a.trans h, b⟩

lemma S_zero : S 0 = {0} := by
  ext s
  constructor
  · rintro ⟨l, h, _, rfl⟩
    simp [val, List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
  · rintro rfl
    exact ⟨[], by simp, by simp, by simp [val]⟩

lemma zero_mem (k : ℕ) : (0 : ℝ) ∈ S k := S_mono (Nat.zero_le k) (by simp [S_zero])

lemma S_bounds {k : ℕ} {s : ℝ} (hs : s ∈ S k) : 0 ≤ s ∧ s ≤ k := by
  obtain ⟨l, len, pos, rfl⟩ := hs
  have : ∀ l : List ℕ, (∀ n ∈ l, 1 ≤ n) → 0 ≤ val l ∧ val l ≤ l.length := by
    intro l
    induction l with
    | nil => simp [val]
    | cons a l ih =>
      intro h
      have ha : (1 : ℝ) ≤ a := by exact_mod_cast h a (by simp)
      have := ih fun n hn => h n (by simp [hn])
      have h1 : 1 / (a : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact ha
      have h0 : 0 ≤ 1 / (a : ℝ) := by positivity
      simp only [val, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one] at *
      constructor <;> linarith
  have h := this l pos
  exact ⟨h.1, h.2.trans (by exact_mod_cast len)⟩

/-- A point that is not isolated is the limit of a sequence of other points. -/
lemma approached {F : Set ℝ} {s : ℝ} (hs : s ∈ F) (h : ¬ Isolated F s) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ F ∧ u n ≠ s) ∧ Tendsto u atTop (𝓝 s) := by
  have ex : ∀ n : ℕ, ∃ y ∈ F, |y - s| < 1 / ((n : ℝ) + 1) ∧ y ≠ s := by
    intro n
    have p : 0 < 1 / ((n : ℝ) + 1) := by positivity
    by_contra no
    push Not at no
    refine h ⟨hs, s - 1 / ((n : ℝ) + 1), s + 1 / ((n : ℝ) + 1), by linarith, by linarith,
      fun y hy h1 h2 => no y hy (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  choose u hu lt ne using ex
  refine ⟨u, fun n => ⟨hu n, ne n⟩, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (lt n).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- One round makes `S_(k+1)` into `S_k`. -/
lemma one_round (k : ℕ) : {x | x ∈ S (k + 1) ∧ ¬ Isolated (S (k + 1)) x} = S k := by
  ext s
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨u, hu, lim⟩ := approached hs h
    obtain ⟨i, hi, h⟩ := (limits (fun n => (hu n).1) lim).2 fun n => (hu n).2
    exact S_mono (by omega) h
  · intro hs
    refine ⟨S_mono (by omega) hs, ?_⟩
    rintro ⟨_, p, q, hp, hq, only⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hq)
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨l, len, hl, rfl⟩ := hs
    have := only (1 / ((n : ℝ) + 1) + val l)
      ⟨(n + 1) :: l, by simpa using len, by simpa using hl, by simp [val]⟩
      (by linarith) (by linarith)
    linarith

lemma rounds_S (j k : ℕ) : rounds (S (k + j)) j = S k := by
  induction j generalizing k with
  | zero => simp only [rounds, Nat.cast_zero, erase_zero, add_zero]
  | succ j ih =>
    have := ih (k + 1)
    rw [show k + 1 + j = k + (j + 1) by ring] at this
    simp only [rounds] at this ⊢
    rw [Nat.cast_succ, erase_add_one, this, one_round]

lemma single_round (c : ℝ) : {x | x ∈ ({c} : Set ℝ) ∧ ¬ Isolated {c} x} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  rintro rfl
  exact ⟨rfl, x - 1, x + 1, by linarith, by linarith, fun y hy _ _ => hy⟩

/-- After `k` rounds only `0` is left of `S_k`, after `k+1` rounds nothing. -/
lemma rounds_S_end (k : ℕ) : rounds (S k) k = {0} ∧ rounds (S k) (k + 1) = ∅ := by
  have h : rounds (S k) k = {0} := by simpa [S_zero] using rounds_S k 0
  refine ⟨h, ?_⟩
  simp only [rounds] at h ⊢
  rw [erase_add_one, h, single_round]

lemma rounds_S_nonempty {n k : ℕ} (h : n ≤ k) : (0 : ℝ) ∈ rounds (S k) n :=
  erase_anti (by exact_mod_cast h) ((rounds_S_end k).1 ▸ rfl : (0 : ℝ) ∈ rounds (S k) k)

lemma rounds_S_empty {n k : ℕ} (h : k < n) : rounds (S k) n = ∅ :=
  Set.subset_empty_iff.mp ((rounds_S_end k).2 ▸ erase_anti (by exact_mod_cast h))

/-! ### All of them at once -/

/-- The copy `T_k` of `S_k`. -/
def T (k : ℕ) : Set ℝ := {x | ∃ s ∈ S k, x = (1 / 2) ^ k * (1 + s / (2 * k))}

/-- `0` and all copies `T_k` with `k ≥ 1`. -/
def All : Set ℝ := {0} ∪ ⋃ k ≥ 1, T k

lemma T_bounds {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ T k) :
    (1 / 2) ^ k ≤ x ∧ x ≤ 3 / 2 * (1 / 2) ^ k := by
  obtain ⟨s, hs, rfl⟩ := hx
  have b := S_bounds hs
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have p : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have h0 : 0 ≤ s / (2 * k) := div_nonneg b.1 (by positivity)
  have h1 : s / (2 * k) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  constructor <;> nlinarith

lemma All_part {k : ℕ} (hk : 1 ≤ k) :
    All ∩ Set.Ioo (4 / 5 * (1 / 2) ^ k) (8 / 5 * (1 / 2) ^ k) =
      (fun x : ℝ => (1 / 2) ^ k + (1 / 2) ^ k / (2 * k) * x) '' S k := by
  have p : ∀ i : ℕ, (0 : ℝ) < (1 / 2) ^ i := fun i => by positivity
  have form : ∀ s : ℝ, (1 / 2 : ℝ) ^ k * (1 + s / (2 * k)) =
      (1 / 2) ^ k + (1 / 2) ^ k / (2 * k) * s := fun s => by ring
  ext x
  constructor
  · rintro ⟨h | h, h1, h2⟩
    · rw [Set.mem_singleton_iff] at h
      linarith [p k]
    · simp only [Set.mem_iUnion] at h
      obtain ⟨i, hi, hx⟩ := h
      have b := T_bounds hi hx
      have drop : ∀ {i j : ℕ}, i < j → (1 / 2 : ℝ) ^ j ≤ 1 / 2 * (1 / 2) ^ i := fun {i j} h => by
        rw [← pow_succ']
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      rcases lt_trichotomy i k with h | rfl | h
      · linarith [drop h, p k]
      · obtain ⟨s, hs, rfl⟩ := hx
        exact ⟨s, hs, (form s).symm⟩
      · linarith [drop h, p k]
  · rintro ⟨s, hs, rfl⟩
    have hT : (1 / 2 : ℝ) ^ k + (1 / 2) ^ k / (2 * k) * s ∈ T k := ⟨s, hs, (form s).symm⟩
    have b := T_bounds hk hT
    refine ⟨Or.inr ?_, ?_, ?_⟩
    · simp only [Set.mem_iUnion]
      exact ⟨k, hk, hT⟩
    · linarith [p k]
    · linarith [p k]

lemma All_rounds {k : ℕ} (hk : 1 ≤ k) (a : Ordinal.{0}) :
    rounds All a ∩ Set.Ioo (4 / 5 * (1 / 2) ^ k) (8 / 5 * (1 / 2) ^ k) =
      (fun x : ℝ => (1 / 2) ^ k + (1 / 2) ^ k / (2 * k) * x) '' rounds (S k) a := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  exact rounds_copy (by positivity) (All_part hk) a

/-- Something of `T_k` is left after `n ≤ k` rounds, namely `2^(-k)`. -/
lemma All_left {n k : ℕ} (hk : 1 ≤ k) (h : n ≤ k) : ((1 / 2 : ℝ) ^ k) ∈ rounds All n :=
  ((All_rounds hk n).superset ⟨0, rounds_S_nonempty h, by simp⟩).1

lemma All_zero (n : ℕ) : (0 : ℝ) ∈ rounds All n := by
  induction n with
  | zero =>
    simp only [rounds, Nat.cast_zero, erase_zero]
    exact Or.inl rfl
  | succ n ih =>
    simp only [rounds]
    rw [Nat.cast_succ, erase_add_one]
    refine ⟨ih, ?_⟩
    rintro ⟨_, p, q, hp, hq, only⟩
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hq (show (1 / 2 : ℝ) < 1 by norm_num)
    have pos : (0 : ℝ) < (1 / 2) ^ (m + n + 1) := by positivity
    have le : (1 / 2 : ℝ) ^ (m + n + 1) ≤ (1 / 2) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact pos.ne' (only _ (All_left (by omega) (by omega)) (by linarith) (by linarith))

lemma All_omega : rounds All ω = {0} := by
  ext x
  constructor
  · intro hx
    rcases erase_sub _ hx with h | h
    · exact h
    · simp only [Set.mem_iUnion] at h
      obtain ⟨k, hk, hT⟩ := h
      have b := T_bounds hk hT
      have p : (0 : ℝ) < (1 / 2) ^ k := by positivity
      have hn : x ∈ rounds All (k + 1 : ℕ) := (mem_limit isSuccLimit_omega0).mp hx _
        (natCast_lt_omega0 _)
      have := (All_rounds hk _).subset ⟨hn, by linarith, by linarith⟩
      rw [rounds_S_empty (Nat.lt_succ_self k)] at this
      simp at this
  · rintro rfl
    refine (mem_limit isSuccLimit_omega0).mpr fun b hb => ?_
    obtain ⟨n, rfl⟩ := lt_omega0.mp hb
    exact All_zero n

/-- logic.ordinals.eg-rounds. The sets `S_k`, one round, all rounds, and the set `F` with
`F_ω = {0}` and `F_(ω+1) = ∅`. -/
theorem eg_rounds :
    S 0 = {0} ∧ S 1 = {0} ∪ {x | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)} ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 1 / (m : ℝ) + 1 / n ∈ S 2) ∧
    (∀ k, 1 ≤ k → rounds (S k) 1 = S (k - 1)) ∧
    (∀ k, IsClosed (S k)) ∧
    (∀ k : ℕ, rounds (S k) k = {0} ∧ rounds (S k) (k + 1) = ∅) ∧
    (∀ k, S k ⊆ Set.Icc 0 k) ∧
    (∀ k, 1 ≤ k → T k ⊆ Set.Icc ((1 / 2) ^ k) (3 / 2 * (1 / 2) ^ k)) ∧
    (∀ n k : ℕ, 1 ≤ k → ((rounds All n ∩ T k).Nonempty ↔ n ≤ k)) ∧
    rounds All ω = {0} ∧ rounds All (ω + 1) = ∅ := by
  refine ⟨S_zero, ?_, ?_, ?_, S_closed, rounds_S_end, fun k s hs => S_bounds hs,
    fun k hk x hx => T_bounds hk hx, ?_, All_omega, ?_⟩
  · ext x
    constructor
    · rintro ⟨l, len, pos, rfl⟩
      match l, len, pos with
      | [], _, _ => exact Or.inl (by simp [val])
      | [n], _, pos => exact Or.inr ⟨n, pos n (by simp), by simp [val]⟩
    · rintro (rfl | ⟨n, hn, rfl⟩)
      · exact zero_mem 1
      · exact ⟨[n], by simp, by simpa using hn, by simp [val]⟩
  · intro m n hm hn
    exact ⟨[m, n], by simp, by simp [hm, hn], by simp [val]⟩
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa using rounds_S 1 k
  · intro n k hk
    have p : (0 : ℝ) < (1 / 2) ^ k := by positivity
    constructor
    · rintro ⟨x, hx, hT⟩
      by_contra h
      have b := T_bounds hk hT
      have := (All_rounds hk _).subset ⟨hx, by linarith, by linarith⟩
      rw [rounds_S_empty (not_le.mp h)] at this
      simp at this
    · intro h
      exact ⟨_, All_left hk h, 0, zero_mem k, by simp⟩
  · have h := All_omega
    simp only [rounds] at h ⊢
    rw [erase_add_one, h, single_round]

end Arche.Lessons.Next.N8Ordinals.Rounds
