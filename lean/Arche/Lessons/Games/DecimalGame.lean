import Arche.Lessons.Games.BanachMazur
import Mathlib.Analysis.Real.OfDigits

namespace Arche.Lessons.Games.DecimalGame
open OpenGames Shared BanachMazur Set
open scoped Topology

/-- The second player has a winning strategy in the game of Banach and Mazur for `A` in `ℝ`. -/
def SecondHas (A : Set ℝ) : Prop := ∃ s, Winning rule 1 (secondWins A) s

/-- The first player has a winning strategy in the game of Banach and Mazur for `A` in `ℝ`. -/
def FirstHas (A : Set ℝ) : Prop := ∃ s, Winning rule 0 (secondWins A)ᶜ s

lemma exclusive {A : Set ℝ} : ¬ (FirstHas A ∧ SecondHas A) := by
  rintro ⟨⟨s,hs⟩,t,ht⟩
  obtain ⟨x,_,h,k⟩ := not_both hs ht
  exact h k

lemma ofMeagre {A : Set ℝ} : Meagre A → SecondHas A := by
  rintro ⟨N,hN,rfl⟩
  exact ⟨remove N,step1 hN⟩

/-- The numbers of `[0,1]` that have a decimal expansion without the digit `7`. -/
def noSeven : Set ℝ := {x | ∃ d : ℕ → Fin 10, (∀ i, d i ≠ 7) ∧ Real.ofDigits d = x}

/-- Step 1 for (a). The set `ℚ` is a countable union of points. -/
lemma rationalsMeagre : Meagre (range ((↑) : ℚ → ℝ)) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  refine ⟨fun n => {(q n : ℝ)},fun n U hU sub => ?_,?_⟩
  · rw [closure_singleton] at sub
    by_contra ne
    obtain ⟨z,hz,h⟩ := (dense_compl_singleton (q n : ℝ)).inter_open_nonempty U hU
      (ne_empty_iff_nonempty.mp ne)
    exact h (sub hz)
  · rw [iUnion_singleton_eq_range]
    exact (hq.range_comp ((↑) : ℚ → ℝ)).symm

lemma closedSet : IsClosed noSeven := by
  have cl : IsClosed {d : ℕ → Fin 10 | ∀ i, d i ≠ 7} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i =>
      (isClosed_discrete ({7}ᶜ : Set (Fin 10))).preimage
        (show Continuous fun d : ℕ → Fin 10 => d i from continuous_apply i)
  exact (cl.isCompact.image Real.continuous_ofDigits).isClosed

lemma head (d : ℕ → Fin 10) (k : ℕ) :
    ∃ N : ℤ, (10:ℝ)^k * ∑ i ∈ Finset.range k, Real.ofDigitsTerm d i = N := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    refine ⟨10*N + (d k).val,?_⟩
    rw [Finset.sum_range_succ,mul_add,pow_succ,mul_right_comm,hN,Real.ofDigitsTerm]
    push_cast
    field_simp
    ring

/-- If `10m + 7 < 10^(k+1) x < 10m + 8`, then in each expansion of `x` the digit number `k` is `7`. -/
lemma sevenOccurs {d : ℕ → Fin 10} {k : ℕ} {m : ℤ} (l : 10*m+7 < 10^(k+1) * Real.ofDigits d)
    (r : 10^(k+1) * Real.ofDigits d < 10*m+8) : d k = 7 := by
  obtain ⟨N,hN⟩ := head d k
  have e : 10^(k+1) * Real.ofDigits d =
      10*N + (d k).val + Real.ofDigits (fun i => d (i+(k+1))) := by
    rw [Real.ofDigits_eq_sum_add_ofDigits d (k+1),Finset.sum_range_succ,← hN,Real.ofDigitsTerm]
    push_cast
    field_simp
    ring
  have a := Real.ofDigits_nonneg fun i => d (i+(k+1))
  have b := Real.ofDigits_le_one fun i => d (i+(k+1))
  rw [e] at l r
  have up : 10*N + (d k).val < 10*m+8 := by
    exact_mod_cast (show (10*N + (d k).val : ℝ) < 10*m+8 by linarith)
  have low : 10*m+6 < 10*N + (d k).val := by
    exact_mod_cast (show (10*m+6 : ℝ) < 10*N + (d k).val by linarith)
  have := (d k).isLt
  exact Fin.ext (show (d k).val = 7 by omega)

/-- Step 1 for (c). Each open interval contains an interval of numbers in whose expansions a `7`
occurs, so the closed set `noSeven` contains no nonempty open set. -/
lemma sevenMeagre {A : Set ℝ} (hA : A ⊆ noSeven) : Meagre A := by
  refine ⟨fun _ => A,fun _ U hU sub => ?_,(iUnion_const A).symm⟩
  by_contra ne
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp ne
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hr (show (1/10 : ℝ) < 1 by norm_num)
  let m := ⌊10^k * x⌋
  have p : (0:ℝ) < 10^k := by positivity
  have hk : 1 < r * 10^k := by
    rwa [one_div,inv_pow,inv_lt_iff_one_lt_mul₀ p] at hk
  -- the numbers between `(10m+7)/10^(k+1)` and `(10m+8)/10^(k+1)` lie in `U`
  have inside (y : ℝ) (l : 10*m+7 < 10^(k+1)*y) (u : 10^(k+1)*y < 10*m+8) : y ∈ U := by
    apply ball
    have a := Int.floor_le (10^k * x)
    have b := Int.lt_floor_add_one (10^k * x)
    rw [pow_succ] at l u
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor
    · by_contra! h
      nlinarith
    · by_contra! h
      nlinarith
  have mid : (10:ℝ)^(k+1) * ((10*m+7.5)/10^(k+1)) = 10*m+7.5 := by field_simp
  obtain ⟨d,no,e⟩ := closure_minimal hA closedSet
    (sub (inside ((10*m+7.5)/10^(k+1)) (by rw [mid]; linarith) (by rw [mid]; linarith)))
  rw [← e] at mid
  exact no k (sevenOccurs (m := m) (by rw [mid]; linarith) (by rw [mid]; linarith))

lemma interval {V : Set ℝ} (hV : IsOpen V) (ne : V.Nonempty) (q : ℝ) :
    ∃ a b, a < b ∧ Icc a b ⊆ V ∧ q ∉ Icc a b := by
  obtain ⟨x,hx,hq⟩ := (dense_compl_singleton q).inter_open_nonempty V hV ne
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hV.inter isOpen_compl_singleton).mem_nhds ⟨hx,hq⟩)
  rw [Real.closedBall_eq_Icc] at sub
  exact ⟨x-r,x+r,by linarith,fun z hz => (sub hz).1,fun h => (sub h).2 rfl⟩

/-- The strategy in (b), for a list `q` of the rational numbers: in the `n`-th move the first player
chooses a bounded open interval whose closure lies in the last move (or in `ℝ` at the beginning) and
does not contain `q n`. -/
def Describes (q : ℕ → ℚ) (s : Strategy (Set ℝ)) : Prop :=
  ∀ (n : ℕ) (x : Play (Set ℝ)), IsOpen (before x (2*n)) → (before x (2*n)).Nonempty →
    ∃ a b : ℝ, a < b ∧ s (2*n) (hist x (2*n)) = Ioo a b ∧ closure (Ioo a b) ⊆ before x (2*n) ∧
      (q n : ℝ) ∉ closure (Ioo a b)

lemma exists_describes (q : ℕ → ℚ) : ∃ s, Describes q s := by
  have h (V : Set ℝ) (n : ℕ) : ∃ I : Set ℝ, IsOpen V → V.Nonempty →
      ∃ a b : ℝ, a < b ∧ I = Ioo a b ∧ closure (Ioo a b) ⊆ V ∧ (q n : ℝ) ∉ closure (Ioo a b) := by
    by_cases c : IsOpen V ∧ V.Nonempty
    · obtain ⟨a,b,lt,sub,no⟩ := interval c.1 c.2 (q n)
      refine ⟨Ioo a b,fun _ _ => ⟨a,b,lt,rfl,?_⟩⟩
      rw [closure_Ioo lt.ne]
      exact ⟨sub,no⟩
    · exact ⟨∅,fun u v => (c ⟨u,v⟩).elim⟩
  choose I hI using h
  refine ⟨fun k u => I (before (fill univ u) k) (k/2),fun n x o ne => ?_⟩
  simp only [before_hist x le_rfl,show 2*n/2 = n by omega]
  exact hI _ n o ne

/-- Step 2. In (b) this strategy wins: the closures decrease and are compact, and a common point is
not rational. -/
lemma step2 {q : ℕ → ℚ} (hq : Function.Surjective q) {s : Strategy (Set ℝ)}
    (hs : Describes q s) : Winning rule 0 (secondWins {x | Irrational x})ᶜ s := by
  have last (x : Play (Set ℝ)) (n : ℕ) (old : ∀ k < 2*n, rule k x) :
      IsOpen (before x (2*n)) ∧ (before x (2*n)).Nonempty := by
    cases n with
    | zero => exact ⟨isOpen_univ,univ_nonempty⟩
    | succ n => exact ⟨(old (2*n+1) (by omega)).1,(old (2*n+1) (by omega)).2.1⟩
  constructor
  · intro x n hn old f
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k := ⟨n/2,by omega⟩
    obtain ⟨o,ne⟩ := last x k old
    obtain ⟨a,b,lt,e,sub,-⟩ := hs k x o ne
    rw [rule,f _ le_rfl hn,e]
    exact ⟨isOpen_Ioo,nonempty_Ioo.mpr lt,subset_closure.trans sub⟩
  intro x ok f
  have move (n : ℕ) : IsCompact (closure (x (2*n))) ∧ closure (x (2*n)) ⊆ before x (2*n) ∧
      (q n : ℝ) ∉ closure (x (2*n)) := by
    obtain ⟨o,ne⟩ := last x n fun k _ => ok k
    obtain ⟨a,b,lt,e,sub,no⟩ := hs n x o ne
    rw [f (2*n) (Nat.zero_le _) (by omega),e]
    exact ⟨by rw [closure_Ioo lt.ne]; exact isCompact_Icc,sub,no⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closure (x (2*n)))
    (fun n => (move (n+1)).2.1.trans ((ok (2*n+1)).2.2.trans subset_closure))
    (fun n => (ok (2*n)).2.1.closure) (move 0).1 (fun n => isClosed_closure)
  rw [mem_iInter] at hz
  intro empty
  refine (empty ▸ ⟨mem_iInter.mpr fun n => (move (n+1)).2.1 (hz (n+1)),?_⟩ : z ∈ (∅ : Set ℝ))
  rintro ⟨r,rfl⟩
  obtain ⟨n,rfl⟩ := hq r
  exact (move n).2.2 (hz n)

/-- `x.logic.games.rationals.solution`. For (a) the rational numbers the second player has a winning
strategy, for (b) the irrational numbers the first player has one, namely each strategy as described
(and there is one), and for (c) the second player has one, for every set of numbers that have an
expansion without `7`, whatever is agreed about numbers with two expansions; the numbers of `[0,1]` without a `7` in any
of their expansions are such a set too. In each case the other player has none. -/
theorem rationals :
    (SecondHas (range ((↑) : ℚ → ℝ)) ∧ ¬ FirstHas (range ((↑) : ℚ → ℝ))) ∧
    ((∀ q : ℕ → ℚ, Function.Surjective q → (∃ s, Describes q s) ∧
        ∀ s, Describes q s → Winning rule 0 (secondWins {x | Irrational x})ᶜ s) ∧
      FirstHas {x | Irrational x} ∧ ¬ SecondHas {x | Irrational x}) ∧
    (∀ A ⊆ noSeven, SecondHas A ∧ ¬ FirstHas A) ∧
    {x ∈ Icc (0:ℝ) 1 | ∀ d : ℕ → Fin 10, Real.ofDigits d = x → ∀ i, d i ≠ 7} ⊆ noSeven := by
  have second {A : Set ℝ} (h : Meagre A) : SecondHas A ∧ ¬ FirstHas A :=
    ⟨ofMeagre h,fun k => exclusive ⟨k,ofMeagre h⟩⟩
  refine ⟨second rationalsMeagre,?_,fun A hA => second (sevenMeagre hA),fun x hx => ?_⟩
  on_goal 2 =>
    obtain ⟨d,-,e⟩ := Real.ofDigits_SurjOn (b := 10) (by norm_num) hx.1
    exact ⟨d,hx.2 d e,e⟩
  have first : FirstHas {x | Irrational x} := by
    obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
    obtain ⟨s,hs⟩ := exists_describes q
    exact ⟨s,step2 hq hs⟩
  exact ⟨fun q hq => ⟨exists_describes q,fun s hs => step2 hq hs⟩,first,
    fun k => exclusive ⟨first,k⟩⟩

end Arche.Lessons.Games.DecimalGame
