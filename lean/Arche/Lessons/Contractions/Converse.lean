import Mathlib

open Filter Topology Function Set

namespace Arche.Lessons.Contractions.Converse

variable {X : Type*} [MetricSpace X]

private lemma distinctTerms (u : ℕ → X) (hu : CauchySeq u)
    (bad : ∀ l, ¬ Tendsto u atTop (𝓝 l)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Injective (u ∘ a) := by
  have avoid (i : ℕ) : ∀ᶠ n in atTop, u n ≠ u i := by
    by_contra hn
    obtain ⟨φ,hφ,eq⟩ := Nat.exists_strictMono_subsequence (P := fun n => u n = u i)
      (by
        intro N
        by_contra! h
        exact hn (eventually_atTop.2 ⟨N+1,fun n hle => h n hle⟩))
    apply bad (u i)
    apply tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop
    rw [show u ∘ φ = fun _ => u i from funext eq]
    exact tendsto_const_nhds
  have nextTerm (m : ℕ) : ∃ k > m, ∀ i ≤ m, u k ≠ u i :=
    ((eventually_gt_atTop m).and
      ((eventually_all_finite (finite_Iic m)).mpr fun i _ => avoid i)).exists
  choose b hb hb' using nextTerm
  let a := fun n : ℕ => b^[n] 0
  have ha (n : ℕ) : a (n+1) = b (a n) := iterate_succ_apply' _ _ _
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun n => by rw [ha]; exact hb _
  have sep (i j : ℕ) (h : i < j) : u (a j) ≠ u (a i) := by
    cases j with
    | zero => omega
    | succ j => rw [ha]; exact hb' _ _ (mono.monotone (Nat.le_of_lt_succ h))
  refine ⟨a,mono,fun i j he => ?_⟩
  exact le_antisymm (le_of_not_gt fun h => sep j i h he)
    (le_of_not_gt fun h => sep i j h he.symm)

private lemma isolated (x : ℕ → X) (inj : Injective x)
    (bad : ∀ l (φ : ℕ → ℕ), StrictMono φ → ¬ Tendsto (x ∘ φ) atTop (𝓝 l))
    (n : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ m, m ≠ n → r ≤ dist (x n) (x m) := by
  let s := fun i : ℕ => if i < n then i else i+1
  have mono : StrictMono s := by
    intro i j h
    unfold s
    split_ifs <;> omega
  have closed : IsClosed (range (x ∘ s)) :=
    isClosed_range_of_not_tendsto fun l φ h => bad l (s ∘ φ) (mono.comp h)
  have out : x n ∉ range (x ∘ s) := by
    rintro ⟨i,hi⟩
    have e : s i = n := inj hi
    unfold s at e
    split at e <;> omega
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds out)
  refine ⟨r,hr,fun m hm => le_of_not_gt fun h => ?_⟩
  rw [dist_comm] at h
  apply hb (Metric.mem_ball.mpr h)
  rcases lt_or_gt_of_ne hm with hl|hl
  · exact ⟨m,by simp [s,hl]⟩
  · exact ⟨m-1,by simp [s,show ¬m-1 < n by omega,show m-1+1 = m by omega]⟩

private lemma advance (N : ℕ → ℕ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, n < k n ∧ N n ≤ k n := by
  let k : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (max 1 (N 0)) (fun n t => max (t+1) (N (n+1)))
  have mono : StrictMono k := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self (k n)) (le_max_left _ _)
  refine ⟨k,mono,fun n => ?_⟩
  induction n with
  | zero => exact ⟨le_max_left 1 (N 0),le_max_right _ _⟩
  | succ n ih => exact ⟨lt_of_le_of_lt ih.1 (mono (Nat.lt_succ_self n)),le_max_right _ _⟩

/-- ana.contract.converse.proof -/
theorem converse (X : Type*) [MetricSpace X] :
    CompleteSpace X ↔ ∀ A : Set X, A.Nonempty → IsClosed A →
      ∀ (T : A → A) (q : ℝ), 0 ≤ q → q < 1 →
      (∀ x y, dist (T x) (T y) ≤ q * dist x y) → ∃ p, T p = p := by
  constructor
  · intro h A ha hc T q hq hl ht
    let : Nonempty A := ha.to_subtype
    let : CompleteSpace A := hc.completeSpace_coe
    have c : ContractingWith ⟨q,hq⟩ T := ⟨hl,lipschitzWith_iff_dist_le_mul.mpr ht⟩
    exact ⟨_,c.fixedPoint_isFixedPt⟩
  intro hyp
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  by_contra! bad
  obtain ⟨a,ha,inj⟩ := distinctTerms u hu bad
  let x := u ∘ a
  have noLim (l : X) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ¬ Tendsto (x ∘ φ) atTop (𝓝 l) :=
    fun h => bad l (tendsto_nhds_of_cauchySeq_of_subseq hu (ha.comp hφ).tendsto_atTop h)
  have closed := isClosed_range_of_not_tendsto noLim
  choose r hr sep using isolated x inj noLim
  have cx : CauchySeq x := hu.comp_tendsto ha.tendsto_atTop
  choose N hN using fun n => Metric.cauchySeq_iff.mp cx (r n / 2) (half_pos (hr n))
  obtain ⟨k,hk,hk'⟩ := advance N
  let e := Equiv.ofInjective x inj
  let T := fun p : range x => e (k (e.symm p))
  have bound (n m : ℕ) (h : n < m) :
      dist (T (e n)) (T (e m)) ≤ 1/2 * dist (e n) (e m) := by
    simp only [T,Equiv.symm_apply_apply]
    change dist (x (k n)) (x (k m)) ≤ 1/2 * dist (x n) (x m)
    have hn := (hk' n).2
    linarith [hN n _ hn _ (hn.trans (hk h).le),sep n m h.ne']
  have lip (p t : range x) : dist (T p) (T t) ≤ 1/2 * dist p t := by
    obtain ⟨n,rfl⟩ := e.surjective p
    obtain ⟨m,rfl⟩ := e.surjective t
    rcases lt_trichotomy n m with h|h|h
    · exact bound n m h
    · simp [h]
    · rw [dist_comm,dist_comm (e n)]; exact bound m n h
  obtain ⟨p,hp⟩ := hyp _ (range_nonempty x) closed T (1/2) (by norm_num) (by norm_num) lip
  obtain ⟨n,rfl⟩ := e.surjective p
  simp only [T,Equiv.symm_apply_apply] at hp
  exact (hk' n).1.ne' (e.injective hp)
