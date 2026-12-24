import Mathlib

noncomputable section
open Set Filter MeasureTheory Metric Function Topology
namespace Arche.Lessons.Contractions.ArzelaAscoli

variable {K V : Type*} [MetricSpace K] [CompactSpace K] [MetricSpace V]

lemma nets (δ : ℝ) (hd : 0 < δ) :
    ∃ S : Finset K, ∀ x : K, ∃ p ∈ S, dist x p < δ := by
  by_contra! h
  obtain ⟨x,_,sep⟩ := exists_seq_of_forall_finset_exists (fun _ : K => True)
    (fun p y => δ ≤ dist y p) (by
      intro S _
      obtain ⟨y,hy⟩ := h S
      exact ⟨y,trivial,hy⟩)
  obtain ⟨v,φ,hφ,hv⟩ := CompactSpace.tendsto_subseq x
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq δ hd
  exact (sep _ _ (hφ (Nat.lt_succ_self N))).not_gt (hN (N+1) (by omega) N le_rfl)

omit [MetricSpace K] [CompactSpace K] in
lemma diagonal (f : ℕ → K → V) (p : ℕ → K) {S : Set V} (hs : IsCompact S)
    (bd : ∀ n x, f n x ∈ S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ v, Tendsto (fun n => f (φ n) (p i)) atTop (𝓝 v) := by
  have pick : ∀ i (r : ℕ → ℕ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ v, Tendsto (fun n => f (r (σ n)) (p i)) atTop (𝓝 v) := by
    intro i r
    obtain ⟨v,_,σ,hσ,h⟩ := hs.tendsto_subseq (x := fun n => f (r n) (p i)) (fun _ => bd _ _)
    exact ⟨σ,hσ,v,h⟩
  choose σ inc lim using pick
  let row : ℕ → ℕ → ℕ := Nat.rec id (fun i r => r ∘ σ i r)
  have next (i n : ℕ) : row (i+1) n = row i (σ i (row i) n) := rfl
  have mono : ∀ i, StrictMono (row i) := by
    intro i
    induction i with
    | zero => exact strictMono_id
    | succ i ih => exact ih.comp (inc i _)
  let φ := fun n => row (n+1) n
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (mono (n+1)) ((Nat.lt_succ_self n).trans_le ((inc (n+1) (row (n+1))).id_le (n+1)))
  have tail : ∀ i j, i ≤ j → ∀ n, ∃ m ≥ n, row j n = row i m := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact fun n => ⟨n,le_rfl,rfl⟩
    | succ j _ ih =>
      intro n
      obtain ⟨m,hm,e⟩ := ih (σ j (row j) n)
      exact ⟨m,((inc j _).id_le n).trans hm,e⟩
  refine ⟨φ,hφ,fun i => ?_⟩
  obtain ⟨v,hv⟩ := lim i (row i)
  refine ⟨v,Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hv ε he
  refine ⟨max N i, fun n hn => ?_⟩
  obtain ⟨m,hm,e⟩ := tail (i+1) (n+1) (by omega) n
  unfold φ
  rw [e,next]
  exact hN m (by omega)

/-- ana.contract.arzela-ascoli.proof. Finite nets, nested subsequences, and the sup metric. -/
theorem extract [Nonempty K] [ProperSpace V] (f : ℕ → K → V) {o : V} {M : ℝ}
    (bd : ∀ n x, dist (f n x) o ≤ M)
    (eqc : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ n x y, dist x y < δ → dist (f n x) (f n y) ≤ ε) :
    ∃ (φ : ℕ → ℕ) (g : C(K,V)), StrictMono φ ∧ TendstoUniformly (fun n => f (φ n)) g atTop := by
  choose E cover using fun j : ℕ => nets (K := K) (1/((j:ℝ)+1)) (by positivity)
  have count := Set.countable_iUnion (fun j => (E j).countable_toSet)
  obtain ⟨z,hz,_⟩ := cover 0 (Classical.arbitrary K)
  obtain ⟨p,hp⟩ := count.exists_eq_range ⟨z,mem_iUnion.mpr ⟨0,hz⟩⟩
  obtain ⟨φ,hφ,lim⟩ := diagonal f p (isCompact_closedBall o M) bd
  have cont (n : ℕ) : Continuous (f n) := by
    apply Metric.continuous_iff.mpr
    intro x ε he
    obtain ⟨δ,hd,h⟩ := eqc (ε/2) (by positivity)
    exact ⟨δ,hd,fun y hy => (h n y x hy).trans_lt (by linarith)⟩
  let G : ℕ → C(K,V) := fun n => ⟨f (φ n),cont _⟩
  have cauchy : CauchySeq G := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    have ep : 0 < ε/4 := by positivity
    obtain ⟨δ,hd,h⟩ := eqc _ ep
    obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)).exists
    have finite : ∀ᶠ N in atTop, ∀ x ∈ E j, ∀ m ≥ N, ∀ n ≥ N,
        dist (G m x) (G n x) < ε/4 := by
      apply (E j).eventually_all.mpr
      intro x hx
      have hx' : x ∈ range p := hp ▸ mem_iUnion.mpr ⟨j,hx⟩
      obtain ⟨i,rfl⟩ := hx'
      obtain ⟨v,hv⟩ := lim i
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq _ ep
      exact (eventually_ge_atTop N).mono fun _ hn m hm n hn' => hN m (hn.trans hm) n (hn.trans hn')
    obtain ⟨N,hN⟩ := finite.exists
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt
      ((ContinuousMap.dist_le (show 0 ≤ ε/4 + ε/4 + ε/4 by positivity)).mpr ?_) (by linarith)⟩
    intro x
    obtain ⟨y,hy,hdist⟩ := cover j x
    have d := hdist.trans hj
    exact (dist_triangle4 _ (G m y) (G n y) _).trans (add_le_add
      (add_le_add (h (φ m) x y d) (hN y hy m hm n hn).le)
      (h (φ n) y x (by rwa [dist_comm])))
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete cauchy
  exact ⟨φ,g,hφ,ContinuousMap.tendsto_iff_tendstoUniformly.mp hg⟩

end Arche.Lessons.Contractions.ArzelaAscoli
