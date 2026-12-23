import Arche.Lessons.ProofTheory.Sequents

/-!
`logic.proof-theory.calculus.proof`: the cut-free rules are complete (a search tree and an infinite
branch), the cut can be avoided, and cut-free derivations contain only instances of parts.
-/

namespace Arche.Lessons.ProofTheory.Calculus

open FirstOrder Sequents

universe u v w

variable {L : Language.{u, v}} {n m : ℕ}

/-! ### Step 1: provable sequents are true in all structures -/

/-- Changing the value of a parameter that does not occur changes nothing. -/
theorem same_update {M : Type w} (S : L.Structure M) (e : ℕ → M) (c : ℕ) (a : M) {A : Fm L n}
    (h : Sym.par c ∉ A.sym) : ∀ s ∈ A.sym, Same S (Function.update e c a) S e s := by
  rintro (R | f | k) hs
  · exact fun _ => Iff.rfl
  · exact fun _ => rfl
  · have : k ≠ c := by rintro rfl; exact h hs
    simp [Same, this]

/-- Step 1. Every provable sequent, with or without cuts, is true in every nonempty structure. -/
theorem sound {cut : Prop} {Γ : Sequent L} (d : Deriv cut Γ) {M : Type w} [Nonempty M]
    (S : L.Structure M) : ∀ e : ℕ → M, TrueSeq S e (Γ : Set (Fm L 0)) := by
  induction d with
  | top Γ => exact fun e => ⟨.top, by simp, trivial⟩
  | ax Γ R ts =>
    intro e
    by_cases h : (Fm.rel R ts).True S e
    · exact ⟨_, by simp, h⟩
    · exact ⟨.nrel R ts, by simp, h⟩
  | and Γ A B _ _ hA hB =>
    intro e
    obtain ⟨F, hF, h⟩ := hA e
    obtain ⟨G, hG, h'⟩ := hB e
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hF hG
    rcases hF with rfl | hF
    · rcases hG with rfl | hG
      · exact ⟨.and F G, by simp, h, h'⟩
      · exact ⟨G, by simp_all, h'⟩
    · exact ⟨F, by simp_all, h⟩
  | or Γ A B _ ih =>
    intro e
    obtain ⟨F, hF, h⟩ := ih e
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hF
    rcases hF with rfl | rfl | hF
    · exact ⟨.or F B, by simp, .inl h⟩
    · exact ⟨.or A F, by simp, .inr h⟩
    · exact ⟨F, by simp_all, h⟩
  | all Γ A c hΓ hA _ ih =>
    intro e
    by_contra hn
    have h1 : ¬ (Fm.all A).True S e := fun h => hn ⟨_, by simp, h⟩
    obtain ⟨a, ha⟩ := not_forall.1 h1
    obtain ⟨F, hF, h⟩ := ih (Function.update e c a)
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hF
    rcases hF with rfl | hF
    · rw [Fm.true_inst] at h
      have hv : val S (Function.update e c a) ![] (par c : Tm L 0) = a := by
        change Function.update e c a c = a
        simp
      rw [hv, Fm.holds_congr A _ (same_update S e c a hA)] at h
      exact ha h
    · exact hn ⟨F, by simp [hF], (Fm.holds_congr F _ (same_update S e c a (hΓ F hF))).1 h⟩
  | ex Γ A t _ ih =>
    intro e
    obtain ⟨F, hF, h⟩ := ih e
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hF
    rcases hF with rfl | hF
    · exact ⟨.ex A, by simp, _, (Fm.true_inst S e A t).1 h⟩
    · exact ⟨F, by simp_all, h⟩
  | cut Γ A _ _ _ hA hB =>
    intro e
    obtain ⟨F, hF, h⟩ := hA e
    obtain ⟨G, hG, h'⟩ := hB e
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hF hG
    rcases hF with rfl | hF
    · rcases hG with rfl | hG
      · exact absurd h ((Fm.holds_neg S e F _).1 h')
      · exact ⟨G, hG, h'⟩
    · exact ⟨F, hF, h⟩

/-! ### Step 2: the search tree -/

theorem exists_fresh (Γ : Sequent L) : ∃ c, Fresh c Γ := by
  have hfin : (⋃ F ∈ Γ, {c : ℕ | Sym.par c ∈ F.sym}).Finite := by
    refine Γ.finite_toSet.biUnion fun F _ => F.sym_finite.preimage ?_
    intro a _ b _ h
    simpa using h
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  exact ⟨c, fun F hF h => hc (Set.mem_biUnion (x := F) hF h)⟩

/-- A new parameter for the sequent. -/
noncomputable def fresh (Γ : Sequent L) : ℕ := (exists_fresh Γ).choose

theorem fresh_spec (Γ : Sequent L) : Fresh (fresh Γ) Γ := (exists_fresh Γ).choose_spec

/-- The successors of a vertex `Γ` of the tree when the pair `(F, t)` is looked at. -/
noncomputable def succs (F : Fm L 0) (t : Tm L 0) (Γ : Sequent L) : Finset (Sequent L) :=
  if F ∈ Γ then
    match F with
    | .and A B => {insert A Γ, insert B Γ}
    | .or A B => {insert A (insert B Γ)}
    | .all A => {insert (A.inst (par (fresh Γ))) Γ}
    | .ex A => {insert (A.inst t) Γ}
    | _ => {Γ}
  else {Γ}

/-- A branch stops here: the sequent contains `⊤` or some `P` and `¬P`. -/
def Closed (Γ : Sequent L) : Prop :=
  .top ∈ Γ ∨ ∃ (k : ℕ) (R : L.Relations k) (ts : Fin k → Tm L 0), .rel R ts ∈ Γ ∧ .nrel R ts ∈ Γ

theorem Closed.cutFree {Γ : Sequent L} (h : Closed Γ) : CutFree Γ := by
  rcases h with h | ⟨k, R, ts, h, h'⟩
  · have := Deriv.top (cut := False) Γ
    rw [Finset.insert_eq_of_mem h] at this
    exact ⟨this⟩
  · have := Deriv.ax (cut := False) Γ R ts
    rw [Finset.insert_eq_of_mem h', Finset.insert_eq_of_mem h] at this
    exact ⟨this⟩

/-- Each vertex follows from its successors. -/
theorem cutFree_of_succs {F : Fm L 0} {t : Tm L 0} {Γ : Sequent L}
    (h : ∀ Δ ∈ succs F t Γ, CutFree Δ) : CutFree Γ := by
  unfold succs at h
  split_ifs at h with hF
  · have key : ∀ F', F' ∈ Γ → CutFree (insert F' Γ) → CutFree Γ := fun F' h1 h2 => by
      rwa [Finset.insert_eq_of_mem h1] at h2
    cases F with
    | and A B =>
      obtain ⟨d₁⟩ := h (insert A Γ) (by simp)
      obtain ⟨d₂⟩ := h (insert B Γ) (by simp)
      exact key _ hF ⟨.and Γ A B d₁ d₂⟩
    | or A B =>
      obtain ⟨d⟩ := h _ (Finset.mem_singleton_self _)
      exact key _ hF ⟨.or Γ A B d⟩
    | all A =>
      obtain ⟨d⟩ := h _ (Finset.mem_singleton_self _)
      exact key _ hF ⟨.all Γ A _ (fresh_spec Γ) (fresh_spec Γ _ hF) d⟩
    | ex A =>
      obtain ⟨d⟩ := h _ (Finset.mem_singleton_self _)
      exact key _ hF ⟨.ex Γ A t d⟩
    | _ => exact h Γ (by simp)
  · exact h Γ (by simp)

/-- No formula disappears from below to above. -/
theorem subset_of_succs {F : Fm L 0} {t : Tm L 0} {Γ Δ : Sequent L} (h : Δ ∈ succs F t Γ) :
    Γ ⊆ Δ := by
  unfold succs at h
  split_ifs at h with hF
  · cases F <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h
    case and => rcases h with rfl | rfl <;> exact Finset.subset_insert _ _
    case or => subst h; exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    all_goals subst h
    case all | ex => exact Finset.subset_insert _ _
    all_goals exact subset_rfl
  · rw [Finset.mem_singleton.1 h]

/-- In the tree above `Γ`, where the pair number `n` is looked at first, all branches end. -/
inductive Ends (pair : ℕ → Fm L 0 × Tm L 0) : ℕ → Sequent L → Prop
  | leaf {n Γ} : Closed Γ → Ends pair n Γ
  | node {n Γ} : (∀ Δ ∈ succs (pair n).1 (pair n).2 Γ, Ends pair (n + 1) Δ) → Ends pair n Γ

/-- A tree in which all branches end is a proof. -/
theorem Ends.cutFree {pair : ℕ → Fm L 0 × Tm L 0} {n : ℕ} {Γ : Sequent L} (h : Ends pair n Γ) :
    CutFree Γ := by
  induction h with
  | leaf h => exact h.cutFree
  | node _ ih => exact cutFree_of_succs ih

/-- `β` is an infinite branch of the search tree above `Γ`. -/
structure Branch (pair : ℕ → Fm L 0 × Tm L 0) (Γ : Sequent L) (β : ℕ → Sequent L) : Prop where
  zero : β 0 = Γ
  succ (n : ℕ) : β (n + 1) ∈ succs (pair n).1 (pair n).2 (β n)
  notClosed (n : ℕ) : ¬ Closed (β n)

/-- Kőnig's lemma for the search tree: a vertex above which not all branches end has a successor
of the same kind. -/
theorem exists_branch {pair : ℕ → Fm L 0 × Tm L 0} {Γ : Sequent L} (h : ¬ Ends pair 0 Γ) :
    ∃ β, Branch pair Γ β := by
  have next : ∀ n (Δ : {Δ : Sequent L // ¬ Ends pair n Δ}),
      ∃ Δ' : {Δ : Sequent L // ¬ Ends pair (n + 1) Δ},
        Δ'.1 ∈ succs (pair n).1 (pair n).2 Δ.1 := by
    rintro n ⟨Δ, hΔ⟩
    by_contra hn
    refine hΔ (.node fun Δ' h' => ?_)
    by_contra h''
    exact hn ⟨⟨Δ', h''⟩, h'⟩
  choose g hg using next
  let β : (n : ℕ) → {Δ : Sequent L // ¬ Ends pair n Δ} := fun n => Nat.rec ⟨Γ, h⟩ g n
  exact ⟨fun n => (β n).1, rfl, fun n => hg n (β n), fun n hc => (β n).2 (.leaf hc)⟩

/-- Formulas of bounded depth are countable, hence all formulas. -/
theorem countable_fm [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)] :
    Countable (Fm L n) := by
  let D : ℕ → (n : ℕ) → Set (Fm L n) := fun d => Nat.rec (fun _ => ∅) (fun _ D n =>
    {.top} ∪ {.bot} ∪ (Set.range fun p : Σ k : (Σ k, L.Relations k), (Fin k.1 → Tm L n) =>
        Fm.rel p.1.2 p.2)
      ∪ (Set.range fun p : Σ k : (Σ k, L.Relations k), (Fin k.1 → Tm L n) => Fm.nrel p.1.2 p.2)
      ∪ Set.image2 .and (D n) (D n) ∪ Set.image2 .or (D n) (D n)
      ∪ Fm.all '' D (n + 1) ∪ Fm.ex '' D (n + 1)) d
  have hD : ∀ d n, (D d n).Countable := by
    intro d
    induction d with
    | zero => exact fun n => Set.countable_empty
    | succ d ih =>
      intro n
      have h1 := ih n
      have h2 := ih (n + 1)
      exact (((((((Set.countable_singleton _).union (Set.countable_singleton _)).union
        (Set.countable_range _)).union (Set.countable_range _)).union (h1.image2 h1 _)).union
        (h1.image2 h1 _)).union (h2.image _)).union (h2.image _)
  have step : ∀ d n, D d n ⊆ D (d + 1) n := by
    intro d
    induction d with
    | zero => exact fun n => Set.empty_subset _
    | succ d ih =>
      intro n
      exact Set.union_subset_union (Set.union_subset_union (Set.union_subset_union
        (Set.union_subset_union subset_rfl (Set.image2_subset (ih n) (ih n)))
        (Set.image2_subset (ih n) (ih n))) (Set.image_mono (ih _))) (Set.image_mono (ih _))
  have mono : ∀ n, Monotone fun d => D d n := fun n => monotone_nat_of_le_succ fun d => step d n
  have all : ∀ {n} (F : Fm L n), ∃ d, F ∈ D d n := by
    intro n F
    induction F with
    | top => exact ⟨1, by simp [D]⟩
    | bot => exact ⟨1, by simp [D]⟩
    | @rel _ k R ts =>
      exact ⟨1, .inl <| .inl <| .inl <| .inl <| .inl <| .inr ⟨⟨⟨k, R⟩, ts⟩, rfl⟩⟩
    | @nrel _ k R ts => exact ⟨1, .inl <| .inl <| .inl <| .inl <| .inr ⟨⟨⟨k, R⟩, ts⟩, rfl⟩⟩
    | and A B hA hB =>
      obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hB
      exact ⟨max a b + 1, .inl <| .inl <| .inl <| .inr ⟨A, mono _ (le_max_left a b) ha, B,
        mono _ (le_max_right a b) hb, rfl⟩⟩
    | or A B hA hB =>
      obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hB
      exact ⟨max a b + 1, .inl <| .inl <| .inr ⟨A, mono _ (le_max_left a b) ha, B,
        mono _ (le_max_right a b) hb, rfl⟩⟩
    | all A h => obtain ⟨d, h⟩ := h; exact ⟨d + 1, .inl <| .inr ⟨A, h, rfl⟩⟩
    | ex A h => obtain ⟨d, h⟩ := h; exact ⟨d + 1, .inr ⟨A, h, rfl⟩⟩
  rw [← Set.countable_univ_iff]
  exact (Set.countable_iUnion fun d => hD d n).mono fun F _ => Set.mem_iUnion.2 (all F)

/-- All pairs can be numbered so that each occurs infinitely often. -/
theorem exists_pairs [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)] :
    ∃ pair : ℕ → Fm L 0 × Tm L 0, ∀ p N, ∃ n ≥ N, pair n = p := by
  have := countable_fm (L := L) (n := 0)
  have : Nonempty (Fm L 0 × Tm L 0) := ⟨.top, par 0⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Fm L 0 × Tm L 0)
  refine ⟨fun n => f n.unpair.1, fun p N => ?_⟩
  obtain ⟨k, rfl⟩ := hf p
  exact ⟨Nat.pair k N, Nat.right_le_pair k N, by simp⟩

/-- The formulas on a branch. -/
def onBranch (β : ℕ → Sequent L) : Set (Fm L 0) := {F | ∃ n, F ∈ β n}

/-- Step 2. The set of the formulas on an infinite branch has the closure properties. -/
structure Saturated (Θ : Set (Fm L 0)) : Prop where
  top : .top ∉ Θ
  ax {k} (R : L.Relations k) (ts) : .nrel R ts ∈ Θ → .rel R ts ∉ Θ
  and {A B} : .and A B ∈ Θ → A ∈ Θ ∨ B ∈ Θ
  or {A B} : .or A B ∈ Θ → A ∈ Θ ∧ B ∈ Θ
  all {A} : .all A ∈ Θ → ∃ c, A.inst (par c) ∈ Θ
  ex {A} : .ex A ∈ Θ → ∀ t, A.inst t ∈ Θ

theorem Branch.saturated {pair : ℕ → Fm L 0 × Tm L 0} (hp : ∀ p N, ∃ n ≥ N, pair n = p)
    {Γ : Sequent L} {β : ℕ → Sequent L} (h : Branch pair Γ β) : Saturated (onBranch β) := by
  have mono : Monotone β := monotone_nat_of_le_succ fun n => subset_of_succs (h.succ n)
  have look : ∀ F ∈ onBranch β, ∀ t, ∃ n, F ∈ β n ∧ β (n + 1) ∈ succs F t (β n) := by
    rintro F ⟨N, hN⟩ t
    obtain ⟨n, hn, hpn⟩ := hp (F, t) N
    have := h.succ n
    rw [hpn] at this
    exact ⟨n, mono hn hN, this⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact h.notClosed n (.inl hn)
  · rintro k R ts ⟨a, ha⟩ ⟨b, hb⟩
    exact h.notClosed (max a b)
      (.inr ⟨k, R, ts, mono (le_max_right a b) hb, mono (le_max_left a b) ha⟩)
  · intro A B hF
    obtain ⟨n, hn, hs⟩ := look _ hF (par 0)
    simp only [succs, ite_eq_left hn, Finset.mem_insert, Finset.mem_singleton] at hs
    exact hs.imp (fun hs => ⟨n + 1, by simp [hs]⟩) fun hs => ⟨n + 1, by simp [hs]⟩
  · intro A B hF
    obtain ⟨n, hn, hs⟩ := look _ hF (par 0)
    simp only [succs, ite_eq_left hn, Finset.mem_singleton] at hs
    exact ⟨⟨n + 1, by simp [hs]⟩, ⟨n + 1, by simp [hs]⟩⟩
  · intro A hF
    obtain ⟨n, hn, hs⟩ := look _ hF (par 0)
    simp only [succs, ite_eq_left hn, Finset.mem_singleton] at hs
    exact ⟨fresh (β n), n + 1, by simp [hs]⟩
  · intro A hF t
    obtain ⟨n, hn, hs⟩ := look _ hF t
    simp only [succs, ite_eq_left hn, Finset.mem_singleton] at hs
    exact ⟨n + 1, by simp [hs]⟩

/-! ### Step 3: the structure of the closed terms -/

theorem subT_subT {k : ℕ} (τ : Fin m → Tm L k) (σ : Fin n → Tm L m) (t : Tm L n) :
    subT τ (subT σ t) = subT (fun i => subT τ (σ i)) t := by
  induction t with
  | var a => rcases a with _ | _ <;> rfl
  | func f ts ih => exact congrArg (Language.Term.func f) (funext ih)

theorem subT_bv (t : Tm L n) : subT bv t = t := by
  induction t with
  | var a => rcases a with _ | _ <;> rfl
  | func f ts ih => exact congrArg (Language.Term.func f) (funext ih)

theorem up_up {k : ℕ} (τ : Fin m → Tm L k) (σ : Fin n → Tm L m) :
    (fun i => subT (up τ) (up σ i)) = up fun i => subT τ (σ i) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [up, subT, Language.Term.subst]
  | cast i =>
    simp only [up, Fin.snoc_castSucc, subT_subT]
    congr 1
    funext j
    simp [subT, Language.Term.subst]

theorem sub_sub (A : Fm L n) : ∀ {m k : ℕ} (τ : Fin m → Tm L k) (σ : Fin n → Tm L m),
    (A.sub σ).sub τ = A.sub fun i => subT τ (σ i) := by
  induction A with
  | top | bot => intros; rfl
  | rel R ts | nrel R ts => intros; simp only [Fm.sub, subT_subT]
  | and A B hA hB | or A B hA hB => intros; simp only [Fm.sub, hA, hB]
  | all A h | ex A h => intros; simp only [Fm.sub, h, up_up]

/-- Inserting closed terms for all variables, the last one after the others. -/
theorem inst_sub_up (A : Fm L (n + 1)) (σ : Fin n → Tm L 0) (t : Tm L 0) :
    (A.sub (up σ)).inst t = A.sub (Fin.snoc σ t) := by
  rw [Fm.inst, sub_sub]
  congr 1
  funext i
  induction i using Fin.lastCases with
  | last => simp [up, subT, Language.Term.subst]
  | cast i =>
    simp only [up, Fin.snoc_castSucc, subT_subT]
    conv_rhs => rw [← subT_bv (σ i)]
    congr 1
    funext j
    exact j.elim0

/-- The set of the closed terms (in a large enough universe). -/
abbrev Terms (L : Language.{u, v}) := ULift.{v} (Tm L 0)

instance : Nonempty (Terms L) := ⟨⟨par 0⟩⟩

/-- The structure of the closed terms in which `P` is true exactly if `P ∉ Θ`. -/
@[instance_reducible]
def termStructure (Θ : Set (Fm L 0)) : L.Structure (Terms L) where
  funMap f ts := ⟨.func f fun i => (ts i).down⟩
  RelMap R ts := Fm.rel R (fun i => (ts i).down) ∉ Θ

theorem val_term (Θ : Set (Fm L 0)) (σ : Fin n → Tm L 0) (t : Tm L n) :
    val (termStructure Θ) (fun k => ⟨par k⟩) (fun i => ⟨σ i⟩) t = ⟨subT σ t⟩ := by
  induction t with
  | var a => rcases a with _ | _ <;> rfl
  | func f ts ih =>
    change (termStructure Θ).funMap f (fun i => val _ _ _ (ts i)) = _
    simp only [ih]
    rfl

/-- Step 3. All formulas of a saturated set are false in the structure of the closed terms. -/
theorem false_in_terms {Θ : Set (Fm L 0)} (hΘ : Saturated Θ) (F : Fm L n) :
    ∀ σ : Fin n → Tm L 0, F.sub σ ∈ Θ →
      ¬ F.Holds (termStructure Θ) (fun k => ⟨par k⟩) fun i => ⟨σ i⟩ := by
  have snoc : ∀ {n} (σ : Fin n → Tm L 0) (t : Tm L 0),
      (Fin.snoc (fun i => ⟨σ i⟩) ⟨t⟩ : Fin (n + 1) → Terms L)
        = fun i => ⟨(Fin.snoc σ t : Fin (n + 1) → Tm L 0) i⟩ := by
    intro n σ t
    funext i
    induction i using Fin.lastCases <;> simp
  induction F with
  | top => exact fun σ h => absurd h hΘ.top
  | bot => exact fun σ _ h => h
  | rel R ts =>
    intro σ h h'
    simp only [Fm.Holds, val_term] at h'
    exact h' h
  | nrel R ts =>
    intro σ h h'
    simp only [Fm.Holds, val_term] at h'
    exact h' (hΘ.ax R _ h)
  | and A B hA hB =>
    rintro σ h ⟨h1, h2⟩
    exact (hΘ.and h).elim (fun h => hA σ h h1) fun h => hB σ h h2
  | or A B hA hB =>
    rintro σ h (h1 | h2)
    · exact hA σ (hΘ.or h).1 h1
    · exact hB σ (hΘ.or h).2 h2
  | all A ih =>
    intro σ h h'
    obtain ⟨c, hc⟩ := hΘ.all h
    rw [inst_sub_up] at hc
    have := h' ⟨par c⟩
    rw [snoc] at this
    exact ih _ hc this
  | ex A ih =>
    rintro σ h ⟨⟨t⟩, h'⟩
    have ht := hΘ.ex h t
    rw [inst_sub_up] at ht
    rw [snoc] at h'
    exact ih _ ht h'

theorem sub_closed (F : Fm L 0) (σ : Fin 0 → Tm L 0) : F.sub σ = F := by
  have key : ∀ {n} (F : Fm L n), F.sub bv = F := by
    have hup : ∀ n, up (bv : Fin n → Tm L n) = bv := by
      intro n
      funext i
      induction i using Fin.lastCases <;> simp [up, subT, Language.Term.subst]
    intro n F
    induction F with
    | top | bot => rfl
    | rel R ts | nrel R ts => simp only [Fm.sub, subT_bv]
    | and A B hA hB | or A B hA hB => simp only [Fm.sub, hA, hB]
    | all A h | ex A h => simp only [Fm.sub, hup, h]
  rw [Subsingleton.elim σ bv, key]

/-- Step 3. A sequent that is not provable without cuts is false in some structure. -/
theorem exists_counterexample [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    {Γ : Sequent L} (h : ¬ CutFree Γ) :
    ∃ (S : L.Structure (Terms L)) (e : ℕ → Terms L), ¬ TrueSeq S e (Γ : Set (Fm L 0)) := by
  obtain ⟨pair, hp⟩ := exists_pairs (L := L)
  obtain ⟨β, hβ⟩ := exists_branch fun h' : Ends pair 0 Γ => h h'.cutFree
  refine ⟨termStructure (onBranch β), fun k => ⟨par k⟩, ?_⟩
  rintro ⟨F, hF, ht⟩
  refine false_in_terms (hβ.saturated hp) F ![] ?_ ?_
  · rw [sub_closed]
    exact ⟨0, by rw [hβ.zero]; exact hF⟩
  · rwa [Subsingleton.elim (fun i => (⟨![] i⟩ : Terms L)) ![] ]

/-! ### Step 4: the three parts -/

/-- Part (a): true in all structures if and only if provable without the cut. -/
theorem valid_iff_cutFree [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    (Γ : Sequent L) : Valid (Γ : Set (Fm L 0)) ↔ CutFree Γ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨S, e, hS⟩ := exists_counterexample hn
    exact hS (h _ S e)
  · rintro ⟨d⟩ M _ S e
    exact sound d S e

theorem FromPart.self {Γ : Sequent L} {F : Fm L 0} (h : F ∈ Γ) : FromPart Γ F :=
  ⟨F, h, 0, F, ![], .refl, (sub_closed F _).symm⟩

theorem Part.trans {k : ℕ} {H : Fm L m} {G : Fm L n} {F : Fm L k} (h : Part H G) (h' : Part G F) :
    Part H F := by
  induction h' with
  | refl => exact h
  | andL _ ih => exact .andL ih
  | andR _ ih => exact .andR ih
  | orL _ ih => exact .orL ih
  | orR _ ih => exact .orR ih
  | all _ ih => exact .all ih
  | ex _ ih => exact .ex ih

/-- The formulas of a sequent above arise from parts as soon as this holds for the principal
formula: the direct parts of an instance are instances of direct parts. -/
theorem fromPart_direct {Γ : Sequent L} {F : Fm L 0} (h : FromPart Γ F) :
    (∀ A B, F = .and A B → FromPart Γ A ∧ FromPart Γ B) ∧
    (∀ A B, F = .or A B → FromPart Γ A ∧ FromPart Γ B) ∧
    (∀ A, F = .all A → ∀ t, FromPart Γ (A.inst t)) ∧
    (∀ A, F = .ex A → ∀ t, FromPart Γ (A.inst t)) := by
  obtain ⟨G, hG, m, H, σ, hp, rfl⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B h
    cases H <;> simp only [Fm.sub, reduceCtorEq, Fm.and.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨G, hG, m, _, σ, Part.trans (.andL .refl) hp, rfl⟩,
      ⟨G, hG, m, _, σ, Part.trans (.andR .refl) hp, rfl⟩⟩
  · intro A B h
    cases H <;> simp only [Fm.sub, reduceCtorEq, Fm.or.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨G, hG, m, _, σ, Part.trans (.orL .refl) hp, rfl⟩,
      ⟨G, hG, m, _, σ, Part.trans (.orR .refl) hp, rfl⟩⟩
  · intro A h t
    cases H <;> simp only [Fm.sub, reduceCtorEq, Fm.all.injEq] at h
    subst h
    exact ⟨G, hG, m + 1, _, Fin.snoc σ t, Part.trans (.all .refl) hp, inst_sub_up _ σ t⟩
  · intro A h t
    cases H <;> simp only [Fm.sub, reduceCtorEq, Fm.ex.injEq] at h
    subst h
    exact ⟨G, hG, m + 1, _, Fin.snoc σ t, Part.trans (.ex .refl) hp, inst_sub_up _ σ t⟩

/-- Part (c), for each rule except the cut. -/
theorem occurs_fromPart {Γ₀ Γ : Sequent L} (d : Deriv False Γ) :
    (∀ F ∈ Γ, FromPart Γ₀ F) → ∀ Δ, d.Occurs Δ → ∀ F ∈ Δ, FromPart Γ₀ F := by
  induction d with
  | top Γ => rintro h Δ rfl; exact h
  | ax Γ R ts => rintro h Δ rfl; exact h
  | and Γ A B d₁ d₂ h₁ h₂ =>
    intro h
    have hd := (fromPart_direct (h (.and A B) (by simp))).1 A B rfl
    rintro Δ (rfl | hΔ | hΔ)
    · exact h
    · refine h₁ (fun F hF => ?_) Δ hΔ
      rcases Finset.mem_insert.1 hF with rfl | hF
      exacts [hd.1, h F (by simp [hF])]
    · refine h₂ (fun F hF => ?_) Δ hΔ
      rcases Finset.mem_insert.1 hF with rfl | hF
      exacts [hd.2, h F (by simp [hF])]
  | or Γ A B d ih =>
    intro h
    have hd := (fromPart_direct (h (.or A B) (by simp))).2.1 A B rfl
    rintro Δ (rfl | hΔ)
    · exact h
    · refine ih (fun F hF => ?_) Δ hΔ
      simp only [Finset.mem_insert] at hF
      rcases hF with rfl | rfl | hF
      exacts [hd.1, hd.2, h F (by simp [hF])]
  | all Γ A c hΓ hA d ih =>
    intro h
    have hd := (fromPart_direct (h (.all A) (by simp))).2.2.1 A rfl (par c)
    rintro Δ (rfl | hΔ)
    · exact h
    · refine ih (fun F hF => ?_) Δ hΔ
      rcases Finset.mem_insert.1 hF with rfl | hF
      exacts [hd, h F (by simp [hF])]
  | ex Γ A t d ih =>
    intro h
    have hd := (fromPart_direct (h (.ex A) (by simp))).2.2.2 A rfl t
    rintro Δ (rfl | hΔ)
    · exact h
    · refine ih (fun F hF => ?_) Δ hΔ
      rcases Finset.mem_insert.1 hF with rfl | hF
      exacts [hd, h F (by simp [hF])]
  | cut Γ A h => exact h.elim

/-- `logic.proof-theory.calculus.proof`, the parts (a), (b) and (c), for every countable
language. -/
theorem calculus [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)] :
    (∀ Γ : Sequent L, Valid (Γ : Set (Fm L 0)) ↔ CutFree Γ) ∧
    (∀ Γ : Sequent L, Provable Γ → CutFree Γ) ∧
    (∀ (Γ : Sequent L) (d : Deriv False Γ) (Δ : Sequent L), d.Occurs Δ →
      ∀ F ∈ Δ, FromPart Γ F) := by
  refine ⟨valid_iff_cutFree, ?_, fun Γ d => occurs_fromPart d fun F => FromPart.self⟩
  rintro Γ ⟨d⟩
  exact (valid_iff_cutFree Γ).1 fun M _ S e => sound d S e

end Arche.Lessons.ProofTheory.Calculus
