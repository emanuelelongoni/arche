import Arche.Lessons.Games.BanachMazur

namespace Arche.Lessons.Games.MeagreGame
open OpenGames Shared BanachMazur Set Function

variable {X : Type*}

section
variable (s : Strategy (Set X))

/-- The position `x` with the next move `U` of the first player. -/
def ask (n : ℕ) (x : Play (Set X)) (U : Set X) : Play (Set X) := update x (2*n) U

/-- The answer of the strategy to the move `U` in the position `x` after `2n` moves. -/
def answer (n : ℕ) (x : Play (Set X)) (U : Set X) : Set X :=
  s (2*n+1) (hist (ask n x U) (2*n+1))

/-- The position after the move `U` and its answer. -/
def next (n : ℕ) (x : Play (Set X)) (U : Set X) : Play (Set X) :=
  update (ask n x U) (2*n+1) (answer s n x U)

end

variable {s : Strategy (Set X)}

lemma hist_congr {x y : Play (Set X)} {n : ℕ} (h : ∀ k < n, x k = y k) : hist x n = hist y n :=
  funext fun i => h i.val i.isLt

lemma before_congr {x y : Play (Set X)} {n : ℕ} (h : ∀ k < n, x k = y k) :
    before x n = before y n := by
  cases n with
  | zero => rfl
  | succ n => exact h n (Nat.lt_succ_self n)

lemma next_old (n : ℕ) (x : Play (Set X)) (U : Set X) {k : ℕ} (h : k < 2*n) :
    next s n x U k = x k := by
  simp [next,ask,update_of_ne (show k ≠ 2*n by omega),update_of_ne (show k ≠ 2*n+1 by omega)]

lemma next_move (n : ℕ) (x : Play (Set X)) (U : Set X) : next s n x U (2*n) = U := by
  simp [next,ask]

lemma next_answer (n : ℕ) (x : Play (Set X)) (U : Set X) :
    next s n x U (2*n+1) = answer s n x U := by
  simp [next]

lemma next_follows (n : ℕ) (x : Play (Set X)) (U : Set X) :
    next s n x U (2*n+1) = s (2*n+1) (hist (next s n x U) (2*n+1)) := by
  rw [next_answer,answer]
  exact congrArg _ (hist_congr fun k h => (update_of_ne (by omega) _ _).symm)

variable [TopologicalSpace X]

variable (s) in
/-- The first `2n` moves of `x` are allowed, and the second player has played by `s`. -/
def Position (n : ℕ) (x : Play (Set X)) : Prop :=
  (∀ k < 2*n, rule k x) ∧ ∀ k < 2*n, k%2 = 1 → x k = s k (hist x k)

/-- The first player may play `U` in the position `x`. -/
def Allowed (n : ℕ) (x : Play (Set X)) (U : Set X) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ U ⊆ before x (2*n)

lemma rule_congr {x y : Play (Set X)} {n : ℕ} (h : ∀ k ≤ n, x k = y k) (r : rule n x) :
    rule n y := by
  unfold rule at *
  rwa [← h n le_rfl,← before_congr fun k hk => h k hk.le]

/-- An allowed move leads from a position to a position, if the strategy wins. -/
lemma next_position {P : Set (Play (Set X))} (win : Winning rule 1 P s) {n : ℕ}
    {x : Play (Set X)} (hx : Position s n x) {U : Set X} (hU : Allowed n x U) :
    Position s (n+1) (next s n x U) ∧ (answer s n x U).Nonempty ∧ IsOpen (answer s n x U) ∧
      answer s n x U ⊆ U := by
  have old {k : ℕ} (h : k < 2*n) : ∀ j ≤ k, x j = next s n x U j := fun j hj =>
    (next_old n x U (by omega)).symm
  have r (k : ℕ) (h : k < 2*n+1) : rule k (next s n x U) := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|rfl
    · exact rule_congr (old h) (hx.1 k h)
    · rw [rule,next_move,before_congr fun j hj => next_old n x U hj]
      exact hU
  have f (k : ℕ) (h : k ≤ 2*n+1) (odd : k%2 = 1) :
      next s n x U k = s k (hist (next s n x U) k) := by
    rcases Nat.lt_or_ge k (2*n) with h|h
    · rw [next_old n x U h,hx.2 k h odd]
      exact congrArg _ (hist_congr fun j hj => old h j hj.le)
    · obtain rfl : k = 2*n+1 := by omega
      exact next_follows n x U
  have last := win.legal (next s n x U) (2*n+1) (by omega) r f
  have l := last
  rw [rule,before,next_move,next_answer] at l
  refine ⟨⟨fun k h => ?_,fun k h => f k (by omega)⟩,l.2.1,l.1,l.2.2⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < 2*n+1+1 by omega) with h|rfl
  · exact r k h
  · exact last

/-- Step 2. In each position there is a family of moves with disjoint answers whose union is dense
in the last move: it meets each nonempty open set in there. -/
lemma step2 {P : Set (Play (Set X))} (win : Winning rule 1 P s) {n : ℕ} {x : Play (Set X)}
    (hx : Position s n x) : ∃ F : Set (Set X), (∀ U ∈ F, Allowed n x U) ∧
      F.PairwiseDisjoint (answer s n x) ∧
      ∀ O, Allowed n x O → (O ∩ ⋃ U ∈ F, answer s n x U).Nonempty := by
  obtain ⟨F,hF⟩ := zorn_subset {F : Set (Set X) | (∀ U ∈ F, Allowed n x U) ∧
      F.PairwiseDisjoint (answer s n x)} (by
    intro c hc chain
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ => subset_sUnion_of_mem⟩
    · rintro U ⟨F,h,hU⟩
      exact (hc h).1 U hU
    · exact (pairwiseDisjoint_sUnion chain.directedOn).mpr fun F h => (hc h).2)
  refine ⟨F,hF.prop.1,hF.prop.2,fun O hO => ?_⟩
  by_contra empty
  have free (U : Set X) (hU : U ∈ F) : Disjoint (answer s n x U) O := by
    rw [disjoint_left]
    exact fun z hz ho => empty ⟨z,ho,mem_biUnion hU hz⟩
  obtain ⟨-,⟨z,hz⟩,-,inside⟩ := next_position win hx hO
  have mem : O ∈ F := by
    refine hF.le_of_ge (y := insert O F) ⟨?_,?_⟩ (subset_insert O F) (mem_insert O F)
    · rintro U (rfl|hU)
      · exact hO
      · exact hF.prop.1 U hU
    · exact hF.prop.2.insert fun U hU _ => ((free U hU).mono_right inside).symm
  exact disjoint_left.mp (free O mem) hz (inside hz)

variable (s) in
/-- The positions of the stage `n` that arise if the first player always plays the moves of the
families `F`. -/
def stage (F : ℕ → Play (Set X) → Set (Set X)) : ℕ → Set (Play (Set X))
  | 0 => {fun _ => ∅}
  | n+1 => {y | ∃ x ∈ stage F n, ∃ U ∈ F n x, next s n x U = y}

/-- Step 3. If the second player has a winning strategy, `A` is meagre. -/
lemma step3 {A : Set X} (win : Winning rule 1 (secondWins A) s) : Meagre A := by
  classical
  have fam (n : ℕ) (x : Play (Set X)) : ∃ F : Set (Set X), Position s n x →
      (∀ U ∈ F, Allowed n x U) ∧ F.PairwiseDisjoint (answer s n x) ∧
      ∀ O, Allowed n x O → (O ∩ ⋃ U ∈ F, answer s n x U).Nonempty := by
    by_cases h : Position s n x
    · obtain ⟨F,hF⟩ := step2 win h
      exact ⟨F,fun _ => hF⟩
    · exact ⟨∅,fun k => (h k).elim⟩
  choose F hF using fam
  have pos (n : ℕ) : ∀ x ∈ stage s F n, Position s n x := by
    induction n with
    | zero => exact fun x _ => ⟨by simp,by simp⟩
    | succ n ih =>
      rintro _ ⟨x,hx,U,hU,rfl⟩
      exact (next_position win (ih x hx) ((hF n x (ih x hx)).1 U hU)).1
  -- the last answer in a position of the stage `n`
  let V := fun n (x : Play (Set X)) => before x (2*n)
  have Vnext (n x U) : V (n+1) (next s n x U) = answer s n x U := next_answer n x U
  have Vsub (n x) (hx : x ∈ stage s F n) (U) (hU : U ∈ F n x) :
      V (n+1) (next s n x U) ⊆ V n x := by
    have a := (hF n x (pos n x hx)).1 U hU
    rw [Vnext]
    exact (next_position win (pos n x hx) a).2.2.2.trans a.2.2
  -- the answers in each stage are disjoint
  have unique (n : ℕ) : ∀ x ∈ stage s F n, ∀ y ∈ stage s F n, ∀ z, z ∈ V n x → z ∈ V n y →
      x = y := by
    induction n with
    | zero => rintro _ rfl _ rfl _ _ _; rfl
    | succ n ih =>
      rintro _ ⟨x,hx,U,hU,rfl⟩ _ ⟨y,hy,U',hU',rfl⟩ z hz hz'
      obtain rfl := ih x hx y hy z (Vsub n x hx U hU hz) (Vsub n y hy U' hU' hz')
      rw [Vnext] at hz hz'
      rw [(hF n x (pos n x hx)).2.1.elim hU hU' (not_disjoint_iff.mpr ⟨z,hz,hz'⟩)]
  let W := fun n => ⋃ x ∈ stage s F n, V n x
  have opV (n x) (hx : x ∈ stage s F n) : IsOpen (V n x) := by
    cases n with
    | zero => exact isOpen_univ
    | succ n => exact ((pos _ x hx).1 (2*n+1) (by omega)).1
  have op (n) : IsOpen (W n) := isOpen_biUnion (opV n)
  have dense (n : ℕ) : ∀ O : Set X, IsOpen O → O.Nonempty → (O ∩ W n).Nonempty := by
    induction n with
    | zero =>
      rintro O - ⟨z,hz⟩
      exact ⟨z,hz,mem_biUnion rfl (mem_univ z)⟩
    | succ n ih =>
      intro O hO ne
      obtain ⟨z,hz,hW⟩ := ih O hO ne
      obtain ⟨x,hx,hV⟩ := mem_iUnion₂.mp hW
      obtain ⟨w,⟨hw,-⟩,h⟩ := (hF n x (pos n x hx)).2.2 (O ∩ V n x)
        ⟨hO.inter (opV n x hx),⟨z,hz,hV⟩,inter_subset_right⟩
      obtain ⟨U,hU,h⟩ := mem_iUnion₂.mp h
      exact ⟨w,hw,mem_biUnion (show next s n x U ∈ stage s F (n+1) from ⟨x,hx,U,hU,rfl⟩)
        (by rwa [Vnext])⟩
  -- a point in all `W n` lies in the result of one game played by the strategy
  have avoid (z : X) (hz : ∀ n, z ∈ W n) : z ∉ A := by
    choose p hp hzp using fun n => mem_iUnion₂.mp (hz n)
    have step (n : ℕ) : ∀ k < 2*n, p (n+1) k = p n k := by
      obtain ⟨x,hx,U,hU,e⟩ := hp (n+1)
      have h := hzp (n+1)
      rw [← e] at h
      obtain rfl := unique n x hx (p n) (hp n) z (Vsub n x hx U hU h) (hzp n)
      intro k hk
      rw [← e,next_old _ _ _ hk]
    let g : Play (Set X) := fun k => p (k+1) k
    have agree (n : ℕ) (k : ℕ) (hk : k < 2*n) : g k = p n k := by
      have mono (a b : ℕ) (hab : a ≤ b) (h : k < 2*a) : p b k = p a k := by
        induction b, hab using Nat.le_induction with
        | base => rfl
        | succ b hb ih => rw [step b k (by omega),ih]
      rcases le_total (k+1) n with h|h
      · exact (mono _ _ h (by omega)).symm
      · exact mono _ _ h hk
    have legal (n : ℕ) : rule n g :=
      rule_congr (fun k hk => (agree (n+1) k (by omega)).symm)
        ((pos _ _ (hp (n+1))).1 n (by omega))
    have plays : follows s 1 0 g := by
      intro n _ odd
      rw [agree (n+1) n (by omega),(pos _ _ (hp (n+1))).2 n (by omega) odd]
      exact congrArg _ (hist_congr fun k hk => (agree (n+1) k (by omega)).symm)
    have won : (⋂ n, g (2*n+1)) ∩ A = ∅ := win.wins g legal plays
    intro ha
    refine (won ▸ ⟨mem_iInter.mpr fun n => ?_,ha⟩ : z ∈ (∅ : Set X))
    rw [agree (n+1) (2*n+1) (by omega)]
    exact hzp (n+1)
  refine ⟨fun n => A \ W n,fun n U hU sub => ?_,?_⟩
  · by_contra ne
    obtain ⟨z,hz,hw⟩ := dense n U hU (ne_empty_iff_nonempty.mp ne)
    exact closure_minimal (show A \ W n ⊆ (W n)ᶜ from fun a ha => ha.2) (op n).isClosed_compl (sub hz) hw
  · ext z
    simp only [mem_iUnion,mem_sdiff,exists_and_left]
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    by_contra! hz
    exact avoid z hz h

/-- `logic.games.banach-mazur.proof`. The second player has a winning strategy in the game of
Banach and Mazur for `A` if and only if `A` is a countable union of sets whose closures contain no
nonempty open set. The empty space need not be excluded. -/
theorem banachMazur (X : Type*) [TopologicalSpace X] (A : Set X) :
    (∃ s, Winning rule 1 (secondWins A) s) ↔
      ∃ N : ℕ → Set X, (∀ n, ∀ U, IsOpen U → U ⊆ closure (N n) → U = ∅) ∧ A = ⋃ n, N n := by
  constructor
  · rintro ⟨s,hs⟩
    exact step3 hs
  · rintro ⟨N,hN,rfl⟩
    exact ⟨remove N,step1 hN⟩

end Arche.Lessons.Games.MeagreGame
