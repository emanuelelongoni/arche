import Mathlib

namespace Arche.Lessons.CompactSpaces.Cantor
open Set Function Metric Filter Topology
noncomputable section
variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
abbrev Bits := ℕ → Bool
abbrev Cell (X : Type*) [TopologicalSpace X] := {s : Set X // IsClosed s ∧ s.Nonempty}

private lemma cover (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ) : ∃ m : ℕ, 0 < m ∧ ∃ c : (Fin m → Bool) → X,
    ∀ x, ∃ w, dist x (c w) ≤ (1/2 : ℝ)^(n+1)/2 := by
  classical
  let r := (1/2 : ℝ)^(n+1)/2
  obtain ⟨s,_,hs,h⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X))
    (show 0 < r by unfold r; positivity)
  have pick (x : X) : ∃ y : s, dist x y.val ≤ r := by
    obtain ⟨y,hy,b⟩ := mem_iUnion₂.mp (h (mem_univ x))
    exact ⟨⟨y,hy⟩,(mem_ball.mp b).le⟩
  let := hs.fintype
  let : Nonempty s := ⟨(pick (Classical.arbitrary X)).choose⟩
  let e := Fintype.equivFin s
  let encode (x : s) := fun i => decide (i = e x)
  have inj : Injective encode := by
    intro x y he
    have := congrFun he (e x)
    simpa [encode] using this
  refine ⟨_, Fintype.card_pos (α := s), fun w => (invFun encode w).val, fun x => ?_⟩
  obtain ⟨y,hy⟩ := pick x
  exact ⟨encode y, by simpa only [leftInverse_invFun inj y]⟩

private lemma blocks (m : ℕ → ℕ) (p : ∀ i, 0 < m i) :
    ∃ read : Bits → ∀ i, Fin (m i) → Bool, Surjective read ∧ ∀ i, Continuous (fun a => read a i) := by
  let k : ℕ → ℕ := Nat.rec 0 (fun i a => a + m i)
  have mono : StrictMono k := strictMono_nat_of_lt_succ fun i => Nat.lt_add_of_pos_right (p i)
  let idx : (Σ i, Fin (m i)) → ℕ := fun ij => k ij.1 + ij.2.val
  have ord (i j : ℕ) (a : Fin (m i)) (b : Fin (m j)) (h : i < j) :
      idx ⟨i,a⟩ < idx ⟨j,b⟩ :=
    lt_of_lt_of_le (show k i + a.val < k i + m i from Nat.add_lt_add_left a.isLt _)
      ((mono.monotone (show i+1 ≤ j from h)).trans (Nat.le_add_right ..))
  have inj : Injective idx := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    rcases lt_trichotomy i j with l|rfl|l
    · exact ((ord i j a b l).ne he).elim
    · have : a = b := Fin.ext (Nat.add_left_cancel (show k i + a.val = k i + b.val from he))
      rw [this]
    exact ((ord j i b a l).ne he.symm).elim
  refine ⟨fun a i j => a (idx ⟨i,j⟩), fun w => ?_,
    fun i => continuous_pi fun j => continuous_apply _⟩
  exact ⟨extend idx (fun t => w t.1 t.2) (fun _ => false),
    funext fun i => funext fun j => inj.extend_apply _ _ ⟨i,j⟩⟩

/-- top.compact.cantor.proof. Nested closed intersections indexed by consecutive bit blocks. -/
theorem onto (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ g : Bits → X, Continuous g ∧ Surjective g := by
  classical
  choose m pos c hc using cover X
  obtain ⟨read,full,ct⟩ := blocks m pos
  let r (n : ℕ) := (1/2 : ℝ)^(n+1)/2
  let S (n : ℕ) (s : Cell X) (w : Fin (m n) → Bool) := s.val ∩ closedBall (c n w) (r n)
  have good (n : ℕ) (s : Cell X) : ∃ w, (S n s w).Nonempty := by
    obtain ⟨x,hx⟩ := s.property.2
    obtain ⟨w,hw⟩ := hc n x
    exact ⟨w,x,hx,mem_closedBall.mpr hw⟩
  let child (n : ℕ) (s : Cell X) (w : Fin (m n) → Bool) : Cell X :=
    if h : (S n s w).Nonempty then ⟨_,s.property.1.inter isClosed_closedBall,h⟩
    else ⟨S n s (good n s).choose,s.property.1.inter isClosed_closedBall,(good n s).choose_spec⟩
  let t (a : Bits) : ℕ → Cell X := Nat.rec ⟨univ,isClosed_univ,univ_nonempty⟩
    (fun n s => child n s (read a n))
  have form (a : Bits) (n : ℕ) : ∃ w, (t a (n+1)).val = S n (t a n) w := by
    change ∃ w, (child n (t a n) (read a n)).val = _
    unfold child
    split <;> exact ⟨_,rfl⟩
  have common (a : Bits) := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (t a n).val) (fun n => by
      obtain ⟨w,hw⟩ := form a n
      rw [hw]; exact inter_subset_left) (fun n => (t a n).property.2)
    (t a 0).property.1.isCompact (fun n => (t a n).property.1)
  choose g hg using common
  have close (a : Bits) (n : ℕ) (x : X) (hx : x ∈ (t a (n+1)).val) :
      dist x (g a) ≤ (1/2 : ℝ)^(n+1) := by
    have hy := mem_iInter.mp (hg a) (n+1)
    obtain ⟨w,hw⟩ := form a n
    rw [hw] at hx hy
    exact (dist_triangle_right x (g a) (c n w)).trans
      ((add_le_add (mem_closedBall.mp hx.2) (mem_closedBall.mp hy.2)).trans (by unfold r; linarith))
  have tiny {ε : ℝ} (p : 0 < ε) : ∃ n : ℕ, (1/2 : ℝ)^(n+1) < ε := by
    obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one p (show (1/2 : ℝ) < 1 by norm_num)
    exact ⟨n,by rw [pow_succ]; linarith⟩
  refine ⟨g, continuous_iff_continuousAt.mpr fun a => Metric.continuousAt_iff'.mpr
    fun ε p => ?_, fun x => ?_⟩
  · have localEq (n : ℕ) : ∀ᶠ b in 𝓝 a, t b n = t a n := by
      induction n with
      | zero => exact Eventually.of_forall fun _ => rfl
      | succ n ih =>
        have h : ∀ᶠ b in 𝓝 a, read b n = read a n :=
          (ct n).continuousAt (isOpen_discrete {read a n} |>.mem_nhds rfl)
        filter_upwards [ih,h] with b hb he
        exact congrArg₂ (child n) hb he
    obtain ⟨n,hn⟩ := tiny p
    filter_upwards [localEq (n+1)] with b hb
    exact (close a n (g b) (hb ▸ mem_iInter.mp (hg b) (n+1))).trans_lt hn
  choose w hw using fun n => hc n x
  obtain ⟨a,ha⟩ := full w
  have mem (n : ℕ) : x ∈ (t a n).val := by
    induction n with
    | zero => exact mem_univ _
    | succ n ih =>
      change x ∈ (child n (t a n) (read a n)).val
      have h : x ∈ S n (t a n) (w n) := ⟨ih,mem_closedBall.mpr (hw n)⟩
      rw [ha]
      unfold child
      rw [dite_eq_left (show (S n (t a n) (w n)).Nonempty from ⟨x,h⟩)]
      exact h
  refine ⟨a, ?_⟩
  by_contra he
  obtain ⟨n,hn⟩ := tiny (dist_pos.mpr (Ne.symm he))
  exact hn.not_ge (close a n x (mem (n+1)))
end
end Arche.Lessons.CompactSpaces.Cantor
