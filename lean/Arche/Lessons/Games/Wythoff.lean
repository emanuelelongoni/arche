import Mathlib

namespace Arche.Lessons.Games.Wythoff

variable {X : Type*} {M : X → X → Prop}

-- Normal play: a winning strategy chooses a successor defeating every reply.
noncomputable def win (w : WellFounded M) : X → Prop :=
  w.fix fun x rec => ∃ y, ∃ h : M y x, ¬ rec y h

lemma rule (w : WellFounded M) (x : X) :
    win w x ↔ ∃ y, M y x ∧ ¬ win w y := by
  unfold win
  rw [WellFounded.fix_eq]
  constructor <;> rintro ⟨y,h,n⟩ <;> exact ⟨y,h,n⟩

lemma classify (w : WellFounded M) (cold : X → Prop)
    (avoid : ∀ x, cold x → ∀ y, M y x → ¬ cold y)
    (reach : ∀ x, ¬ cold x → ∃ y, M y x ∧ cold y)
    (x : X) : win w x ↔ ¬ cold x := by
  induction x using w.induction with
  | h x ih =>
    rw [rule]
    constructor
    · rintro ⟨y,h,n⟩ c
      exact n ((ih y h).mpr (avoid x c y h))
    · intro n
      obtain ⟨y,h,c⟩ := reach x n
      exact ⟨y,h,fun u => (ih y h).mp u c⟩

open Real
noncomputable section
local notation "φ" => Real.goldenRatio

def A (n : ℕ) := ⌊(n : ℝ)*φ⌋₊
def B (n : ℕ) := ⌊(n : ℝ)*φ^2⌋₊

lemma pos : 0 < φ := lt_trans zero_lt_one one_lt_goldenRatio

lemma shift (n : ℕ) : B n = A n + n := by
  have := pos
  unfold A B
  rw [goldenRatio_sq,mul_add,mul_one,Nat.floor_add_natCast (by positivity)]

lemma strict : StrictMono A := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := pos
  unfold A
  rw [Nat.cast_succ,add_mul,one_mul]
  apply Nat.succ_le_iff.mp
  rw [Nat.succ_eq_add_one,← Nat.floor_add_one (by positivity)]
  exact Nat.floor_mono (show (n : ℝ)*φ + 1 ≤ n*φ + φ by linarith [one_lt_goldenRatio])

lemma translate (r : ℝ) (hr : 0 < r) (x : ℕ) :
    (∃ k : ℤ, k > 0 ∧ beattySeq r k = x) ↔
    ∃ n : ℕ, n > 0 ∧ ⌊(n : ℝ)*r⌋₊ = x := by
  have e (n : ℕ) : beattySeq r n = x ↔ ⌊(n : ℝ)*r⌋₊ = x := by
    unfold beattySeq
    rw [Int.cast_natCast,← Int.natCast_floor_eq_floor (by positivity),Int.natCast_inj]
  constructor
  · rintro ⟨k,h,d⟩
    lift k to ℕ using h.le
    exact ⟨k,by omega,(e k).mp d⟩
  · rintro ⟨n,h,d⟩
    exact ⟨n,by omega,(e n).mpr d⟩

lemma partition (x : ℕ) (h : 0 < x) :
    ((∃ n > 0, A n = x) ∧ ¬ ∃ n > 0, B n = x) ∨
    ((∃ n > 0, B n = x) ∧ ¬ ∃ n > 0, A n = x) := by
  have hc : Real.HolderConjugate φ (φ^2) := by
    refine Real.holderConjugate_iff.mpr ⟨one_lt_goldenRatio,?_⟩
    have := pos
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have e := Irrational.beattySeq_symmDiff_beattySeq_pos hc goldenRatio_irrational
  have hx : (x : ℤ) ∈ ({n : ℤ | 0 < n}) := by simpa using h
  rw [← e,Set.mem_symmDiff] at hx
  simp only [Set.mem_ofPred_eq,translate φ pos,translate (φ^2) (pow_pos pos _)] at hx
  exact hx

lemma exclusive (n m : ℕ) (e : A n = B m) : n = m := by
  by_cases h : A n = 0
  · have z : A 0 = 0 := by simp [A]
    have := strict.injective (h.trans z.symm)
    rw [shift] at e
    omega
  have hn : n > 0 := Nat.pos_of_ne_zero (by rintro rfl; simp [A] at h)
  have hm : m > 0 := Nat.pos_of_ne_zero (by rintro rfl; simp [B] at e; contradiction)
  rcases partition (A n) (by omega) with u|u
  · exact (u.2 ⟨m,hm,e.symm⟩).elim
  · exact (u.2 ⟨n,hn,rfl⟩).elim

-- Unordered heaps. With strictly smaller total, retaining a coordinate
-- means reducing one heap, retaining the gap means reducing both equally.
abbrev P := ℕ × ℕ
def share (q p : P) := q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2
def gap (p : P) := max p.1 p.2 - min p.1 p.2
def move (q p : P) := q.1+q.2 < p.1+p.2 ∧ (share q p ∨ gap q = gap p)

lemma ends : WellFounded move :=
  Subrelation.wf (fun h => h.1) (measure (fun p : P => p.1+p.2)).wf

def cold (p : P) := ∃ n, min p.1 p.2 = A n ∧ max p.1 p.2 = B n

lemma avoid (p : P) (c : cold p) (q : P) (h : move q p) : ¬ cold q := by
  obtain ⟨n,a,b⟩ := c
  rintro ⟨m,d,e⟩
  obtain ⟨lt,s⟩ := h
  have eq : n = m := by
    rcases s with s|s
    · unfold share at s
      have cases : A n = A m ∨ A n = B m ∨ A m = B n ∨ B n = B m := by omega
      rcases cases with t|t|t|t
      · exact strict.injective t
      · exact exclusive _ _ t
      · exact (exclusive _ _ t).symm
      · rw [shift,shift] at t
        rcases lt_trichotomy n m with l|l|l
        · have := strict l; omega
        · exact l
        · have := strict l; omega
    · unfold gap at s
      rw [shift] at b e
      omega
  subst m
  omega

lemma pairCold (n : ℕ) : cold (A n,B n) := by
  have := shift n
  exact ⟨n,by dsimp; omega,by dsimp; omega⟩

lemma reach (p : P) (h : ¬ cold p) : ∃ q, move q p ∧ cold q := by
  let x := min p.1 p.2
  let y := max p.1 p.2
  by_cases z : x = 0
  · have ne : y ≠ 0 := fun t => h ⟨0,by simpa [A,x] using z,by simpa [B,y] using t⟩
    refine ⟨(0,0),?_,0,by simp [A],by simp [B]⟩
    simp only [move,share,gap]
    omega
  rcases partition x (by omega) with ⟨⟨n,hn,a⟩,_⟩|⟨⟨n,hn,b⟩,_⟩
  · have ne : y ≠ B n := fun e => h ⟨n,a.symm,e⟩
    by_cases large : B n < y
    · refine ⟨_,?_,pairCold n⟩
      simp only [move,share,gap]
      omega
    · let m := y-x
      have := shift n
      have less : m < n := by omega
      have := strict less
      refine ⟨_,?_,pairCold m⟩
      simp only [move,share,gap,shift]
      omega
  · have := shift n
    refine ⟨_,?_,pairCold n⟩
    simp only [move,share,gap]
    omega

lemma initial :
    (List.range 6).map (fun n => (A n,B n)) =
      [(0,0),(1,2),(3,5),(4,7),(6,10),(8,13)] := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have nn := Real.sqrt_nonneg (5:ℝ)
  have lo : (8:ℝ)/5 < φ := by unfold Real.goldenRatio; nlinarith
  have hi : φ < (5:ℝ)/3 := by unfold Real.goldenRatio; nlinarith
  have a0 : A 0 = 0 := by simp [A]
  have a1 : A 1 = 1 := by
    unfold A
    have := pos
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
    constructor <;> linarith
  have a2 : A 2 = 3 := by
    unfold A
    have := pos
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
    constructor <;> linarith
  have a3 : A 3 = 4 := by
    unfold A
    have := pos
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
    constructor <;> linarith
  have a4 : A 4 = 6 := by
    unfold A
    have := pos
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
    constructor <;> linarith
  have a5 : A 5 = 8 := by
    unfold A
    have := pos
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
    constructor <;> linarith
  rw [show List.range 6 = [0,1,2,3,4,5] by rfl]
  simp [shift,a0,a1,a2,a3,a4,a5]

/-- comb.games.wythoff.proof -/
theorem cert (p : P) : ¬ win ends p ↔ cold p := by
  rw [classify ends cold avoid reach,not_not]

end

end Arche.Lessons.Games.Wythoff
