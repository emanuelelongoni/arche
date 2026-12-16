import Arche.Lessons.Separation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! M071. Each mark survives refinement. Extend the rows beyond 1
so that every pair of neighbours can use the same insertion rule. -/
namespace Arche.Dial
open Set Arche.Separation
noncomputable section

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

def mark (n k : ℕ) : ℝ := k / 2 ^ n

theorem twice (n k : ℕ) : mark (n+1) (2*k) = mark n k := by
  unfold mark
  push_cast
  rw [pow_succ]
  field_simp

theorem between {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ n k, a < mark n k ∧ mark n k < b := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1/(b-a)) (show (1 : ℝ) < 2 by norm_num)
  have hd : (0 : ℝ) < 2^n := by positivity
  have room := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  refine ⟨n, ⌊a * 2^n⌋₊+1, ?_, ?_⟩
  · exact (lt_div_iff₀ hd).mpr (Nat.lt_succ_floor _)
  · apply (div_lt_iff₀ hd).mpr
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (mul_nonneg ha hd.le)]

def Ready (R : ℕ → Set X) : Prop :=
  ∀ k, IsOpen (R k) ∧ closure (R k) ⊆ R (k+1)

def first (V B : Set X) : ℕ → Set X
  | 0 => V
  | 1 => Bᶜ
  | _+2 => univ

theorem start (N : ∀ F : Set X, IsClosed F → Protect F)
    (a : IsClosed A) (b : IsClosed B) (d : Disjoint A B) :
    ∃ V, A ⊆ V ∧ Ready (first V B) := by
  obtain ⟨V, hv, av, _, room⟩ := recover (N A a) _ b.isOpen_compl
    (fun _ hx => d.notMem_of_mem_left hx)
  refine ⟨V, av, ?_⟩
  rintro (_|_|k)
  · exact ⟨hv, room⟩
  · exact ⟨b.isOpen_compl, subset_univ _⟩
  · exact ⟨isOpen_univ, subset_univ _⟩

def Fits (fill : Set X → Set X → Set X) : Prop :=
  ∀ P Q, IsOpen Q → closure P ⊆ Q →
    IsOpen (fill P Q) ∧ closure P ⊆ fill P Q ∧ closure (fill P Q) ⊆ Q

theorem chooseGap (N : ∀ F : Set X, IsClosed F → Protect F) :
    ∃ fill : Set X → Set X → Set X, Fits fill := by
  have rule (P Q : Set X) : ∃ V, IsOpen Q → closure P ⊆ Q →
      IsOpen V ∧ closure P ⊆ V ∧ closure V ⊆ Q := by
    by_cases h : IsOpen Q ∧ closure P ⊆ Q
    · obtain ⟨V, hv, pv, _, vq⟩ := recover (N _ isClosed_closure) Q h.1 h.2
      exact ⟨V, fun _ _ => ⟨hv, pv, vq⟩⟩
    exact ⟨∅, fun ho hp => (h ⟨ho, hp⟩).elim⟩
  exact ⟨fun P Q => (rule P Q).choose, fun P Q => (rule P Q).choose_spec⟩

variable (fill : Set X → Set X → Set X) (R : ℕ → Set X)

def refineRow (k : ℕ) : Set X :=
  if k % 2 = 0 then R (k/2) else fill (R (k/2)) (R (k/2+1))

omit [TopologicalSpace X] in
theorem even (k : ℕ) : refineRow fill R (2*k) = R k := by simp [refineRow]

omit [TopologicalSpace X] in
theorem odd (k : ℕ) : refineRow fill R (2*k+1) = fill (R k) (R (k+1)) := by
  have h : (2*k+1)/2 = k := by omega
  have g : (2*k+1)%2 ≠ 0 := by omega
  simp only [refineRow, ite_eq_right g, h]

theorem insertGaps (fit : Fits fill) (old : Ready R) : Ready (refineRow fill R) := by
  intro i
  obtain ⟨k, hk⟩ : ∃ k, i = 2*k ∨ i = 2*k+1 := ⟨i/2, by omega⟩
  obtain ⟨ho, left, right⟩ := fit _ _ (old (k+1)).1 (old k).2
  rcases hk with rfl | rfl
  · rw [even, odd]
    exact ⟨(old k).1, left⟩
  · rw [odd, show 2*k+1+1 = 2*(k+1) by omega, even]
    exact ⟨ho, right⟩

def rows : ℕ → ℕ → Set X
  | 0 => R
  | n+1 => refineRow fill (rows n)

theorem ready (fit : Fits fill) (init : Ready R) (n : ℕ) : Ready (rows fill R n) := by
  induction n with
  | zero => exact init
  | succ n ih => exact insertGaps _ _ fit ih

omit [TopologicalSpace X] in
theorem copy {n l : ℕ} (h : n ≤ l) (k : ℕ) :
    ∃ i, mark l i = mark n k ∧ rows fill R l i = rows fill R n k := by
  induction h with
  | refl => exact ⟨k, rfl, rfl⟩
  | step h ih =>
    obtain ⟨i, hi, eq⟩ := ih
    exact ⟨2*i, (twice _ _).trans hi, (even fill _ i).trans eq⟩

theorem chain (ok : Ready R) {i j : ℕ} (h : i < j) : closure (R i) ⊆ R j := by
  have mono : Monotone R :=
    monotone_nat_of_le_succ (fun k => subset_closure.trans (ok k).2)
  exact (ok i).2.trans (mono h)

def Agrees (U : ℕ → ℕ → Set X) :=
  ∀ n k m j, mark n k = mark m j → U n k = U m j

def Nested (U : ℕ → ℕ → Set X) :=
  ∀ n k m j, mark n k < mark m j → closure (U n k) ⊆ U m j

theorem compareRows (ok : ∀ n, Ready (rows fill R n)) :
    Agrees (rows fill R) ∧ Nested (rows fill R) := by
  have strict (l : ℕ) : StrictMono (mark l) := by
    intro i j h
    exact (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^l)).mpr
      (Nat.cast_lt.mpr h)
  constructor <;> intro n k m j h
  · obtain ⟨i, hi, ei⟩ := copy fill R (le_max_left n m) k
    obtain ⟨t, ht, et⟩ := copy fill R (le_max_right n m) j
    rw [← ei, ← et, (strict _).injective (hi.trans (h.trans ht.symm))]
  · obtain ⟨i, hi, ei⟩ := copy fill R (le_max_left n m) k
    obtain ⟨t, ht, et⟩ := copy fill R (le_max_right n m) j
    rw [← ei, ← et]
    exact chain _ (ok _) ((strict _).lt_iff_lt.mp (by rw [hi, ht]; exact h))

theorem build (N : ∀ F : Set X, IsClosed F → Protect F)
    (a : IsClosed A) (b : IsClosed B) (d : Disjoint A B) :
    ∃ U : ℕ → ℕ → Set X, A ⊆ U 0 0 ∧ U 0 1 = Bᶜ ∧
      (∀ n k, IsOpen (U n k)) ∧ Agrees U ∧ Nested U := by
  obtain ⟨V, av, init⟩ := start N a b d
  obtain ⟨gap, fit⟩ := chooseGap N
  have ok := ready _ _ fit init
  exact ⟨rows gap (first V B), av, rfl, fun n k => (ok n k).1, compareRows _ _ ok⟩

variable (U : ℕ → ℕ → Set X)

/-- The fallback is an entry even when no mark admits x. -/
def entries (x : X) : Set ℝ := {r | r = 1 ∨ ∃ n k, r = mark n k ∧ x ∈ U n k}

def reading (x : X) := sInf (entries U x)

omit [TopologicalSpace X] in
theorem fallback (x : X) : (1:ℝ) ∈ entries U x := Or.inl rfl

omit [TopologicalSpace X] in
theorem nonnegative (x : X) : (0:ℝ) ∈ lowerBounds (entries U x) := by
  rintro r (rfl | ⟨n,k,rfl,_⟩)
  · exact zero_le_one
  · unfold mark
    positivity

omit [TopologicalSpace X] in
theorem bounds (x : X) : reading U x ∈ Icc (0:ℝ) 1 :=
  ⟨le_csInf ⟨1, fallback U x⟩ (nonnegative U x),
    csInf_le ⟨0, nonnegative U x⟩ (fallback U x)⟩

omit [TopologicalSpace X] in
theorem admitted {n k : ℕ} {x : X} (hx : x ∈ U n k) : reading U x ≤ mark n k :=
  csInf_le ⟨0, nonnegative U x⟩ (Or.inr ⟨n,k,rfl,hx⟩ : mark n k ∈ entries U x)

omit [TopologicalSpace X] in
theorem leftEnd (av : A ⊆ U 0 0) : ∀ x ∈ A, reading U x = 0 := by
  intro x hx
  exact le_antisymm (by simpa [mark] using admitted U (av hx)) (bounds U x).1

theorem rightEnd (nest : Nested U) (avoid : U 0 1 = Bᶜ) :
    ∀ x ∈ B, reading U x = 1 := by
  intro x hx
  refine le_antisymm (bounds U x).2 (le_csInf ⟨1, fallback U x⟩ ?_)
  rintro r (rfl | ⟨n,k,rfl,mem⟩)
  · exact le_rfl
  · apply le_of_not_gt
    intro early
    have h : mark n k < mark 0 1 := by simpa [mark] using early
    have missed := nest _ _ _ _ h (subset_closure mem)
    rw [avoid] at missed
    exact missed hx

omit [TopologicalSpace X] in
theorem low (t : ℝ) (ht : t ≤ 1) :
    reading U ⁻¹' Iio t = ⋃ n, ⋃ k, ⋃ (_ : mark n k < t), U n k := by
  ext x
  simp only [mem_preimage, mem_Iio, mem_iUnion]
  constructor
  · intro h
    by_contra no
    apply h.not_ge
    apply le_csInf ⟨1, fallback U x⟩
    rintro r (rfl | ⟨n,k,rfl,hx⟩)
    · exact ht
    · exact le_of_not_gt fun early => no ⟨n,k,early,hx⟩
  · rintro ⟨n,k,early,hx⟩
    exact (admitted U hx).trans_lt early

theorem outside (nest : Nested U) {n k : ℕ} (h : mark n k < 1)
    {x : X} (miss : x ∉ closure (U n k)) : mark n k ≤ reading U x := by
  apply le_csInf ⟨1, fallback U x⟩
  rintro r (rfl | ⟨m,j,rfl,hx⟩)
  · exact h.le
  · exact le_of_not_gt fun before => miss (subset_closure
      (nest _ _ _ _ before (subset_closure hx)))

theorem high (nest : Nested U) (t : ℝ) (ht : 0 ≤ t) :
    reading U ⁻¹' Ioi t =
      ⋃ n, ⋃ k, ⋃ (_ : t < mark n k ∧ mark n k < 1), (closure (U n k))ᶜ := by
  ext x
  simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_compl_iff]
  constructor
  · intro h
    obtain ⟨n,k,tr,rx⟩ := between ht h
    obtain ⟨m,j,rs,sx⟩ := between (ht.trans tr.le) rx
    exact ⟨n,k,⟨tr, rx.trans_le (bounds U x).2⟩,
      fun hx => sx.not_ge (admitted U (nest _ _ _ _ rs hx))⟩
  · rintro ⟨n,k,⟨tr,r1⟩,miss⟩
    exact tr.trans_le (outside U nest r1 miss)

omit [TopologicalSpace X] in
theorem lowTest (t : ℝ) :
    reading U ⁻¹' Iio t = if t ≤ 1 then ⋃ n, ⋃ k, ⋃ (_ : mark n k < t), U n k else univ := by
  split
  · exact low U t ‹_›
  · exact eq_univ_of_forall (fun x => (bounds U x).2.trans_lt (lt_of_not_ge ‹_›))

theorem highTest (nest : Nested U) (t : ℝ) :
    reading U ⁻¹' Ioi t = if 0 ≤ t then
      ⋃ n, ⋃ k, ⋃ (_ : t < mark n k ∧ mark n k < 1), (closure (U n k))ᶜ else univ := by
  split
  · exact high U nest t ‹_›
  · exact eq_univ_of_forall (fun x => (lt_of_not_ge ‹_›).trans_le (bounds U x).1)

theorem rays (op : ∀ n k, IsOpen (U n k)) (nest : Nested U) (t : ℝ) :
    IsOpen (reading U ⁻¹' Ioi t) ∧ IsOpen (reading U ⁻¹' Iio t) := by
  rw [lowTest, highTest U nest]
  constructor
  · split
    · exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
        isOpen_iUnion fun _ => isClosed_closure.isOpen_compl
    · exact isOpen_univ
  · split
    · exact isOpen_iUnion fun n => isOpen_iUnion fun k => isOpen_iUnion fun _ => op n k
    · exact isOpen_univ

theorem ends (av : A ⊆ U 0 0) (avoid : U 0 1 = Bᶜ) (nest : Nested U) :
    (∀ x ∈ A, reading U x = 0) ∧ (∀ x ∈ B, reading U x = 1) :=
  ⟨leftEnd U av, rightEnd U nest avoid⟩

theorem continuousReading (op : ∀ n k, IsOpen (U n k)) (nest : Nested U) :
    Continuous (reading U) := OrderTopology.continuous_iff.mpr (rays U op nest)

theorem dialAnswer (N : ∀ F : Set X, IsClosed F → Protect F)
    (a : IsClosed A) (b : IsClosed B) (d : Disjoint A B) :
    ∃ V : ℕ → ℕ → Set X, A ⊆ V 0 0 ∧ V 0 1 = Bᶜ ∧
      (∀ n k, IsOpen (V n k)) ∧ Agrees V ∧ Nested V ∧
      (∀ x, reading V x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ A, reading V x = 0) ∧
      (∀ x ∈ B, reading V x = 1) ∧
      (∀ t, IsOpen (reading V ⁻¹' Ioi t) ∧ IsOpen (reading V ⁻¹' Iio t)) ∧
      Continuous (reading V) := by
  obtain ⟨V, av, avoid, op, agree, nest⟩ := build N a b d
  obtain ⟨left, right⟩ := ends V av avoid nest
  exact ⟨V, av, avoid, op, agree, nest, bounds V, left, right,
    rays V op nest, continuousReading V op nest⟩

theorem separate (N : ∀ F : Set X, IsClosed F → Protect F)
    (a : IsClosed A) (b : IsClosed B) (d : Disjoint A B) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) := by
  obtain ⟨V, _, _, _, _, _, rangeV, left, right, _, cont⟩ := dialAnswer N a b d
  exact ⟨reading V, cont, rangeV, left, right⟩

theorem rooms : IsClosed (Iic (-1:ℝ)) ∧ IsClosed (Ici (1:ℝ)) ∧
    Disjoint (Iic (-1:ℝ)) (Ici 1) := by
  refine ⟨isClosed_Iic, isClosed_Ici, disjoint_left.mpr ?_⟩
  intro x hx hy
  exact (by norm_num : ¬ (1:ℝ) ≤ -1) (le_trans hy hx)

theorem rayRoom {r s : ℝ} (h : r < s) : closure (Iio r) ⊆ Iio s :=
  (closure_minimal Iio_subset_Iic_self isClosed_Iic).trans (Iic_subset_Iio.mpr h)

def ramp (n k : ℕ) := Iio (mark n k)

theorem leftStretch (x : ℝ) (hx : x ≤ 0) : reading ramp x = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (bounds ramp x).1
  intro h
  obtain ⟨n,k,hk,tooSoon⟩ := between le_rfl h
  exact tooSoon.not_ge (admitted ramp (show x ∈ ramp n k from hx.trans_lt hk))

theorem missed : ¬ ∃ n k, 0 ∈ ramp n k ∧ mark n k = reading ramp 0 := by
  rintro ⟨n,k,h,eq⟩
  exact (ne_of_lt (show 0 < mark n k from h)) (eq.trans (leftStretch 0 le_rfl)).symm

theorem middle (x : ℝ) (hx : 0 < x) (h1 : x < 1) : reading ramp x = x := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨n,k,hk,tooSoon⟩ := between hx.le h
    exact tooSoon.not_ge (admitted ramp (show x ∈ ramp n k from hk))
  · apply le_csInf ⟨1, fallback ramp x⟩
    rintro r (rfl | ⟨n,k,rfl,mem⟩)
    · exact h1.le
    · exact (show x < mark n k from mem).le

theorem rightStretch (x : ℝ) (hx : 1 ≤ x) : reading ramp x = 1 := by
  refine le_antisymm (bounds ramp x).2 (le_csInf ⟨1, fallback ramp x⟩ ?_)
  rintro r (rfl | ⟨n,k,rfl,mem⟩)
  · exact le_rfl
  · exact hx.trans (show x < mark n k from mem).le

theorem lineAnswer :
    IsClosed (Iic (-1:ℝ)) ∧ IsClosed (Ici (1:ℝ)) ∧ Disjoint (Iic (-1:ℝ)) (Ici 1) ∧
    Iic (-1:ℝ) ⊆ ramp 0 0 ∧ ramp 0 1 = (Ici 1)ᶜ ∧
    (∀ n k, IsOpen (ramp n k)) ∧ Agrees ramp ∧ Nested ramp ∧
    (∀ x ≤ 0, reading ramp x = 0) ∧ (∀ x, 0 < x → x < 1 → reading ramp x = x) ∧
    (∀ x ≥ 1, reading ramp x = 1) ∧
    (¬ ∃ n k, 0 ∈ ramp n k ∧ mark n k = reading ramp 0) ∧
    Continuous (reading ramp) ∧ (∀ x ≤ -1, reading ramp x = 0) := by
  obtain ⟨a,b,d⟩ := rooms
  have av : Iic (-1:ℝ) ⊆ ramp 0 0 := Iic_subset_Iio.mpr (by norm_num [mark])
  have op : ∀ n k, IsOpen (ramp n k) := fun _ _ => isOpen_Iio
  have nest : Nested ramp := fun _ _ _ _ h => rayRoom h
  exact ⟨a,b,d,av,by simp [ramp, mark],op,fun _ _ _ _ h => congrArg Iio h,nest,
    leftStretch,middle,rightStretch,missed,continuousReading ramp op nest,
    fun x hx => leftStretch x (hx.trans (by norm_num))⟩

def backwards (n k : ℕ) := Iio (2 - mark n k)

theorem reverseAnswer :
    IsClosed (Iic (-1:ℝ)) ∧ IsClosed (Ici (1:ℝ)) ∧ Disjoint (Iic (-1:ℝ)) (Ici 1) ∧
    Iic (-1:ℝ) ⊆ backwards 0 0 ∧ backwards 0 1 = (Ici 1)ᶜ ∧
    (∀ n k, IsOpen (backwards n k)) ∧ Agrees backwards ∧
    (∀ n k m j, mark n k < mark m j → closure (backwards m j) ⊆ backwards n k) ∧
    1 ∈ Ici (1:ℝ) ∧ 1 ∈ backwards 0 0 ∧ reading backwards 1 = 0 ∧
    reading backwards 1 ≠ 1 ∧ ¬ backwards 0 0 ⊆ backwards 0 1 := by
  obtain ⟨a,b,d⟩ := rooms
  have av : Iic (-1:ℝ) ⊆ backwards 0 0 := Iic_subset_Iio.mpr (by norm_num [mark])
  have endV : backwards 0 1 = (Ici 1)ᶜ := by norm_num [backwards, mark]
  have rev (n k m j : ℕ) (h : mark n k < mark m j) :
      closure (backwards m j) ⊆ backwards n k := rayRoom (sub_lt_sub_left h _)
  have here : 1 ∈ backwards 0 0 := by norm_num [backwards,mark]
  have zero : reading backwards 1 = 0 :=
    le_antisymm (by simpa [mark] using admitted backwards here) (bounds backwards 1).1
  refine ⟨a,b,d,av,endV,fun _ _ => isOpen_Iio,
    fun _ _ _ _ h => congrArg (fun r : ℝ => Iio (2 - r)) h, rev, (mem_Ici.mpr le_rfl), here,
    zero, zero.trans_ne zero_ne_one, ?_⟩
  rw [endV]
  exact fun sub => sub here (mem_Ici.mpr le_rfl)

end
end Arche.Dial
