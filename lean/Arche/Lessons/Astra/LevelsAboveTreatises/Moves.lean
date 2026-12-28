import Mathlib
import Arche.Lessons.Quivers.Roots

namespace Arche.Lessons.Astra.LevelsAboveTreatises.Moves
open Arche.Lessons.Quivers Arche.Lessons.Quivers.Roots Finset
noncomputable section
variable {I A : Type} [Fintype I] [Fintype A] (Q : Quiv I A)
def Pos (x : I → ℤ) := form Q x = 1 ∧ ∀ i, 0 ≤ x i
def val (c : I → ℝ) (x : I → ℤ) := ∑ i, c i * x i
def Red (c : I → ℝ) (x : I → ℤ) := Pos Q x ∧ val c x < 0
def count (c : I → ℝ) := Nat.card {x // Red Q c x}
def positive := Nat.card {x // Pos Q x}

variable {Q}
lemma nz {x : I → ℤ} (hx : form Q x = 1) : x ≠ 0 := by
  rintro rfl
  simp [form] at hx

lemma negform (x : I → ℤ) : form Q (-x) = form Q x := by simp [form]
lemma uniqueSign {x : I → ℤ} (hx : Pos Q x) : ¬ Pos Q (-x) := by
  intro hn
  apply nz hx.1
  funext i
  have h := hn.2 i
  simp only [Pi.neg_apply] at h
  exact le_antisymm (by change x i ≤ 0; omega) (hx.2 i)

variable (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Q x)
include hp in
theorem double :
    Nat.card {x : I → ℤ // form Q x = 1} = 2 * positive Q := by
  classical
  let f : Bool × {x // Pos Q x} → {x : I → ℤ // form Q x = 1} :=
    fun p => if p.1 then ⟨p.2.val,p.2.property.1⟩ else
      ⟨-p.2.val,(negform _).trans p.2.property.1⟩
  have inj : Function.Injective f := by
    rintro ⟨a,⟨x,hx⟩⟩ ⟨b,⟨y,hy⟩⟩ h
    cases a <;> cases b <;> simp [f] at h ⊢
    all_goals first | exact h | exact (uniqueSign hx (h.symm ▸ hy)).elim |
      exact (uniqueSign hy (h ▸ hx)).elim
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rcases sign hp hx with h|h
    · exact ⟨(true,⟨x,hx,h⟩),rfl⟩
    · exact ⟨(false,⟨-x,(negform _).trans hx,fun i => neg_nonneg.mpr (h i)⟩),by simp [f]⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_prod]
  simp [positive]

variable [DecidableEq I]
def unit (i : I) := (Pi.single i 1 : I → ℤ)

include hp in
lemma exchange (i : I) {x : I → ℤ} (hx : Pos Q x) (hne : x ≠ unit i) :
    Pos Q (s Q i x) ∧ s Q i x ≠ unit i := by
  have far : ∃ j, j ≠ i ∧ 0 < x j := by
    by_contra! h
    have z (j) (hj : j ≠ i) : x j = 0 := le_antisymm (h j hj) (hx.2 j)
    have one : x i ^ 2 = 1 := by
      have e := hx.1
      unfold form at e
      rw [sum_eq_single i, sum_eq_zero,sub_zero] at e
      · exact e
      · intro a _
        by_cases ha : Q.src a = i
        · rw [z _ (show Q.tgt a ≠ i from fun h' => no_loop hp a (ha.trans h'.symm)),mul_zero]
        · rw [z _ ha,zero_mul]
      · intros; rw [z _ (by assumption)]; simp
      · simp
    apply hne
    funext j
    by_cases hj : j = i
    · subst j; simp [unit]; nlinarith [hx.2 i]
    · simp [unit,hj,z j hj]
  obtain ⟨j,hj,hpos⟩ := far
  have e := (form_s hp i x).trans hx.1
  have h := s_ne Q hj x
  refine ⟨⟨e,(sign hp e).resolve_right (fun k => hpos.not_ge (h ▸ k j))⟩,?_⟩
  intro eq
  rw [eq] at h
  simp [unit,hj] at h
  omega

/-- On each unit vector this updates the number by the prescribed
payment. On every vector the payment is extended by linearity. -/
def Plays (Q : Quiv I A) (c d : I → ℝ) (i : I) : Prop :=
  c i < 0 ∧ ∀ x : I → ℤ, val d x = val c x + (-c i)*(2*x i - nb Q i x)

lemma adjoint {c d : I → ℝ} {i : I} (h : Plays Q c d i) (x : I → ℤ) :
    val d x = val c (s Q i x) := by
  rw [h.2]
  unfold val
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => c j * (s Q i x j:ℝ)) (mem_univ i)]
  rw [s_self, sum_congr (s₁ := univ.erase i) (s₂ := univ.erase i) rfl
    (f := fun j => c j * (s Q i x j:ℝ)) (g := fun j => c j * (x j:ℝ))
    (fun j hj => by rw [s_ne _ (mem_erase.mp hj).1])]
  push_cast
  ring

lemma single (c : I → ℝ) (i : I) : val c (unit i) = c i := by
  simp [val,unit,Pi.single_apply]

theorem tally (hc : Q.Connected) (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Q x)
    {c d : I → ℝ} {i : I} (h : Plays Q c d i) :
    count Q c = count Q d + 1 := by
  classical
  let F (b : I → ℝ) := (show {x | Red Q b x}.Finite from
    (finite_roots hc hp).subset fun _ h => h.1.1).toFinset
  have mem (b x) : x ∈ F b ↔ Red Q b x := by simp [F]
  have size (b) : (F b).card = count Q b := by
    unfold F
    rw [← Set.ncard_eq_toFinset_card _ _]; rfl
  have one : unit i ∈ F c := (mem _ _).mpr ⟨⟨form_single hp i,by
    intro j; simp [unit,Pi.single_apply]; split <;> simp⟩,by rw [single]; exact h.1⟩
  have si : s Q i (unit i) = -unit i := by
    unfold unit
    rw [s_eq, B_self,form_single hp i]
    ext j; simp [Pi.single_apply]; split <;> simp
  have no : unit i ∉ F d := by
    rw [mem]
    intro he
    have n := he.2
    rw [adjoint h,si,show val c (-unit i) = -val c (unit i) by simp [val],single] at n
    linarith [h.1]
  have bij : (F d).card = ((F c).erase (unit i)).card := by
    apply card_bij' (fun x _ => s Q i x) (fun x _ => s Q i x)
    · intro x hx
      obtain ⟨a,b⟩ := (mem _ _).mp hx
      obtain ⟨p,q⟩ := exchange hp i a (by rintro rfl; contradiction)
      exact mem_erase.mpr ⟨q,(mem _ _).mpr ⟨p,by rwa [← adjoint h]⟩⟩
    · intro x hx
      obtain ⟨ne,hx⟩ := mem_erase.mp hx
      obtain ⟨a,b⟩ := (mem _ _).mp hx
      exact (mem _ _).mpr ⟨(exchange hp i a ne).1,by rwa [adjoint h,s_s hp]⟩
    · exact fun x _ => s_s hp i x
    · exact fun x _ => s_s hp i x
  rw [← size,← size,bij,card_erase_add_one one]
omit [DecidableEq I] in
lemma good {Q : Quiv I A} (hl : Dynkin.OnList Q) (x : I → ℤ) (hx : x ≠ 0) :
    0 < form Q x := by
  have p := Dynkin.pos_of_onList hl (fun i => (x i:ℝ)) (by
    intro h; apply hx; ext i; simpa using congrFun h i)
  rw [← Int.cast_pos (R := ℝ)]
  simpa [form] using p

def bill (Q : Quiv I A) (i j : I) := 2 * unit j i - nb Q i (unit j)

lemma bill_sum (x : I → ℤ) (i : I) :
    ∑ j, bill Q i j * x j = 2*x i - nb Q i x := by
  unfold bill nb
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,sum_mul]
  congr 1
  · simp [unit,Pi.single_apply]
  · rw [sum_comm]
    apply sum_congr rfl
    intro a _
    simp [add_mul,sum_add_distrib,ite_mul,unit,Pi.single_apply]

def afterMove (Q : Quiv I A) (i : I) (c : I → ℝ) (j : I) := c j - c i * bill Q i j

theorem legal (c : I → ℝ) (i : I) (h : c i < 0) :
    Plays Q c (afterMove Q i c) i := by
  refine ⟨h,fun x => ?_⟩
  have e := congrArg (Int.cast : ℤ → ℝ) (bill_sum (Q := Q) x i)
  push_cast at e
  simp only [val,afterMove,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,e]
  ring

omit [DecidableEq I] in
lemma done (c : I → ℝ) (h : ∀ i, 0 ≤ c i) : count Q c = 0 := by
  have : IsEmpty {x // Red Q c x} := ⟨fun ⟨x,hx⟩ =>
    hx.2.not_ge (sum_nonneg fun i _ => mul_nonneg (h i) (by exact_mod_cast hx.1.2 i))⟩
  simp [count]

omit [DecidableEq I] in
lemma start : count Q (fun _ => -1) = positive Q := by
  have eq : Red Q (fun _ => -1) = Pos Q := by
    funext x
    apply propext
    refine ⟨And.left,fun hx => ⟨hx,?_⟩⟩
    have ne := nz hx.1
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have hi' : 0 < x i := lt_of_le_of_ne (hx.2 i) (Ne.symm hi)
    have h : 0 < ∑ j, (x j:ℝ) := sum_pos' (fun j _ => by exact_mod_cast hx.2 j)
      ⟨i,mem_univ _,by exact_mod_cast hi'⟩
    simpa [val] using h
  rw [count,positive,eq]

inductive Play (Q : Quiv I A) : (I → ℝ) → (I → ℝ) → ℕ → Prop
  | nil (x) : Play Q x x 0
  | cons {x y z i n} : Plays Q x y i → Play Q y z n → Play Q x z (n+1)

theorem length (hc : Q.Connected) (hl : Dynkin.OnList Q) {c d n} (p : Play Q c d n) :
    count Q c = count Q d + n ∧ ((∀ i, 0 ≤ d i) ↔ n = count Q c) := by
  have eq : count Q c = count Q d + n := by
    induction p with
    | nil => simp
    | cons h _ ih => rw [tally hc (good hl) h,ih]; omega
  refine ⟨eq,fun h => by rw [eq,done d h,zero_add],fun h i => ?_⟩
  by_contra! hi
  have := tally hc (good hl) (legal d i hi)
  omega

theorem roots (hl : Dynkin.OnList Q) (i : I) (x : I → ℤ) :
    (form Q x = 1 → (∀ j, 0 ≤ x j) ∨ ∀ j, x j ≤ 0) ∧
    form Q (s Q i x) = form Q x ∧ s Q i (s Q i x) = x :=
  ⟨sign (good hl),form_s (good hl) i x,s_s (good hl) i x⟩

theorem finish (hc : Q.Connected) (hl : Dynkin.OnList Q) (c : I → ℝ) :
    ∃ d, Play Q c d (count Q c) ∧ ∀ i, 0 ≤ d i := by
  by_cases hn : ∀ i, 0 ≤ c i
  · rw [done c hn]
    exact ⟨c,.nil c,hn⟩
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have t := tally hc (good hl) (legal c i hi)
  obtain ⟨d,p,b⟩ := finish hc hl (afterMove Q i c)
  rw [t]
  exact ⟨d,.cons (legal c i hi) p,b⟩
termination_by count Q c
decreasing_by omega
end
end Arche.Lessons.Astra.LevelsAboveTreatises.Moves

