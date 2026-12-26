import Arche.Lessons.Next.N8Order.BusyPlan

/-! `set.order.eg-fourth-worker`: one more worker makes the work last longer. The job `k` of the prose is
the element `k - 1` of `Fin 9`. -/

namespace Arche.Lessons.Next.N8Order.FourthWorker

open Finset BusyPlan

/-- Job 1 before job 9, and job 4 before the jobs 5, 6, 7, 8; the hours are `3,2,2,2,4,4,4,4,9`. -/
def jobs : Work (Fin 9) where
  before i j := (i = 0 ∧ j = 8) ∨ (i = 3 ∧ (j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7))
  irrefl := by decide
  trans := by decide
  hours := ![3, 2, 2, 2, 4, 4, 4, 4, 9]
  pos := by decide

/-- The same order, and each job takes one hour less. -/
def shorter : Work (Fin 9) where
  before := jobs.before
  irrefl := jobs.irrefl
  trans := jobs.trans
  hours j := jobs.hours j - 1
  pos := by decide

/-- The same hours, and the jobs 5 and 6 no longer wait for job 4. -/
def freer : Work (Fin 9) where
  before i j := jobs.before i j ∧ ¬ (i = 3 ∧ (j = 4 ∨ j = 5))
  irrefl i h := jobs.irrefl i h.1
  trans := by unfold jobs; decide
  hours := jobs.hours
  pos := jobs.pos

instance : DecidableRel jobs.before := fun i j => by unfold jobs; infer_instance
instance : DecidableRel shorter.before := fun i j => by unfold shorter; infer_instance
instance : DecidableRel freer.before := fun i j => by unfold freer; infer_instance

/-- The list of the jobs `1, …, 9`. -/
def list : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- `m` workers who follow the list have the starting times `s`; this is a busy plan of length `T`. -/
def Gives (W : Work (Fin 9)) [DecidableRel W.before] (m : ℕ) (s : Fin 9 → ℕ) (T : ℕ) : Prop :=
  Follows W list m T s ∧ IsPlan W m s ∧ Busy W m s ∧ length W s = T

lemma gives_of_check {W : Work (Fin 9)} [DecidableRel W.before] {m : ℕ} {s : Fin 9 → ℕ} {T : ℕ}
    (h : (∀ j, (follow W list m T).lookup j = some (s j)) ∧
      (∀ t < length W s, (atWork W s t).card ≤ m) ∧
      (∀ i j, W.before i j → s i + W.hours i ≤ s j) ∧
      (∀ j, ∀ t < s j, (∀ i, W.before i j → s i + W.hours i ≤ t) → (atWork W s t).card = m) ∧
      length W s = T) : Gives W m s T :=
  ⟨h.1, isPlan_of_check h.2.1 h.2.2.1, busy_of_check h.2.2.2.1, h.2.2.2.2⟩

/-- Three workers: the jobs 1, 2, 3 begin at 0, job 4 at 2, job 9 at 3, the jobs 5, 6 at 4 and 7, 8 at 8.
All is finished at 12. -/
lemma three : Gives jobs 3 ![0, 0, 0, 2, 4, 4, 8, 8, 3] 12 :=
  gives_of_check (by decide +kernel)

/-- Four workers: the jobs 1, 2, 3, 4 begin at 0, the jobs 5, 6, 7 at 2, job 8 at 3, and job 9 at 6. All is
finished at 15. -/
lemma four : Gives jobs 4 ![0, 0, 0, 0, 2, 2, 2, 3, 6] 15 :=
  gives_of_check (by decide +kernel)

/-- Three workers, and each job takes one hour less: 13 hours. -/
lemma three_shorter : Gives shorter 3 ![0, 0, 0, 1, 2, 2, 2, 5, 5] 13 :=
  gives_of_check (by decide +kernel)

/-- Three workers, and the jobs 5 and 6 do not wait for job 4: 16 hours. -/
lemma three_freer : Gives freer 3 ![0, 0, 0, 2, 2, 3, 4, 6, 7] 16 :=
  gives_of_check (by decide +kernel)

/-- With nine workers the list gives a plan of 12 hours. -/
lemma nine : Gives jobs 9 ![0, 0, 0, 0, 2, 2, 2, 2, 3] 12 :=
  gives_of_check (by decide +kernel)

/-- The longest chain takes 12 hours: this is the length of a busy plan for nine workers. -/
lemma longest_jobs : longest jobs = 12 := by
  obtain ⟨-, plan, busy, len⟩ := nine
  rw [← (busy_plan jobs 9 (by norm_num)).2.2 (by simp) _ plan busy, len]

/-- With at least as many workers as jobs, fewer hours, fewer conditions and more workers do no harm: the
length of a busy plan is that of the longest chain, and this does not grow. -/
lemma no_harm {J : Type*} [Fintype J] [Nonempty J] {W W' : Work J} {m m' : ℕ}
    (hours : ∀ j, W'.hours j ≤ W.hours j) (order : ∀ i j, W'.before i j → W.before i j)
    (few : Fintype.card J ≤ m) (more : m ≤ m') {s s' : J → ℕ}
    (h : IsPlan W m s) (busy : Busy W m s) (h' : IsPlan W' m' s') (busy' : Busy W' m' s') :
    length W' s' ≤ length W s := by
  have hm : 1 ≤ m := Fintype.card_pos.trans_le few
  rw [(busy_plan W m hm).2.2 few s h busy,
    (busy_plan W' m' (hm.trans more)).2.2 (few.trans more) s' h' busy']
  classical
  refine Finset.sup_le fun C hC => ?_
  have hC : Chain W' C := by simpa using hC
  exact (sum_le_sum fun j _ => hours j).trans
    (chain_le fun i hi j hj hij => (hC i hi j hj hij).imp (order _ _) (order _ _))

/-- `set.order.eg-fourth-worker`. The plans of the prose with 12, 15, 13 and 16 hours are what the list
gives, and they are busy plans; job 9 begins at 3, 6, 5 and 7. The longest chain is that of the jobs 1 and 9
with 12 hours, and this is the length of every busy plan for nine or more workers. With as many workers as
jobs no such change does harm, for any jobs. -/
theorem fourth_worker :
    Gives jobs 3 ![0, 0, 0, 2, 4, 4, 8, 8, 3] 12 ∧
    Gives jobs 4 ![0, 0, 0, 0, 2, 2, 2, 3, 6] 15 ∧
    Gives shorter 3 ![0, 0, 0, 1, 2, 2, 2, 5, 5] 13 ∧
    Gives freer 3 ![0, 0, 0, 2, 2, 3, 4, 6, 7] 16 ∧
    (Chain jobs {0, 8} ∧ ∑ j ∈ {0, 8}, jobs.hours j = 12 ∧ longest jobs = 12 ∧
      ∀ m, 9 ≤ m → ∀ s, IsPlan jobs m s → Busy jobs m s → length jobs s = 12) ∧
    ∀ (J : Type*) [Fintype J] [Nonempty J] (W W' : Work J) (m m' : ℕ),
      (∀ j, W'.hours j ≤ W.hours j) → (∀ i j, W'.before i j → W.before i j) →
      Fintype.card J ≤ m → m ≤ m' → ∀ s s', IsPlan W m s → Busy W m s → IsPlan W' m' s' →
      Busy W' m' s' → length W' s' ≤ length W s := by
  refine ⟨three, four, three_shorter, three_freer, ⟨?_, by decide, longest_jobs, ?_⟩, ?_⟩
  · unfold Chain; decide
  · intro m hm s h busy
    rw [← longest_jobs]
    exact (busy_plan jobs m (by omega)).2.2 (by simpa using hm) s h busy
  · intro J _ _ W W' m m' hours order few more s s' h busy h' busy'
    exact no_harm hours order few more h busy h' busy'

end Arche.Lessons.Next.N8Order.FourthWorker
