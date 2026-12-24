import Mathlib
namespace Arche.Lessons.TruthInStructures.Completeness

inductive F where
  | p : ℕ → F
  | neg : F → F
  | imp : F → F → F
  deriving Countable, DecidableEq
open F
infixr:60 " ⟶ₚ " => F.imp

inductive D (g : Set F) : F → Prop where
  | hyp {a} : a ∈ g → D g a
  | k (a b) : D g (a ⟶ₚ b ⟶ₚ a)
  | s (a b c) : D g ((a ⟶ₚ b ⟶ₚ c) ⟶ₚ (a ⟶ₚ b) ⟶ₚ a ⟶ₚ c)
  | contra (a b) : D g ((neg a ⟶ₚ neg b) ⟶ₚ b ⟶ₚ a)
  | mp {a b} : D g (a ⟶ₚ b) → D g a → D g b

open D
variable {g h : Set F} {a b c : F}

lemma weaken (i : g ⊆ h) (d : D g a) : D h a := by
  induction d with
  | hyp m => exact hyp (i m)
  | k => exact k _ _
  | s => exact s _ _ _
  | contra => exact contra _ _
  | mp _ _ f x => exact mp f x

lemma liftD (a : F) (d : D g b) : D g (a ⟶ₚ b) := mp (k b a) d

/-- logic.models.deduction.proof (a) -/
theorem deduct (d : D (insert a g) b) : D g (a ⟶ₚ b) := by
  induction d with
  | hyp m =>
    rcases Set.mem_insert_iff.mp m with eq | m
    · rw [eq]
      exact mp (mp (s a (a ⟶ₚ a) a) (k _ _)) (k a a)
    · exact liftD _ (hyp m)
  | k => exact liftD _ (k _ _)
  | s => exact liftD _ (s _ _ _)
  | contra => exact liftD _ (contra _ _)
  | mp _ _ f x => exact mp (mp (s _ _ _) f) x

lemma first (a : F) : D (insert a g) a := hyp (Set.mem_insert _ _)
lemma keep (d : D g b) : D (insert a g) b := weaken (Set.subset_insert _ _) d

/-- logic.models.deduction.proof (b), explosion -/
theorem explode (d : D g (neg a)) : D g (a ⟶ₚ b) :=
  mp (contra _ _) (liftD _ d)

/-- logic.models.deduction.proof (b), elimination -/
theorem elim (d : D g (neg (neg a))) : D g a :=
  mp (mp (contra _ _) (explode d)) d

/-- logic.models.deduction.proof (b), introduction -/
theorem double (d : D g a) : D g (neg (neg a)) :=
  mp (mp (contra _ _) (deduct (elim (first _)))) d

/-- logic.models.deduction.proof (c), contraposition -/
theorem cp (d : D g (a ⟶ₚ b)) : D g (neg b ⟶ₚ neg a) :=
  mp (contra _ _) (deduct (double (mp (keep d) (elim (first _)))))

/-- logic.models.deduction.proof (c), false implication -/
theorem reject (d : D g a) (e : D g (neg b)) : D g (neg (a ⟶ₚ b)) :=
  mp (cp (deduct (mp (first _) (keep d)))) e

/-- logic.models.deduction.proof (d) -/
theorem splitD (d : D g (a ⟶ₚ b)) (e : D g (neg a ⟶ₚ b)) : D g b := by
  have nb : D (insert (neg b) g) (neg b) := first _
  have db := mp (keep e) (mp (keep (cp d)) nb)
  have aux : D g (neg b ⟶ₚ neg (a ⟶ₚ a ⟶ₚ a)) :=
    deduct (mp (explode nb) db)
  exact mp (mp (contra _ _) aux) (k _ _)

def val (v : ℕ → Prop) : F → Prop
  | p n => v n
  | neg x => ¬ val v x
  | imp x y => val v x → val v y

def Entails (g : Set F) (a : F) :=
  ∀ v, (∀ x ∈ g, val v x) → val v a

lemma sound (d : D g a) : Entails g a := by
  intro v hv
  induction d with
  | hyp m => exact hv _ m
  | k => exact fun x _ => x
  | s => exact fun f l x => f x (l x)
  | contra => simp only [val]; tauto
  | mp _ _ f x => exact f x

lemma atStage {t : ℕ → Set F} (mono : Monotone t) (d : D (⋃ n, t n) a) :
    ∃ n, D (t n) a := by
  induction d with
  | hyp m =>
    obtain ⟨n,l⟩ := Set.mem_iUnion.mp m
    exact ⟨n,hyp l⟩
  | k => exact ⟨0,k _ _⟩
  | s => exact ⟨0,s _ _ _⟩
  | contra => exact ⟨0,contra _ _⟩
  | mp _ _ f x =>
    obtain ⟨i,l⟩ := f
    obtain ⟨j,r⟩ := x
    exact ⟨max i j,mp (weaken (mono (le_max_left i j)) l)
      (weaken (mono (le_max_right i j)) r)⟩

lemma enlarge (bad : ¬ D g a) :
    ∃ t, g ⊆ t ∧ ¬ D t a ∧ ∀ x ∉ t, D (insert x t) a := by
  classical
  let : Nonempty F := ⟨p 0⟩
  obtain ⟨e,he⟩ := exists_surjective_nat F
  let t : ℕ → Set F := Nat.rec g fun n s =>
    if D (insert (e n) s) a then s else insert (e n) s
  have step (n) : t (n+1) = if D (insert (e n) (t n)) a then t n
      else insert (e n) (t n) := rfl
  have mono : Monotone t := monotone_nat_of_le_succ fun n => by
    rw [step]; split <;> simp
  have safe (n) : ¬ D (t n) a := by
    induction n with
    | zero => exact bad
    | succ n ih => rw [step]; split <;> assumption
  refine ⟨⋃ n, t n,Set.subset_iUnion t 0,?_,?_⟩
  · intro d
    obtain ⟨n,l⟩ := atStage mono d
    exact safe n l
  · intro x hx
    obtain ⟨n,rfl⟩ := he x
    apply weaken (Set.insert_subset_insert (Set.subset_iUnion t n))
    by_contra h
    exact hx (Set.mem_iUnion.mpr ⟨n+1,by rw [step,ite_eq_right h]; simp⟩)

/-- logic.models.completeness.proof-by-maximal-sets -/
theorem maximalSets : D g a ↔ Entails g a := by
  refine ⟨sound,fun sem => ?_⟩
  by_contra bad
  obtain ⟨t,i,safe,full⟩ := enlarge bad
  have closed {x} (d : D t x) : x ∈ t := by
    by_contra h
    exact safe (mp (deduct (full x h)) d)
  have no (x) : neg x ∈ t ↔ x ∉ t := by
    refine ⟨fun n m => safe (mp (explode (hyp n)) (hyp m)),fun m => ?_⟩
    by_contra n
    exact safe (splitD (deduct (full x m)) (deduct (full _ n)))
  have arrow (x y) : imp x y ∈ t ↔ (x ∈ t → y ∈ t) := by
    refine ⟨fun f m => closed (mp (hyp f) (hyp m)),fun l => ?_⟩
    by_cases m : x ∈ t
    · exact closed (liftD x (hyp (l m)))
    · exact closed (explode (hyp ((no x).mpr m)))
  let v := fun n => p n ∈ t
  have truth (x) : val v x ↔ x ∈ t := by
    induction x with
    | p => rfl
    | neg x ih => rw [val,ih,no]
    | imp x y l r => rw [val,l,r,arrow]
  exact safe (hyp ((truth a).mp (sem v fun x m => (truth x).mpr (i m))))

def vars : F → Finset ℕ
  | p n => {n}
  | neg x => vars x
  | imp x y => vars x ∪ vars y

open scoped Classical
noncomputable def signed (v : ℕ → Prop) (x : F) := if val v x then x else neg x

lemma row (v : ℕ → Prop) (x : F) (ctx : ∀ n ∈ vars x, signed v (p n) ∈ g) :
    D g (signed v x) := by
  induction x with
  | p n => exact hyp (ctx n (by simp [vars]))
  | neg x ih =>
    have d := ih ctx
    by_cases h : val v x
    · simp [signed,val,h] at d ⊢
      exact double d
    · simpa [signed,val,h] using d
  | imp x y l r =>
    have dx := l fun n m => ctx n (Finset.mem_union_left _ m)
    have dy := r fun n m => ctx n (Finset.mem_union_right _ m)
    by_cases hy : val v y
    · simp [signed,val,hy] at dy ⊢
      exact liftD _ dy
    by_cases hx : val v x
    · simp [signed,val,hx,hy] at dx dy ⊢
      exact reject dx dy
    · simp [signed,val,hx] at dx ⊢
      exact explode dx

lemma removeVars (s : Finset ℕ)
    (rows : ∀ v, D ((fun n => signed v (p n)) '' (s : Set ℕ)) a) : D ∅ a := by
  induction s using Finset.induction_on with
  | empty => simpa using rows (fun _ => True)
  | @insert i t hi ih =>
    apply ih
    intro v
    let ctx := (fun n => signed v (p n)) '' (t : Set ℕ)
    have branch (q : Prop) : D (insert (if q then p i else neg (p i)) ctx) a := by
      apply weaken _ (rows (Function.update v i q))
      rintro _ ⟨n,m,rfl⟩
      rcases Finset.mem_insert.mp m with rfl|l
      · simp [signed,val]
      · have ne : n ≠ i := by rintro rfl; contradiction
        right
        exact ⟨n,l,by simp [signed,val,ne]; rfl⟩
    exact splitD (deduct (show D (insert (p i) ctx) a by simpa using branch True))
      (deduct (by simpa using branch False))

lemma taut (h : ∀ v, val v a) : D ∅ a := by
  apply removeVars (vars a)
  intro v
  have d := row (g := (fun n => signed v (p n)) '' (vars a : Set ℕ)) v a
    (fun n m => ⟨n,m,rfl⟩)
  simpa [signed,h] using d

def chain (l : List F) (x : F) := l.foldr imp x

lemma chainVal (v : ℕ → Prop) (l : List F) :
    val v (chain l a) ↔ ((∀ x ∈ l, val v x) → val v a) := by
  induction l with
  | nil => simp [chain]
  | cons x l ih =>
    change val v (imp x (chain l a)) ↔ _
    rw [val,ih,List.forall_mem_cons,and_imp]

lemma applyChain (l : List F) (m : ∀ x ∈ l, x ∈ g) (d : D g (chain l a)) : D g a := by
  induction l with
  | nil => exact d
  | cons x l ih =>
    rw [List.forall_mem_cons] at m
    exact ih m.2 (mp d (hyp m.1))

/-- logic.models.completeness.proof-by-truth-tables -/
theorem tables (fin : g.Finite) : D g a ↔ Entails g a := by
  refine ⟨sound,fun sem => ?_⟩
  let l := fin.toFinset.toList
  have mem (x) : x ∈ l ↔ x ∈ g := by simp [l]
  have h : ∀ v, val v (chain l a) := fun v =>
    (chainVal v l).mpr fun ctx => sem v fun x m => ctx x ((mem x).mpr m)
  exact applyChain l (fun x => (mem x).mp) (weaken (Set.empty_subset _) (taut h))

end Arche.Lessons.TruthInStructures.Completeness
