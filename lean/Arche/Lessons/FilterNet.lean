import Arche.Lessons.CountableBase

/-! B 3.5. Work with families of sets, so inclusion always means inclusion of
the recorded sets, and even a proposed invalid index has a well-defined test. -/

namespace Arche.FilterNet
open Set

variable {X I : Type*} [Preorder I] {F : Set (Set X)}

def Stages (I : Type*) [Preorder I] : Prop :=
  Nonempty I ∧ ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k

def record (η : I → X) : Set (Set X) :=
  {U | ∃ i, ∀ j ≥ i, η j ∈ U}

structure Laws (F : Set (Set X)) : Prop where
  someSet : F.Nonempty
  enlarge : ∀ {A B}, A ∈ F → A ⊆ B → B ∈ F
  meet : ∀ {A B}, A ∈ F → B ∈ F → A ∩ B ∈ F

def Proper (F : Set (Set X)) : Prop := Laws F ∧ ∅ ∉ F

structure Mark (F : Set (Set X)) where
  patch : Set X
  point : X
  listed : patch ∈ F
  inside : point ∈ patch

instance markOrder : Preorder (Mark F) where
  le i j := j.patch ⊆ i.patch
  le_refl _ := Subset.rfl
  le_trans _ _ _ hij hjk := Subset.trans hjk hij

def readPoint (F : Set (Set X)) : Mark F → X := Mark.point

theorem pointExists (h : Proper F) {A : Set X} (ha : A ∈ F) : A.Nonempty := by
  by_contra hn
  exact h.2 ((Set.not_nonempty_iff_eq_empty.mp hn) ▸ ha)

theorem start (h : Proper F) : Nonempty (Mark F) := by
  obtain ⟨A, ha⟩ := h.1.someSet
  have full := h.1.enlarge ha (subset_univ A)
  obtain ⟨x, hx⟩ := pointExists h full
  exact ⟨⟨univ, x, full, hx⟩⟩

theorem common (h : Proper F) (i j : Mark F) :
    ∃ k, i ≤ k ∧ j ≤ k := by
  have listed := h.1.meet i.listed j.listed
  obtain ⟨c, hc⟩ := pointExists h listed
  exact ⟨⟨_, c, listed, hc⟩, inter_subset_left, inter_subset_right⟩

theorem index (h : Proper F) : Stages (Mark F) := ⟨start h, common h⟩

theorem fromMember (h : Proper F) : F ⊆ record (readPoint F) := by
  intro U hu
  obtain ⟨u, hU⟩ := pointExists h hu
  refine ⟨⟨U, u, hu, hU⟩, ?_⟩
  intro j hj
  exact (show j.patch ⊆ U from hj) j.inside

/-- Only closure under enlargement is used here. -/
theorem fromTail (laws : Laws F) : record (readPoint F) ⊆ F := by
  rintro U ⟨i, hi⟩
  apply laws.enlarge i.listed
  intro y hy
  exact hi ⟨i.patch, y, i.listed, hy⟩ (show i.patch ⊆ i.patch from Subset.rfl)

theorem recover (h : Proper F) : record (readPoint F) = F :=
  Subset.antisymm (fromTail h.1) (fromMember h)

def reaches [TopologicalSpace X] (F : Set (Set X)) (x : X) : Prop :=
  ∀ U, IsOpen U → x ∈ U → U ∈ F

theorem convergence [TopologicalSpace X] (h : Proper F) (x : X) :
    reaches (record (readPoint F)) x ↔ reaches F x :=
  ⟨fun hx U ho hu => fromTail h.1 (hx U ho hu), fun hx U ho hu => fromMember h (hx U ho hu)⟩

/-- We use monotone cofinal reindexing between directed preorders. -/
def Subnet {J : Type*} [Preorder J] (η : I → X) (ν : J → X) : Prop :=
  Stages I ∧ Stages J ∧ ∃ φ : J → I, Monotone φ ∧ (∀ i, ∃ j, i ≤ φ j) ∧ ν = η ∘ φ

theorem days : Stages ℕ :=
  ⟨⟨0⟩, fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩⟩

theorem pace {φ : ℕ → ℕ} (h : StrictMono φ) (k : ℕ) : k ≤ φ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h (Nat.lt_succ_self _)))

theorem subsequence (η : ℕ → X) {φ : ℕ → ℕ} (h : StrictMono φ) :
    Stages ℕ ∧ Monotone φ ∧ (∀ i, ∃ j, i ≤ φ j) ∧ Subnet η (η ∘ φ) := by
  have cofinal : ∀ i, ∃ j, i ≤ φ j := fun i => ⟨i, pace h i⟩
  exact ⟨days, h.monotone, cofinal, days, days, φ, h.monotone, cofinal, rfl⟩

noncomputable def peak (n : ℕ) : ℝ := 1 / (n + 2 : ℝ)

theorem peakFacts (n : ℕ) :
    (∃ q : ℚ, (q : ℝ) = peak n) ∧ 0 < peak n ∧ peak n < 1 := by
  unfold peak
  refine ⟨⟨1 / (n + 2 : ℚ), by push_cast; rfl⟩, by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

noncomputable def tooth (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ peak n then t / peak n else (1 - t) / (1 - peak n)

theorem toothTest (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tooth n t ∈ Icc (0 : ℝ) 1 ∧ (tooth n t = 1 ↔ t = peak n) := by
  obtain ⟨_, hp, hp'⟩ := peakFacts n
  unfold tooth
  split_ifs with h
  · exact ⟨⟨div_nonneg ht.1 hp.le, div_le_one_of_le₀ h hp.le⟩, div_eq_one_iff_eq hp.ne'⟩
  · have den := sub_pos.mpr hp'
    have hlt : 1 - t < 1 - peak n := sub_lt_sub_left (lt_of_not_ge h) 1
    refine ⟨⟨div_nonneg (sub_nonneg.mpr ht.2) den.le, div_le_one_of_le₀ hlt.le den.le⟩, ?_⟩
    rw [div_eq_one_iff_eq den.ne']
    exact iff_of_false hlt.ne (ne_of_gt (lt_of_not_ge h))

theorem ends (n : ℕ) : tooth n 0 = 0 ∧ tooth n 1 = 0 := by
  obtain ⟨_, hp, hp'⟩ := peakFacts n
  simp [tooth, hp.le, not_le.mpr hp']

noncomputable def frame (n : ℕ) (t : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨tooth n t, (toothTest n t.property).1⟩

theorem dated : Function.Injective frame := by
  intro m n e
  have hp := (peakFacts m).2
  let t : Icc (0 : ℝ) 1 := ⟨peak m, hp.1.le, hp.2.le⟩
  have eq : tooth m t = tooth n t := congrArg Subtype.val (congrFun e t)
  have he : peak m = peak n := (toothTest n t.property).2.mp
    (eq ▸ (toothTest m t.property).2.mpr rfl)
  simp only [peak, one_div, inv_inj, add_left_inj, Nat.cast_inj] at he
  exact he

/-- The two successive positions that play frame k. -/
theorem copies (k : ℕ) : (2 * k) / 2 = k ∧ (2 * k + 1) / 2 = k := by
  omega

theorem doubleTime (η : ℕ → X) : Subnet η (fun j => η (j / 2)) := by
  refine ⟨days, days, fun j => j / 2, fun _ _ h => Nat.div_le_div_right h, ?_, rfl⟩
  exact fun k => ⟨2 * k, (copies k).1.ge⟩

theorem noReplay {η : ℕ → X} (h : Function.Injective η) :
    ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ (fun j => η (j / 2)) = η ∘ φ := by
  rintro ⟨φ, hφ, e⟩
  have h0 : η 0 = η (φ 0) := (congrArg η (copies 0).1.symm).trans (congrFun e 0)
  have h1 : η 0 = η (φ 1) := (congrArg η (copies 0).2.symm).trans (congrFun e 1)
  exact (hφ Nat.zero_lt_one).ne (h (h0.symm.trans h1))

theorem replay : (∀ n, tooth n 0 = 0 ∧ tooth n 1 = 0) ∧
    Function.Injective frame ∧ Subnet frame (fun j => frame (j / 2)) ∧
      ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ (fun j => frame (j / 2)) = frame ∘ φ :=
  ⟨ends, dated, doubleTime frame, noReplay dated⟩

/-- Definition 3.4 uses downward direction inside F. -/
def Book (F : Set (Set X)) : Prop :=
  F.Nonempty ∧ (∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ⊆ A ∩ B) ∧
    (∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F)

theorem bookLaws (F : Set (Set X)) : Laws F ↔ Book F := by
  constructor
  · intro l
    exact ⟨l.someSet, fun A ha B hb => ⟨A ∩ B, l.meet ha hb, Subset.rfl⟩,
      fun _ ha _ h => l.enlarge ha h⟩
  · rintro ⟨ne, small, up⟩
    refine ⟨ne, fun {_ _} ha h => up _ ha _ h, ?_⟩
    intro A B ha hb
    obtain ⟨C, hc, h⟩ := small A ha B hb
    exact up C hc _ h

theorem bookProper (F : Set (Set X)) : Proper F ↔ Book F ∧ ∃ A, A ∉ F := by
  constructor
  · rintro ⟨l, h⟩
    exact ⟨(bookLaws F).mp l, ∅, h⟩
  · rintro ⟨b, A, ha⟩
    have l := (bookLaws F).mpr b
    exact ⟨l, fun h => ha (l.enlarge h (empty_subset _))⟩

theorem neverEmpty (η : I → X) : ∅ ∉ record η := by
  rintro ⟨i, hi⟩
  exact hi i le_rfl

theorem recordProper (h : Stages I) (η : I → X) : Proper (record η) := by
  obtain ⟨⟨i⟩, bound⟩ := h
  refine ⟨⟨⟨univ, i, fun _ _ => mem_univ _⟩, ?_, ?_⟩, neverEmpty η⟩
  · rintro A B ⟨j, hj⟩ hab
    exact ⟨j, fun k hk => hab (hj k hk)⟩
  · rintro A B ⟨j, hj⟩ ⟨k, hk⟩
    obtain ⟨l, hjl, hkl⟩ := bound j k
    exact ⟨l, fun m hl => ⟨hj m (hjl.trans hl), hk m (hkl.trans hl)⟩⟩

theorem emptyIndex [IsEmpty I] (η : I → X) :
    (∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) ∧ univ ∉ record η :=
  ⟨fun i => isEmptyElim i, fun ⟨i, _⟩ => isEmptyElim i⟩

theorem impossible (η : I → X) : record η ≠ univ :=
  fun h => neverEmpty η (h ▸ mem_univ _)

theorem ties {A : Set X} (h : A ∈ F) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) : ∃ i j : Mark F, i ≤ j ∧ j ≤ i ∧ i ≠ j :=
  ⟨⟨A, x, h, hx⟩, ⟨A, y, h, hy⟩, show A ⊆ A from Subset.rfl,
    show A ⊆ A from Subset.rfl, fun e => hne (congrArg Mark.point e)⟩

abbrev onlyFull (X : Type*) : Set (Set X) := {univ}

def markAll (x : X) : Mark (onlyFull X) := ⟨univ, x, rfl, mem_univ x⟩

theorem alwaysLater (i j : Mark (onlyFull X)) : i ≤ j := by
  have full : i.patch = univ := i.listed
  change j.patch ⊆ i.patch
  rw [full]
  exact subset_univ _

theorem fullStages (a : X) : Stages (Mark (onlyFull X)) :=
  ⟨⟨markAll a⟩, fun _ _ => ⟨markAll a, alwaysLater _ _, alwaysLater _ _⟩⟩

theorem fullRecord (a : X) : record (readPoint (onlyFull X)) = onlyFull X := by
  ext U
  constructor
  · rintro ⟨i, hi⟩
    exact Set.eq_univ_of_forall (fun x => hi (markAll x) (alwaysLater _ _))
  · intro h
    have eq : U = univ := h
    exact ⟨markAll a, fun j _ => eq.symm ▸ mem_univ _⟩

theorem wholeProper (a : X) : Proper (onlyFull X) := by
  refine ⟨⟨⟨univ, rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro A B (ha : A = univ) h
    exact Set.eq_univ_of_forall (fun x => h (ha.symm ▸ mem_univ x))
  · rintro A B (ha : A = univ) (hb : B = univ)
    exact show A ∩ B = univ by rw [ha, hb, inter_self]
  · intro h
    exact show a ∈ (∅ : Set X) from (show (∅ : Set X) = univ from h).symm ▸ mem_univ a

theorem allSubsets (X : Type*) : Laws (univ : Set (Set X)) :=
  ⟨⟨∅, mem_univ _⟩, fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩

theorem disjointMarks : ¬ Stages (Mark (univ : Set (Set Bool))) := by
  intro h
  let i : Mark (univ : Set (Set Bool)) := ⟨{false}, false, mem_univ _, rfl⟩
  let j : Mark (univ : Set (Set Bool)) := ⟨{true}, true, mem_univ _, rfl⟩
  obtain ⟨k, hi, hj⟩ := h.2 i j
  have hoff : k.point = false := (show k.patch ⊆ {false} from hi) k.inside
  have hon : k.point = true := (show k.patch ⊆ {true} from hj) k.inside
  exact Bool.false_ne_true (hoff.symm.trans hon)

theorem switchTest : Proper (onlyFull Bool) ∧
    (∃ i j : Mark (onlyFull Bool), i ≤ j ∧ j ≤ i ∧ i ≠ j) ∧
    record (readPoint (onlyFull Bool)) = onlyFull Bool ∧
    {false} ∈ record (fun _ : Unit => false) ∧ {false} ∉ onlyFull Bool ∧
    Laws (univ : Set (Set Bool)) ∧ ¬ Stages (Mark (univ : Set (Set Bool))) := by
  refine ⟨wholeProper false, ties (A := univ) rfl (mem_univ _) (mem_univ _) Bool.false_ne_true,
    fullRecord false, ⟨(), fun _ _ => rfl⟩, ?_, allSubsets _, disjointMarks⟩
  intro h
  have e : ({false} : Set Bool) = univ := h
  have bad : true ∈ ({false} : Set Bool) := e.symm ▸ mem_univ _
  exact Bool.false_ne_true (Eq.symm bad)

theorem extra (η : ℕ → ℕ → Bool) : record η ≠ onlyFull (ℕ → Bool) := by
  have listed : range η ∈ record η := ⟨0, fun j _ => mem_range_self j⟩
  have small := countable_range η
  intro h
  rw [h] at listed
  have all : range η = univ := listed
  rw [all] at small
  exact Arche.CountableBase.tooMany (countable_univ_iff.mp small)

theorem archive : Stages (Mark (onlyFull (ℕ → Bool))) ∧
    record (readPoint (onlyFull (ℕ → Bool))) = onlyFull (ℕ → Bool) ∧
    ∀ η : ℕ → ℕ → Bool, record η ≠ onlyFull (ℕ → Bool) :=
  ⟨fullStages (fun _ => false), fullRecord (fun _ => false), extra⟩

theorem firstFrames : peak 0 = 1 / 2 ∧ peak 1 = 1 / 3 := by norm_num [peak]

/-- Only the last part asks for a topology. -/
theorem construction (h : Proper F) : Stages (Mark F) ∧ record (readPoint F) = F ∧
    ∀ (_ : TopologicalSpace X) (x : X), reaches (record (readPoint F)) x ↔ reaches F x :=
  ⟨index h, recover h, fun _ => convergence h⟩

end Arche.FilterNet
