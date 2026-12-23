import Mathlib

namespace Arche.Lessons.Games.Hierarchy
open TopologicalSpace Set Function Ordinal Order MeasureTheory
open scoped Ordinal
abbrev N := ℕ → ℕ
abbrev O := Ordinal.{0}
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

inductive Stage : O → Set X → Prop
  | basic {S : Set X} : IsOpen S → Stage 1 S
  | join {a : O} (b : ℕ → O) (S : ℕ → Set X) (lo : ∀ i, 1 ≤ b i)
      (lt : ∀ i, b i < a) (prev : ∀ i, Stage (b i) (S i)ᶜ) : Stage a (⋃ i, S i)

variable {a b : O} {S : Set X}

lemma dual (h : Stage a Sᶜ) (ha : 1 ≤ a) (lt : a < b) : Stage b S := by
  simpa only [iUnion_const] using Stage.join (a := b) (fun _ => a) (fun _ => S) (fun _ => ha)
    (fun _ => lt) (fun _ => h)

open Metric in
lemma balls [PolishSpace X] (op : IsOpen S) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ ⋃ n, F n = S := by
  let := upgradeIsCompletelyMetrizable X
  rcases S.eq_empty_or_nonempty with e|ne
  · exact ⟨fun _ => ∅,fun _ => isClosed_empty,(iUnion_const _).trans e.symm⟩
  have := ne.to_subtype
  choose r pos sub using fun x : S =>
    nhds_basis_closedBall.mem_iff.mp (op.mem_nhds x.property)
  obtain ⟨f,cov⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
    (fun x : S => ball x.val (r x)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (pos _)⟩)
  exact ⟨fun n => closedBall (f n).val (r (f n)),fun _ => isClosed_closedBall,
    Subset.antisymm (iUnion_subset fun n => sub (f n))
      (cov.trans (iUnion_mono fun _ => ball_subset_closedBall))⟩

lemma raiseStage [PolishSpace X] (h : Stage a S) (lt : a < b) : Stage b S := by
  cases h with
  | basic op =>
    obtain ⟨F,cl,e⟩ := balls op
    rw [← e]
    exact .join (fun _ => 1) F (fun _ => le_rfl) (fun _ => lt)
      (fun i => .basic (cl i).isOpen_compl)
  | join c T lo l p => exact .join c T lo (fun i => (l i).trans lt) p

lemma inclusion [PolishSpace X] (ha : 1 ≤ a) (lt : a < b)
    (h : Stage a S ∨ Stage a Sᶜ) : Stage b S ∧ Stage b Sᶜ := by
  rcases h with h|h
  · exact ⟨raiseStage h lt,dual (by simpa) ha lt⟩
  exact ⟨dual h ha lt,raiseStage h lt⟩

lemma nextLt (h : a < ω₁) : a+1 < ω₁ := by
  rw [← succ_eq_add_one]
  exact (Cardinal.isSuccLimit_omega 1).succ_lt h

lemma borelStages [PolishSpace X] :
    MeasurableSet[borel X] S ↔ ∃ a : O, 1 ≤ a ∧ a < ω₁ ∧ Stage a S := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  constructor
  · intro hs
    have base : (1 : O) < ω₁ := one_lt_omega0.trans omega0_lt_omega_one
    refine MeasurableSpace.generateFrom_induction {U : Set X | IsOpen U}
      (fun T _ => ∃ a : O, 1 ≤ a ∧ a < ω₁ ∧ Stage a T)
      (fun _ op _ => ⟨1,le_rfl,base,.basic op⟩)
      ⟨1,le_rfl,base,.basic isOpen_empty⟩ ?_ ?_ S hs
    · rintro T _ ⟨a,lo,hi,h⟩
      exact ⟨a+1,lo.trans (lt_add_one a).le,nextLt hi,
        (inclusion lo (lt_add_one a) (.inl h)).2⟩
    intro T _ ih
    choose b lo hi p using ih
    let c := fun n => b n + 1
    let d := ⨆ n, c n + 1
    have l (n) : 1 ≤ c n := (lo n).trans (lt_add_one _).le
    have r (n) : c n < d := lt_iSup_add_one c n
    exact ⟨d,(l 0).trans (r 0).le,iSup_lt_omega_one (fun n => nextLt (nextLt (hi n))),
      .join c T l r (fun n => (inclusion (lo n) (lt_add_one _) (.inl (p n))).2)⟩
  rintro ⟨a,lo,hi,h⟩
  clear lo hi
  induction h with
  | basic op => exact op.measurableSet
  | join c T lo lt p ih => exact MeasurableSet.iUnion fun i => by simpa using (ih i).compl

lemma pull (h : Stage a S) {f : Y → X} (hf : Continuous f) : Stage a (f ⁻¹' S) := by
  induction h with
  | basic op => exact .basic (op.preimage hf)
  | join c T lo lt p ih =>
    rw [preimage_iUnion]
    exact .join c _ lo lt ih

lemma universalOpen (Z : Type*) [TopologicalSpace Z] [SecondCountableTopology Z] :
    ∃ U : Set (N × Z), IsOpen U ∧ ∀ T : Set Z, IsOpen T →
      ∃ y : N, ∀ x, (y,x) ∈ U ↔ x ∈ T := by
  classical
  obtain ⟨B,hb,_,base⟩ := exists_countable_basis Z
  let J := insert (∅ : Set Z) B
  have : Countable J := (hb.insert ∅).to_subtype
  have : Nonempty J := ⟨⟨∅,mem_insert _ _⟩⟩
  obtain ⟨v,hv⟩ := exists_surjective_nat J
  have op (i) : IsOpen (v i).val := by
    rcases (v i).property with e|e
    · rw [e]; exact isOpen_empty
    exact base.isOpen e
  let U : Set (N × Z) := {p | ∃ n, p.2 ∈ (v (p.1 n)).val}
  refine ⟨U,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro ⟨y,x⟩ ⟨n,h⟩
    have o : IsOpen {p : N × Z | p.1 n = y n} :=
      (isOpen_discrete ({y n} : Set ℕ)).preimage (show Continuous (fun p : N × Z => p.1 n) by fun_prop)
    apply Filter.mem_of_superset ((o.inter ((op (y n)).preimage continuous_snd)).mem_nhds
      (show (y,x) ∈ _ from ⟨rfl,h⟩))
    exact fun p hp => ⟨n,by rw [show p.1 n = y n from hp.1]; exact hp.2⟩
  intro T ht
  obtain ⟨k,hk⟩ := hv ⟨∅,mem_insert _ _⟩
  let y := fun n => if (v n).val ⊆ T then n else k
  refine ⟨y,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨n,h⟩
    by_cases sub : (v n).val ⊆ T
    · exact sub (by simpa [y,sub] using h)
    simp [y,sub,hk] at h
  intro hx
  obtain ⟨W,w,hw,s⟩ := base.isOpen_iff.mp ht x hx
  obtain ⟨i,hi⟩ := hv ⟨W,Or.inr w⟩
  exact ⟨i,by simpa [y,hi,s] using hw⟩

def addr (p : ℕ × ℕ) := 2^p.1 * (2*p.2+1) - 1
lemma addrBij : Bijective addr := by
  have no (a b k l : ℕ) (lt : a < b) (e : 2^a*(2*k+1) = 2^b*(2*l+1)) : False := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt
    rw [pow_add,pow_succ,mul_assoc,mul_assoc] at e
    have t := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a) e
    rw [mul_comm 2 (2^d * (2*l+1))] at t
    omega
  constructor
  · rintro ⟨a,k⟩ ⟨b,l⟩ e
    simp only [addr] at e
    have t : 2^a*(2*k+1) = 2^b*(2*l+1) := by
      have : 0 < 2^a*(2*k+1) := by positivity
      have : 0 < 2^b*(2*l+1) := by positivity
      omega
    rcases lt_trichotomy a b with h|rfl|h
    · exact (no a b k l h t).elim
    · have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a) t
      congr 1; omega
    exact (no b a l k h t.symm).elim
  intro n
  obtain ⟨k,m,⟨l,rfl⟩,e⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
  exact ⟨(k,l),by simp [addr,← e]⟩

def row (n : ℕ) (y : N) : N := fun k => y (addr (n,k))
lemma pack (z : ℕ → N) : ∃ y, ∀ n, row n y = z n := by
  let e := Equiv.ofBijective addr addrBij
  refine ⟨fun i => z (e.symm i).1 (e.symm i).2,fun n => funext fun k => ?_⟩
  change z (e.symm (e (n,k))).1 (e.symm (e (n,k))).2 = _
  simp

lemma coding : Continuous (fun y : N => fun n => row n y) ∧
    Bijective (fun y : N => fun n => row n y) := by
  refine ⟨by unfold row; fun_prop,?_,fun z => ?_⟩
  · intro y z h
    funext i
    obtain ⟨⟨n,k⟩,rfl⟩ := addrBij.2 i
    exact congrFun (congrFun h n) k
  obtain ⟨y,h⟩ := pack z
  exact ⟨y,funext h⟩

lemma allStage (ha : 1 ≤ a) : Stage a (univ : Set N) := by
  rcases ha.eq_or_lt with rfl|lt
  · exact .basic isOpen_univ
  exact raiseStage (.basic isOpen_univ) lt

lemma universal (a : O) (ha : 1 ≤ a) (hc : a < ω₁) :
    ∃ U : Set (N × N), Stage a U ∧ ∀ T : Set N, Stage a T →
      ∃ y : N, ∀ x, (y,x) ∈ U ↔ x ∈ T := by
  classical
  induction a using (wellFounded_lt (α := O)).induction with
  | h a ih =>
    rcases ha.eq_or_lt with rfl|ha
    · obtain ⟨U,op,names⟩ := universalOpen N
      refine ⟨U,.basic op,fun T h => ?_⟩
      cases h with
      | basic o => exact names T o
      | join c S l r => exact ((l 0).not_gt (r 0)).elim
    let J := Ico (1 : O) a
    have : Countable J := ((Cardinal.countable_Iio_of_lt_omega_one hc).mono
      (show J ⊆ Iio a from fun _ h => h.2)).to_subtype
    have : Nonempty J := ⟨⟨1,le_rfl,ha⟩⟩
    obtain ⟨v,hv⟩ := exists_surjective_nat (J × ℕ)
    let b := fun i => (v i).1.val
    have l (i) : 1 ≤ b i := (v i).1.property.1
    have r (i) : b i < a := (v i).1.property.2
    choose U stage names using fun i => ih (b i) (r i) (l i) ((r i).trans hc)
    let F := fun i (p : N × N) => (row i p.1,p.2)
    have cont (i) : Continuous (F i) :=
      (((continuous_apply i).comp coding.1).comp continuous_fst).prodMk continuous_snd
    let W := fun i => (F i ⁻¹' U i)ᶜ
    refine ⟨⋃ i, W i,.join b W l r (fun i => by
      unfold W; rw [compl_compl]; exact pull (stage i) (cont i)),?_⟩
    intro T ht
    cases ht with
    | basic => exact (lt_irrefl _ ha).elim
    | join c S lo lt prev =>
      choose slot hs using fun i => hv (⟨c i,lo i,lt i⟩,i)
      have inj : Injective slot := fun i j e => by
        have := congrArg Prod.snd ((hs i).symm.trans ((congrArg v e).trans (hs j)))
        exact this
      let A := Function.extend slot S (fun _ => ∅)
      have agree (i) : A (slot i) = S i := inj.extend_apply S _ i
      have pad (n) (hn : n ∉ range slot) : A n = ∅ := by
        simp [A,show ¬ ∃ i, slot i = n from hn]
      have ok (n) : Stage (b n) (A n)ᶜ := by
        by_cases h : n ∈ range slot
        · obtain ⟨i,rfl⟩ := h
          rw [agree,show b (slot i) = c i by simp [b,hs]]
          exact prev i
        rw [pad n h,compl_empty]
        exact allStage (l n)
      choose z hz using fun n => names n _ (ok n)
      obtain ⟨y,hy⟩ := pack z
      refine ⟨y,fun x => ?_⟩
      have eq (n) : (y,x) ∈ W n ↔ x ∈ A n := by
        change (row n y,x) ∉ U n ↔ _
        rw [hy,not_congr (hz n x)]
        simp
      simp only [mem_iUnion,eq]
      constructor
      · rintro ⟨n,h⟩
        by_cases hn : n ∈ range slot
        · obtain ⟨i,rfl⟩ := hn
          exact ⟨i,agree i ▸ h⟩
        simp [pad n hn] at h
      rintro ⟨i,h⟩
      exact ⟨slot i,by rwa [agree]⟩

lemma diagonal (ha : 1 ≤ a) (hc : a < ω₁) :
    ∃ D : Set N, Stage a Dᶜ ∧ ¬ Stage a D := by
  obtain ⟨U,h,names⟩ := universal a ha hc
  let D := (fun x : N => (x,x)) ⁻¹' Uᶜ
  refine ⟨D,?_,fun hd => ?_⟩
  · unfold D
    rw [preimage_compl,compl_compl]
    exact pull h (by fun_prop)
  obtain ⟨z,hz⟩ := names D hd
  exact iff_not_self (hz z)

/-- logic.games.hierarchy.proof -/
theorem cert (Z : Type*) [TopologicalSpace Z] [PolishSpace Z] :
    (∀ a b : O, 1 ≤ a → a < b → b < ω₁ → ∀ T : Set Z,
      Stage a T ∨ Stage a Tᶜ → Stage b T ∧ Stage b Tᶜ) ∧
    (∀ T : Set Z, MeasurableSet[borel Z] T ↔ ∃ a : O, 1 ≤ a ∧ a < ω₁ ∧ Stage a T) ∧
    (∀ a : O, 1 ≤ a → a < ω₁ → ∃ D : Set N, Stage a Dᶜ ∧ ¬ Stage a D) :=
  ⟨fun _ _ h l _ _ => inclusion h l,fun _ => borelStages,fun _ => diagonal⟩

end Arche.Lessons.Games.Hierarchy
