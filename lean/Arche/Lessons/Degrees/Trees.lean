import Arche.Lessons.Degrees.Shared2
import Arche.Lessons.Ramsey.Konig
import Arche.Lessons.Undecidable.Inseparable

/-! # Separating sets are the paths of a tree (logic.degrees.trees.proof) -/

noncomputable section
open Encodable Denumerable
open scoped Classical
namespace Arche.Lessons.Degrees.Trees
open Shared Shared2 Oracle Jump

/-- The beginning of length `n` of an infinite sequence. -/
def beg (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

/-- The set of the places with the entry `1`. -/
def places (x : ℕ → Bool) : Set ℕ := {n | x n = true}

/-- A tree contains with each finite sequence all its beginnings. -/
def IsTree (T : Set (List Bool)) : Prop := ∀ ⦃σ τ⦄, σ <+: τ → τ ∈ T → σ ∈ T

/-- All finite beginnings of a path are in the tree. -/
def IsPath (x : ℕ → Bool) (T : Set (List Bool)) : Prop := ∀ n, beg x n ∈ T

@[simp] lemma length_beg (x : ℕ → Bool) (n : ℕ) : (beg x n).length = n := by simp [beg]

lemma beg_getElem? {x : ℕ → Bool} {n i : ℕ} (h : i < n) : (beg x n)[i]? = some (x i) := by
  simp [beg, h]

lemma chi_places (x : ℕ → Bool) : chi (places x) = x := by
  funext n; cases h : x n <;> simp [chi, places, h]

lemma start_places (x : ℕ → Bool) : start (places x) = beg x := by
  funext n; rw [start, chi_places, beg]

/-! ### Every infinite tree has a path (Kőnig, comb.ramsey.konig) -/

lemma exists_path {T : Set (List Bool)} (hT : IsTree T) (hi : T.Infinite) : ∃ x, IsPath x T := by
  have : Infinite T := hi.to_subtype
  have hnil : [] ∈ T := let ⟨τ, hτ⟩ := hi.nonempty; hT τ.nil_prefix hτ
  let E (σ τ : T) : Prop := ∃ b, τ.1 = σ.1 ++ [b]
  have reach (σ : List Bool) : ∀ hσ : σ ∈ T, Relation.ReflTransGen E ⟨[], hnil⟩ ⟨σ, hσ⟩ := by
    induction σ using List.reverseRecOn with
    | nil => exact fun _ => .refl
    | append_singleton σ b ih =>
      exact fun hσ => (ih (hT (List.prefix_append _ _) hσ)).tail ⟨b, rfl⟩
  have fin (σ : T) : {τ | E σ τ}.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (Set.finite_range fun b => σ.1 ++ [b]).subset ?_
    rintro _ ⟨τ, ⟨b, hb⟩, rfl⟩
    exact ⟨b, hb.symm⟩
  obtain ⟨p, h0, hp⟩ := Ramsey.Konig.path E ⟨[], hnil⟩ (fun σ => reach σ.1 σ.2) fin
  refine ⟨fun n => (p (n + 1)).1.getD n false, fun n => ?_⟩
  suffices h : beg _ n = (p n).1 from h ▸ (p n).2
  induction n with
  | zero => simp [beg, h0]
  | succ n ih =>
    have hl : (p n).1.length = n := by rw [← ih]; simp
    obtain ⟨b, hb⟩ := hp n
    rw [beg, List.range_succ, List.map_append, ← beg, ih, hb]
    simp [hb, hl]

/-! ### Step 1: a tree without computable paths -/

/-- The sequences `σ` such that for each `e < |σ|`: if `φ_e(e)` stops within `|σ|` steps with the value
`0`, then `σ(e) = 1`, and if it stops within `|σ|` steps with the value `1`, then `σ(e) = 0`. -/
def separating : Set (List Bool) := {σ | ∀ e < σ.length,
  (Nat.Partrec.Code.evaln σ.length (ofNat Nat.Partrec.Code e) e = some 0 → σ[e]? = some true) ∧
  (Nat.Partrec.Code.evaln σ.length (ofNat Nat.Partrec.Code e) e = some 1 → σ[e]? = some false)}

lemma isTree_separating : IsTree separating := by
  rintro σ _ ⟨ρ, rfl⟩ hτ e he
  have hmono {y : ℕ} (h : Nat.Partrec.Code.evaln σ.length (ofNat Nat.Partrec.Code e) e = some y) :
      Nat.Partrec.Code.evaln (σ ++ ρ).length (ofNat Nat.Partrec.Code e) e = some y :=
    Nat.Partrec.Code.evaln_mono (by simp) h
  have := hτ e (by simp; omega)
  rw [List.getElem?_append_left he] at this
  exact ⟨fun h => this.1 (hmono h), fun h => this.2 (hmono h)⟩

lemma decidable_separating : ComputablePred (· ∈ separating) := by
  have hev : Primrec fun q : ℕ × List Bool =>
      Nat.Partrec.Code.evaln q.2.length (ofNat Nat.Partrec.Code q.1) q.1 :=
    Nat.Partrec.Code.primrec_evaln.comp (((Primrec.list_length.comp .snd).pair
      ((Primrec.ofNat _).comp .fst)).pair .fst)
  have hget : Primrec fun q : ℕ × List Bool => q.2[q.1]? := Primrec.list_getElem?.comp .snd .fst
  have hone (y : ℕ) (b : Bool) : PrimrecPred fun q : ℕ × List Bool =>
      ¬ Nat.Partrec.Code.evaln q.2.length (ofNat Nat.Partrec.Code q.1) q.1 = some y ∨
        q.2[q.1]? = some b :=
    (Primrec.eq.comp hev (.const _)).not.or (Primrec.eq.comp hget (.const _))
  have hR : PrimrecRel fun (e : ℕ) (σ : List Bool) =>
      (¬ Nat.Partrec.Code.evaln σ.length (ofNat Nat.Partrec.Code e) e = some 0 ∨
        σ[e]? = some true) ∧
      (¬ Nat.Partrec.Code.evaln σ.length (ofNat Nat.Partrec.Code e) e = some 1 ∨
        σ[e]? = some false) := (hone 0 true).and (hone 1 false)
  refine (hR.forall_mem_list.comp (Primrec.list_range.comp .list_length) .id).computablePred.of_eq
    fun σ => ?_
  simp only [List.mem_range, id, ← imp_iff_not_or]
  exact Iff.rfl

/-- It contains all beginnings of `χ_A`, where `A` is the set of the `e` with `φ_e(e) = 0`. -/
lemma infinite_separating : separating.Infinite := by
  have hmem (n : ℕ) : start {e | Undecidable.Inseparable.hits 0 e} n ∈ separating := by
    intro e he
    rw [length_start] at he ⊢
    rw [start_getElem? he, Option.some_inj, Option.some_inj]
    refine ⟨fun h => chi_iff.2 (Nat.Partrec.Code.evaln_sound h), fun h => ?_⟩
    have h1 : 1 ∈ Undecidable.Universal.φ e e := Nat.Partrec.Code.evaln_sound h
    simp only [chi, decide_eq_false_iff_not]
    exact fun h0 => Nat.zero_ne_one (Part.mem_unique h0 h1)
  exact Set.infinite_of_injective_forall_mem (fun m n h => by simpa using congrArg List.length h) hmem

/-- If `P` is a path, the set `C` of the places with the entry `1` contains `A` and is disjoint from
`B`. So it is not decidable. -/
lemma not_computable_path {x : ℕ → Bool} (hx : IsPath x separating) : ¬ Computable x := by
  intro hc
  refine Undecidable.Inseparable.inseparable.2.2.2 ⟨places x,
    Computable.computablePred (hc.of_eq fun n => by cases h : x n <;> simp [places, h]), fun e he => ?_,
    Set.disjoint_left.2 fun e he hC => ?_⟩
  all_goals
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 he
    have hlt : e < max k (e + 1) := by omega
    have := hx (max k (e + 1)) e (by simp)
    rw [length_beg, beg_getElem? hlt] at this
    have hk' := Nat.Partrec.Code.evaln_mono (le_max_left k (e + 1)) hk
  · exact Option.some.inj (this.1 hk')
  · have h0 := Option.some.inj (this.2 hk')
    rw [show x e = true from hC] at h0
    exact absurd h0 (by simp)

/-! ### Step 2: one question about the jump -/

/-- The set `U` for several programs `i` one after the other: the `σ ∈ T` for which `φ_i^σ(i)` is not
defined for all `i` in the list `F`. This list serves as the program for the tree. -/
def thin (T : Set (List Bool)) (F : List ℕ) : Set (List Bool) :=
  {σ | σ ∈ T ∧ ∀ i ∈ F, phiFin i σ i = none}

/-- There is a length for which the tree has no sequence. -/
def Short (S : Set (List Bool)) : Prop := ∃ n, ∀ σ ∈ S, σ.length ≠ n

section tree
variable {T : Set (List Bool)} (hT : IsTree T)
include hT

lemma isTree_thin (F : List ℕ) : IsTree (thin T F) := fun σ τ h hτ =>
  ⟨hT h hτ.1, fun i hi => Option.eq_none_iff_forall_ne_some.2 fun y hy => by
    have := phiFin_mono h hy
    rw [hτ.2 i hi] at this
    simp at this⟩

/-- A tree is finite if and only if there is such a length. -/
lemma infinite_iff : T.Infinite ↔ ¬ Short T := by
  constructor
  · rintro hi ⟨n, hn⟩
    refine hi ((List.finite_length_lt Bool n).subset fun σ hσ => ?_)
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_lt] at hlt
    exact hn _ (hT (List.take_prefix n σ) hσ) (by simpa using hlt)
  · intro h hf
    obtain ⟨m, hm⟩ := (hf.image List.length).bddAbove
    refine h ⟨m + 1, fun σ hσ hl => ?_⟩
    have := hm ⟨σ, hσ, rfl⟩
    omega

omit hT in
/-- If `U` is infinite, then `φ_e^P(e)` is not defined for every path `P` of `U`. -/
lemma not_dom_of_path {F : List ℕ} {e : ℕ} {x : ℕ → Bool} (hx : IsPath x (thin T (e :: F))) :
    e ∉ jump (places x) := by
  intro hd
  obtain ⟨n, hn⟩ := dom_phi_iff.1 hd
  rw [start_places, (hx n).2 e (by simp)] at hn
  simp at hn

omit hT in
/-- If `U` is finite, then `φ_e^P(e)` is defined for every path `P` of the tree. -/
lemma dom_of_path {F : List ℕ} {e : ℕ} {x : ℕ → Bool} (hx : IsPath x (thin T F))
    (hs : Short (thin T (e :: F))) : e ∈ jump (places x) := by
  obtain ⟨n, hn⟩ := hs
  refine dom_phi_iff.2 ⟨n, ?_⟩
  rw [start_places]
  by_contra hno
  refine hn (beg x n) ⟨(hx n).1, fun i hi => ?_⟩ (by simp)
  rcases List.mem_cons.1 hi with rfl | hi
  · simpa using hno
  · exact (hx n).2 i hi

omit hT in
lemma decidable_thin (hd : ComputablePred (· ∈ T)) :
    ComputablePred fun q : List ℕ × List Bool => q.2 ∈ thin T q.1 := by
  have hR : PrimrecRel fun (i : ℕ) (σ : List Bool) => phiFin i σ i = none :=
    Primrec.eq.comp (primrec_phiFin.comp (Primrec.fst.pair (.pair .snd .fst))) (.const _)
  exact (decidable_comp hd .snd).and
    (hR.forall_mem_list.comp .fst .snd).computablePred

omit hT in
/-- Whether `U` is finite can be decided with `∅'`: this is a question on a listable set. -/
lemma computableIn_short (hd : ComputablePred (· ∈ T)) :
    ComputableIn {(jump ∅).oracle} fun F => decide (Short (thin T F)) := by
  have h1 : Primrec fun q : (ℕ × ℕ) × ℕ => (ofNat (List ℕ) q.1.1, (words q.1.2).getD q.2 []) :=
    ((Primrec.ofNat _).comp (Primrec.fst.comp .fst)).pair ((Primrec.list_getD []).comp
      (primrec_words.comp (Primrec.snd.comp .fst)) .snd)
  have h2 : Primrec fun q : ℕ × ℕ => (q, (words q.2).length) :=
    Primrec.id.pair (Primrec.list_length.comp (primrec_words.comp .snd))
  have h3 : ComputablePred fun q : ℕ × ℕ =>
      ¬ ∃ j < (words q.2).length, (words q.2).getD j [] ∈ thin T (ofNat (List ℕ) q.1) :=
    (decidable_comp (ComputablePred.exists_lt
      (p := fun q j => (words q.2).getD j [] ∈ thin T (ofNat (List ℕ) q.1))
      (decidable_comp (decidable_thin hd) h1.to_comp)) h2.to_comp).not
  have hl := red_jump_of_listable (listable_exists (A := ∅) h3.decide.computableIn)
  refine RecursiveIn.of_eq ((red_iff_computableIn.1 hl).comp Primrec.encode.computableIn) fun F => ?_
  refine congrArg Part.some (decide_eq_decide.2 (exists_congr fun n => ?_))
  simp only [ofNat_encode]
  constructor
  · intro h σ hσ hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_words.2 hn)
    exact h ⟨j, hj, by rwa [List.getD_eq_getElem _ _ hj]⟩
  · rintro h ⟨j, hj, hm⟩
    rw [List.getD_eq_getElem _ _ hj] at hm
    exact h _ hm (mem_words.1 (List.getElem_mem hj))

/-! ### Step 3: a path with a simple jump -/

/-- `T₀ = T`. Given `T_e`, let `T_{e+1} = U` if `U` is infinite and `T_{e+1} = T_e` otherwise. Here
`T_e` is `thin T (prog T e)`. -/
def prog (T : Set (List Bool)) (e : ℕ) : List ℕ :=
  e.rec [] fun e F => if Short (thin T (e :: F)) then F else e :: F

omit hT in
lemma prog_succ (e : ℕ) : prog T (e + 1) =
    if Short (thin T (e :: prog T e)) then prog T e else e :: prog T e := rfl

omit hT in
/-- With `∅'` one can carry out all steps one after the other. -/
lemma computableIn_prog (hd : ComputablePred (· ∈ T)) :
    ComputableIn {(jump ∅).oracle} (prog T) := by
  have hc : Primrec fun q : ℕ × List ℕ => q.1 :: q.2 := Primrec.list_cons.comp .fst .snd
  have hif : Primrec fun q : Bool × ℕ × List ℕ => if q.1 = true then q.2.2 else q.2.1 :: q.2.2 :=
    Primrec.ite (Primrec.eq.comp .fst (.const true)) (Primrec.snd.comp .snd) (hc.comp .snd)
  have h : ComputableIn {(jump ∅).oracle} fun q : ℕ × List ℕ =>
      if Short (thin T (q.1 :: q.2)) then q.2 else q.1 :: q.2 :=
    RecursiveIn.of_eq (hif.computableIn.comp
      (((computableIn_short hd).comp hc.computableIn).pair .id)) fun q => by
        simp only [decide_eq_true_eq, id]
  have h' : ComputableIn₂ {(jump ∅).oracle} fun (_ : ℕ) (q : ℕ × List ℕ) =>
      if Short (thin T (q.1 :: q.2)) then q.2 else q.1 :: q.2 := h.comp .snd
  exact ComputableIn.nat_rec .id (.const []) h'

lemma infinite_prog (hi : T.Infinite) (e : ℕ) : (thin T (prog T e)).Infinite := by
  induction e with
  | zero => simpa [prog, thin] using hi
  | succ e ih =>
    rw [prog_succ]
    split_ifs with h
    · exact ih
    · exact (infinite_iff (isTree_thin hT _)).2 h

omit hT in
lemma prog_mono {d e : ℕ} (h : d ≤ e) : thin T (prog T e) ⊆ thin T (prog T d) := by
  induction h with
  | refl => exact subset_rfl
  | @step e _ ih =>
    refine subset_trans (fun σ hσ => ?_) ih
    change σ ∈ thin T (prog T (e + 1)) at hσ
    rw [prog_succ] at hσ
    split_ifs at hσ
    · exact hσ
    · exact ⟨hσ.1, fun i hi => hσ.2 i (List.mem_cons_of_mem _ hi)⟩

/-- For each length there is a sequence of this length that lies in all `T_e`, since there are only
finitely many of one length. So the intersection of all `T_e` has a path. -/
lemma exists_path_all (hi : T.Infinite) : ∃ x, ∀ e, IsPath x (thin T (prog T e)) := by
  have htree : IsTree (⋂ e, thin T (prog T e)) := fun σ τ h hτ =>
    Set.mem_iInter.2 fun e => isTree_thin hT _ h (Set.mem_iInter.1 hτ e)
  have hinf : (⋂ e, thin T (prog T e)).Infinite := by
    refine (infinite_iff htree).2 ?_
    rintro ⟨n, hn⟩
    have hout (σ : List Bool) (hσ : σ.length = n) : ∃ e, σ ∉ thin T (prog T e) := by
      by_contra! hall
      exact hn σ (Set.mem_iInter.2 hall) hσ
    choose! f hf using hout
    obtain ⟨m, hm⟩ := ((List.finite_length_eq Bool n).image f).bddAbove
    refine (infinite_iff (isTree_thin hT _)).1 (infinite_prog hT hi m) ⟨n, fun σ hσ hl => ?_⟩
    exact hf σ hl (prog_mono (hm ⟨σ, hl, rfl⟩) hσ)
  obtain ⟨x, hx⟩ := exists_path htree hinf
  exact ⟨x, fun e n => Set.mem_iInter.1 (hx n) e⟩

/-- `e ∈ P'` if and only if in the step `e` the tree `U` was finite. So `P' ≤_T ∅'`. -/
theorem exists_low_path (hd : ComputablePred (· ∈ T)) (hi : T.Infinite) :
    ∃ x, IsPath x T ∧ jump (places x) ≤ₜ jump ∅ := by
  obtain ⟨x, hx⟩ := exists_path_all hT hi
  have hiff (e : ℕ) : e ∈ jump (places x) ↔ Short (thin T (e :: prog T e)) := by
    refine ⟨fun he => ?_, dom_of_path (hx e)⟩
    by_contra hs
    have := hx (e + 1)
    rw [prog_succ, ite_eq_right hs] at this
    exact not_dom_of_path this he
  refine ⟨x, fun n => (hx 0 n).1, red_iff_computableIn.2 ?_⟩
  have hc : ComputableIn {(jump ∅).oracle} fun e => e :: prog T e :=
    Primrec.list_cons.computableIn.comp (ComputableIn.id.pair (computableIn_prog hd))
  refine RecursiveIn.of_eq ((computableIn_short hd).comp hc) fun e => congrArg Part.some ?_
  exact decide_eq_decide.2 (hiff e).symm

end tree

/-- logic.degrees.trees.proof. Every infinite tree has a path. (a) There is a decidable infinite tree
without a computable path. (b) Every decidable infinite tree has a path `P` with `P' ≤_T ∅'`, where `P`
is read as the set of the places with the entry `1`. -/
theorem trees : (∀ T, IsTree T → T.Infinite → ∃ x, IsPath x T) ∧
    (∃ T, IsTree T ∧ ComputablePred (· ∈ T) ∧ T.Infinite ∧ ∀ x, IsPath x T → ¬ Computable x) ∧
    ∀ T, IsTree T → ComputablePred (· ∈ T) → T.Infinite →
      ∃ x, IsPath x T ∧ jump (places x) ≤ₜ jump ∅ :=
  ⟨fun _ => exists_path, ⟨separating, isTree_separating, decidable_separating, infinite_separating,
    fun _ => not_computable_path⟩, fun _ => exists_low_path⟩

end Arche.Lessons.Degrees.Trees
