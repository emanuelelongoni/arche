import Arche.Lessons.Astra.LogicSymmetricChoice1.Semantic

noncomputable section
namespace Arche.Lessons.Astra.LogicSymmetricChoice1.Realization
open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory ForcingTheorem Counting Extension CohenOrder
open Arche.Lessons.ModelsOfSetTheory.Cardinals hiding nm
open Arche.Lessons.Astra.LogicSymmetricChoice1.Shared
open Graphs Action Support Hereditary Collection Filters Semantic

universe u v w
variable {M : ZFSet.{u}} [Fact M.IsTransitive] [M ⊨ Theory.zf] {α β : Type*}
variable {J H : Type} [Group H] {B : System M J H} {a b c p q : M} {g h : H} {G : ZFSet.{u}}


open Classical in
def safe (B : System M J H) (a : M) := if HS B a then a else chk B.P zero

lemma safe_eq (h : HS B a) : safe B a = a := by simp [safe,h]
lemma safe_hs (B : System M J H) (a : M) : HS B (safe B a) := by
  by_cases h : HS B a
  · rwa [safe_eq h]
  · simpa only [safe,ite_eq_right h] using checked B zero

lemma df_safe (B : System M J H) {f : (α → M) → M} (h : DfbF Set.univ f) :
    DfbF Set.univ fun v => safe B (f v) := by
  have d : Dfb Set.univ fun v : Fin 2 → M => safe B (v 0) = v 1 := by
    refine Dfb.congr (p := fun v => (HS B (v 0) ∧ v 0 = v 1) ∨
      (¬ HS B (v 0) ∧ chk B.P zero = v 1)) ?_ ?_
    · dfb [dfHS B ?_,DfbF.const (Set.mem_univ _)]
    · intro v; by_cases y : HS B (v 0) <;> simp [safe,y]
  apply DfbF.of_graph
  exact Dfb.comp₂ (p := fun x y => safe B x = y) d
    (DfbF.of_graph (Set.Definable.preimage_comp (fun i : Option α => i.map some) h)) (.proj _)

def ev (B : System M J H) (G : ZFSet.{u}) (a : M) : N B G :=
  ⟨_,(safe_hs B a).atG G⟩

lemma ev_val (h : HS B a) (G : ZFSet.{u}) : (ev B G a).1 = val G a.1 := by
  change val _ (safe B a).1 = _
  rw [safe_eq h]

lemma representative {x : N B G} : ∃ a : M, HS B a ∧ ev B G a = x := by
  obtain ⟨a,u,r⟩ := inN.mp x.2
  exact ⟨a,u,Subtype.ext ((ev_val u _).trans r)⟩

variable {n : ℕ}

def Meaning (B : System M J H) (φ : Language.set.BoundedFormula α n) (v : α → M)
    (xs : Fin n → M) (G : ZFSet.{u}) := φ.Realize (fun i => ev B G (v i)) (fun i => ev B G (xs i))

def term (v : α → M) (xs : Fin n → M) (t : Language.set.Term (α ⊕ Fin n)) :=
  tv (Sum.elim v xs) t

lemma eval_term (v : α → M) (xs : Fin n → M) (t : Language.set.Term (α ⊕ Fin n)) :
    t.realize (Sum.elim (fun i => ev B G (v i)) (fun i => ev B G (xs i))) =
      ev B G (term v xs t) := by
  rcases t with (i | i) | F
  exacts [rfl,rfl,nomatch F]

lemma eq_meaning (s t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    Meaning B (.equal s t) v xs =
      fun G => val G (safe B (term v xs s)).1 = val G (safe B (term v xs t)).1 := by
  funext G
  simp only [Meaning,BoundedFormula.Realize,eval_term,Subtype.ext_iff]
  rfl

lemma mem_meaning (ts : Fin 2 → Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    Meaning B (.rel .mem ts) v xs = fun G =>
      val G (safe B (term v xs (ts 0))).1 ∈ val G (safe B (term v xs (ts 1))).1 := by
  funext G
  change (((ts 0).realize (Sum.elim (fun i => ev B G (v i)) (fun i => ev B G (xs i)))).1 ∈
    ((ts 1).realize (Sum.elim (fun i => ev B G (v i)) (fun i => ev B G (xs i)))).1) = _
  rw [eval_term,eval_term]; rfl

lemma all_meaning (φ : Language.set.BoundedFormula α (n+1)) (v : α → M) (xs : Fin n → M) :
    Meaning B φ.all v xs = fun G => ∀ x : M, Meaning B φ v (Fin.snoc xs x) G := by
  funext G
  apply propext
  simp only [Meaning,BoundedFormula.Realize]
  have e (x : M) : (fun i => ev B G (Fin.snoc (α := fun _ => ↥M) xs x i)) =
      Fin.snoc (α := fun _ => ↥(N B G)) (fun i => ev B G (xs i)) (ev B G x) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [e]
  refine ⟨fun h x => h _,fun h x => ?_⟩
  obtain ⟨a,_,rfl⟩ := representative (x := x)
  exact h a

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma dfFinSnoc {γ : Type*} {X : Fin n → (γ → M) → M}
    (hX : ∀ i, DfbF Set.univ (X i)) {a : (γ → M) → M} (ha : DfbF Set.univ a) (i : Fin (n+1)) :
    DfbF Set.univ fun v => Fin.snoc (α := fun _ => ↥M) (fun i => X i v) (a v) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact ha
  · simp only [Fin.snoc_castSucc]; exact hX _

lemma regular (B : System M J H) (φ : Language.set.BoundedFormula α n) :
    (∀ v xs, Local B (Meaning B φ v xs)) ∧
    ∀ {γ : Type} (V : α → (γ → M) → M) (X : Fin n → (γ → M) → M) (p : (γ → M) → M),
      (∀ i, DfbF Set.univ (V i)) → (∀ i, DfbF Set.univ (X i)) → DfbF Set.univ p →
      Dfb Set.univ fun w => Sat B (p w) (Meaning B φ (fun i => V i w) (fun i => X i w)) := by
  have ht {n : ℕ} {γ : Type} {V : α → (γ → M) → M} {X : Fin n → (γ → M) → M}
      (hV : ∀ i, DfbF Set.univ (V i)) (hX : ∀ i, DfbF Set.univ (X i))
      (s : Language.set.Term (α ⊕ Fin n)) :
      DfbF Set.univ fun w => safe B (term (fun i => V i w) (fun i => X i w) s) := by
    apply df_safe
    rcases s with (i | i) | F
    exacts [hV i,hX i,nomatch F]
  induction φ with
  | falsum =>
    refine ⟨fun _ _ _ _ h => False.elim h,?_⟩
    intro γ V X p _ _ d
    exact Dfb.congr (Dfb.not (Dfb.mem d (DfbF.const (Set.mem_univ _)))) fun _ => sat_false
  | equal s t =>
    constructor
    · intro v xs
      rw [eq_meaning]
      exact local_eq (safe_hs _ _).name (safe_hs _ _).name
    · intro γ V X p hV hX hp
      refine Dfb.congr (dfb_EqF (P := B.P) (le := B.L) (Set.mem_univ _) (Set.mem_univ _)
        (ht hV hX s) (ht hV hX t) hp) fun w => ?_
      rw [eq_meaning]
      exact sat_eq (safe_hs _ _).name (safe_hs _ _).name
  | rel R ts =>
    cases R
    constructor
    · intro v xs
      rw [mem_meaning]
      exact local_mem (safe_hs _ _).name (safe_hs _ _).name
    · intro γ V X p hV hX hp
      refine Dfb.congr (dfb_MemF (P := B.P) (le := B.L) (Set.mem_univ _) (Set.mem_univ _)
        (ht hV hX (ts 0)) (ht hV hX (ts 1)) hp) fun w => ?_
      rw [mem_meaning]
      exact sat_mem (safe_hs _ _).name (safe_hs _ _).name
  | imp φ ψ i j =>
    constructor
    · intro v xs
      exact local_imp (i.1 v xs) (j.1 v xs) (i.2 (fun a _ => v a) (fun a _ => xs a) _
        (fun _ => .const (Set.mem_univ _)) (fun _ => .const (Set.mem_univ _)) (.proj 0))
    · intro γ V X p hV hX hp
      refine Dfb.congr (p := fun w => ∀ q : M, Le B.P B.L q (p w) →
        Sat B q (Meaning B φ (fun i => V i w) (fun i => X i w)) →
        Sat B q (Meaning B ψ (fun i => V i w) (fun i => X i w))) ?_ (fun _ => sat_imp (i.1 _ _))
      refine .all (.imp (dfb_Le (Set.mem_univ _) (Set.mem_univ _) (.proj _) (weaken hp)) (.imp ?_ ?_))
      · exact i.2 _ _ _ (fun a => weaken (hV a)) (fun a => weaken (hX a)) (.proj _)
      · exact j.2 _ _ _ (fun a => weaken (hV a)) (fun a => weaken (hX a)) (.proj _)
  | @all n φ i =>
    constructor
    · intro v xs
      rw [all_meaning]
      refine local_all (fun x => i.1 _ _) ?_
      exact i.2 (fun a _ => v a) (fun a w => Fin.snoc (α := fun _ => ↥M) xs (w 1) a)
        (fun w => w 0) (fun _ => .const (Set.mem_univ _))
        (dfFinSnoc (X := fun a _ => xs a) (fun _ => .const (Set.mem_univ _)) (.proj 1)) (.proj 0)
    · intro γ V X p hV hX hp
      refine Dfb.congr (p := fun w => ∀ x : M, Sat B (p w)
        (Meaning B φ (fun i => V i w) (Fin.snoc (fun i => X i w) x))) ?_ ?_
      · apply Dfb.all
        exact i.2 _ (fun a w => Fin.snoc (α := fun _ => ↥M)
          (fun i => X i (fun j => w (.inl j))) (w (.inr ())) a) _
          (fun a => weaken (hV a))
          (dfFinSnoc (γ := γ ⊕ Unit) (X := fun a w => X a (fun j => w (.inl j)))
            (fun a => weaken (hX a)) (.proj _)) (weaken hp)
      · intro w; rw [all_meaning]; exact sat_all

def Forced (B : System M J H) (φ : Language.set.Formula α) (v : α → M) (p : M) :=
  Sat B p fun G => φ.Realize (fun i => ev B G (v i))

lemma force_iff (φ : Language.set.Formula α) (v : α → M) :
    Forced B φ v p ↔ Sat B p (Meaning B φ v Fin.elim0) := by
  unfold Forced Meaning Formula.Realize
  apply iff_of_eq; apply congrArg (Sat B p); funext G
  rw [Subsingleton.elim (fun i : Fin 0 => ev B G (Fin.elim0 i)) (default : Fin 0 → N B G)]

lemma dfForced (B : System M J H) (φ : Language.set.Formula α) {γ : Type}
    (V : α → (γ → M) → M) (hV : ∀ i, DfbF Set.univ (V i))
    {p : (γ → M) → M} (hp : DfbF Set.univ p) :
    Dfb Set.univ fun w => Forced B φ (fun i => V i w) (p w) := by
  refine Dfb.congr ((regular B φ).2 V (fun i _ => i.elim0) p hV (fun i => i.elim0) hp) fun w => ?_
  exact force_iff φ _

lemma local_force (B : System M J H) (φ : Language.set.Formula α) (v : α → M) :
    Local B fun G => φ.Realize (fun i => ev B G (v i)) := by
  intro G hG h
  obtain ⟨p,m,u⟩ := (regular B φ).1 v Fin.elim0 G hG (by
    unfold Meaning; rw [Subsingleton.elim (fun i => ev B G (Fin.elim0 i)) (default : Fin 0 → N B G)]
    exact h)
  exact ⟨p,m,(force_iff φ v).mpr u⟩

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma congr_realize (φ : Language.set.Formula α) {D E : ZFSet.{u}} (w : D = E)
    {f : α → D} {t : α → E} (h : ∀ i, (f i).1 = (t i).1) : φ.Realize f ↔ φ.Realize t := by
  subst E
  rw [show f = t from funext fun i => Subtype.ext (h i)]

lemma move_force (φ : Language.set.Formula α) {v : α → M}
    (d : ∀ i, HS B (v i)) (m : p.1 ∈ B.P.1) (u : Forced B φ v p) (g : H) :
    Forced B φ (fun i => ren B g (v i)) (B.cp g p) := by
  intro G hG r
  apply (congr_realize φ (sameN B g G) (f := fun i => ev B (pull B g G) (v i)) ?_).mp
  · exact u _ (pulled hG g) (mem_pull.mpr ⟨m,r⟩)
  · intro i
    rw [ev_val (d i),ev_val ((d i).rename g),val_pull g (d i).name]

end Arche.Lessons.Astra.LogicSymmetricChoice1.Realization
