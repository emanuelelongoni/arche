import Arche.Lessons.TypesAndTruth.DependentTypes
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Regular

/-!
# The model of dependent types in sets

`logic.lambda.set-model.proof`. The values are the sets of `ZFSet`, Mathlib's model of ZFC. The
interpretation is defined for each expression, whether it has a type or not, as in step 1.
-/

namespace Arche.Lessons.TypesAndTruth.SetModel
open DependentTypes DependentTypes.Tm DependentTypes.Judg Cardinal Ordinal
open scoped ZFSet

universe v

/-! ### The operations on sets -/

/-- The function `x ↦ b(x)` on the set `A`, as a set of pairs -/
noncomputable def graph (A : ZFSet.{v}) (b : ZFSet → ZFSet) : ZFSet.{v} :=
  ZFSet.range fun x : {x // x ∈ A} => ZFSet.pair x (b x)

lemma mem_graph {A : ZFSet.{v}} {b : ZFSet → ZFSet} {z : ZFSet} :
    z ∈ graph A b ↔ ∃ x ∈ A, ZFSet.pair x (b x) = z := by simp [graph]

lemma graph_congr {A : ZFSet.{v}} {b c : ZFSet → ZFSet} (h : ∀ x ∈ A, b x = c x) :
    graph A b = graph A c := by
  ext z; rw [mem_graph, mem_graph]
  exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]

open Classical in
/-- The value of the function `f` at `a`; it is `∅` if `f` has not exactly one value there. -/
noncomputable def app (f a : ZFSet.{v}) : ZFSet.{v} :=
  if h : ∃! y, ZFSet.pair a y ∈ f then h.choose else ∅

lemma app_graph {A : ZFSet.{v}} {b : ZFSet → ZFSet} {a : ZFSet} (ha : a ∈ A) :
    app (graph A b) a = b a := by
  have key : ∀ y, ZFSet.pair a y ∈ graph A b ↔ y = b a := by
    intro y; rw [mem_graph]
    constructor
    · rintro ⟨x, _, h⟩; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h; rfl
    · rintro rfl; exact ⟨a, ha, rfl⟩
  have h : ∃! y, ZFSet.pair a y ∈ graph A b := ⟨b a, (key _).2 rfl, fun y hy => (key y).1 hy⟩
  rw [app, dite_eq_left h]
  exact (key _).1 h.choose_spec.1

/-- The set of all functions `f` on `A` with `f(x) ∈ B(x)` for all `x ∈ A` -/
noncomputable def piSet (A : ZFSet.{v}) (B : ZFSet → ZFSet) : ZFSet.{v} :=
  ZFSet.sep (fun f => ∀ x ∈ A, ∃! y, ZFSet.pair x y ∈ f)
    (ZFSet.powerset (ZFSet.range fun p : Σ x : {x // x ∈ A}, {y // y ∈ B x} =>
      ZFSet.pair p.1 p.2))

lemma mem_piSet {A : ZFSet.{v}} {B : ZFSet → ZFSet} {f : ZFSet} :
    f ∈ piSet A B ↔ ∃ g : ZFSet → ZFSet, (∀ x ∈ A, g x ∈ B x) ∧ f = graph A g := by
  rw [piSet, ZFSet.mem_sep, ZFSet.mem_powerset]
  constructor
  · rintro ⟨h, k⟩
    have mem : ∀ z ∈ f, ∃ x ∈ A, ∃ y ∈ B x, ZFSet.pair x y = z := fun z hz => by
      simpa using h hz
    refine ⟨app f, fun x hx => ?_, ?_⟩
    · rw [app, dite_eq_left (k x hx)]
      obtain ⟨x', _, y, hy, e⟩ := mem _ (k x hx).choose_spec.1
      obtain ⟨rfl, e⟩ := ZFSet.pair_inj.1 e
      rw [← e]; exact hy
    · ext z; rw [mem_graph]
      constructor
      · intro hz
        obtain ⟨x, hx, y, hy, rfl⟩ := mem z hz
        refine ⟨x, hx, ?_⟩
        rw [app, dite_eq_left (k x hx), ← (k x hx).choose_spec.2 y hz]
      · rintro ⟨x, hx, rfl⟩
        rw [app, dite_eq_left (k x hx)]; exact (k x hx).choose_spec.1
  · rintro ⟨g, hg, rfl⟩
    constructor
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_graph.1 hz
      exact ZFSet.mem_range.2 ⟨⟨⟨x, hx⟩, ⟨g x, hg x hx⟩⟩, rfl⟩
    · intro x hx
      refine ⟨g x, mem_graph.2 ⟨x, hx, rfl⟩, fun y hy => ?_⟩
      obtain ⟨x', _, e⟩ := mem_graph.1 hy
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e; rfl

lemma app_mem {A f a : ZFSet.{v}} {B : ZFSet → ZFSet} (hf : f ∈ piSet A B) (ha : a ∈ A) :
    app f a ∈ B a := by
  obtain ⟨g, hg, rfl⟩ := mem_piSet.1 hf
  rw [app_graph ha]; exact hg a ha

lemma piSet_congr {A : ZFSet.{v}} {B C : ZFSet → ZFSet} (h : ∀ x ∈ A, B x = C x) :
    piSet A B = piSet A C := by
  ext f; rw [mem_piSet, mem_piSet]
  exact exists_congr fun g => and_congr_left fun _ => forall₂_congr fun x hx => by rw [h x hx]

/-- The set of all pairs `(x, y)` with `x ∈ A` and `y ∈ B(x)` -/
noncomputable def sigSet (A : ZFSet.{v}) (B : ZFSet → ZFSet) : ZFSet.{v} :=
  ZFSet.range fun p : Σ x : {x // x ∈ A}, {y // y ∈ B x} => ZFSet.pair p.1 p.2

lemma mem_sigSet {A : ZFSet.{v}} {B : ZFSet → ZFSet} {z : ZFSet} :
    z ∈ sigSet A B ↔ ∃ x ∈ A, ∃ y ∈ B x, ZFSet.pair x y = z := by simp [sigSet]

lemma sigSet_congr {A : ZFSet.{v}} {B C : ZFSet → ZFSet} (h : ∀ x ∈ A, B x = C x) :
    sigSet A B = sigSet A C := by
  ext z; rw [mem_sigSet, mem_sigSet]
  exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]

open Classical in
/-- The first member of a pair -/
noncomputable def fstS (p : ZFSet.{v}) : ZFSet.{v} :=
  if h : ∃ x y, p = ZFSet.pair x y then h.choose else ∅
open Classical in
/-- The second member of a pair -/
noncomputable def sndS (p : ZFSet.{v}) : ZFSet.{v} :=
  if h : ∃ y x, p = ZFSet.pair x y then h.choose else ∅

lemma fstS_pair (x y : ZFSet.{v}) : fstS (ZFSet.pair x y) = x := by
  have h : ∃ x' y', ZFSet.pair x y = ZFSet.pair x' y' := ⟨x, y, rfl⟩
  rw [fstS, dite_eq_left h]
  obtain ⟨y', e⟩ := h.choose_spec
  exact (ZFSet.pair_inj.1 e).1.symm
lemma sndS_pair (x y : ZFSet.{v}) : sndS (ZFSet.pair x y) = y := by
  have h : ∃ y' x', ZFSet.pair x y = ZFSet.pair x' y' := ⟨y, x, rfl⟩
  rw [sndS, dite_eq_left h]
  obtain ⟨y', e⟩ := h.choose_spec
  exact (ZFSet.pair_inj.1 e).2.symm

open Classical in
/-- The set for an equation: `{∅}` if both sides are the same, otherwise `∅` -/
noncomputable def eqSet (a b : ZFSet.{v}) : ZFSet.{v} := if a = b then {∅} else ∅

lemma mem_eqSet {a b q : ZFSet.{v}} : q ∈ eqSet a b ↔ a = b ∧ q = ∅ := by
  by_cases h : a = b <;> simp [eqSet, h]

/-- The natural number `n` as a set -/
noncomputable def num : ℕ → ZFSet.{v}
  | 0 => ∅
  | n + 1 => insert (num n) (num n)

lemma num_mem {m n : ℕ} (h : m < n) : num.{v} m ∈ num n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [num, ZFSet.mem_insert_iff]
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h
    · exact .inl rfl
    · exact .inr (ih h)

lemma num_injective : Function.Injective num.{v} := by
  intro m n h
  rcases lt_trichotomy m n with k | k | k
  · exact absurd (h ▸ num_mem k) (ZFSet.mem_irrefl _)
  · exact k
  · exact absurd (h ▸ num_mem k) (ZFSet.mem_irrefl _)

/-- The set of the natural numbers -/
noncomputable def Nn : ZFSet.{v} := ZFSet.range num
lemma mem_Nn {x : ZFSet.{v}} : x ∈ Nn ↔ ∃ n, num n = x := by simp [Nn]

open Classical in
/-- The function `r` with `r(0) = c` and `r(n + 1) = e(n, r(n))` -/
noncomputable def recS (c : ZFSet.{v}) (e : ZFSet → ZFSet → ZFSet) (x : ZFSet.{v}) : ZFSet.{v} :=
  if h : ∃ n, num n = x then Nat.rec c (fun n u => e (num n) u) h.choose else ∅

lemma recS_num (c : ZFSet.{v}) (e : ZFSet → ZFSet → ZFSet) (n : ℕ) :
    recS c e (num n) = Nat.rec c (fun n u => e (num n) u) n := by
  have h : ∃ m, num.{v} m = num n := ⟨n, rfl⟩
  rw [recS, dite_eq_left h, num_injective h.choose_spec]

/-! ### The set of small types -/

/-- `V` contains `∅` and `ℕ` and is closed under the operations of the type of small types. -/
structure Closed (V : ZFSet.{v}) : Prop where
  empty : ∅ ∈ V
  nat : Nn ∈ V
  pi : ∀ A ∈ V, ∀ B : ZFSet → ZFSet, (∀ x ∈ A, B x ∈ V) → piSet A B ∈ V
  sig : ∀ A ∈ V, ∀ B : ZFSet → ZFSet, (∀ x ∈ A, B x ∈ V) → sigSet A B ∈ V
  eq : ∀ A ∈ V, ∀ a ∈ A, ∀ b ∈ A, eqSet a b ∈ V

/-- The smallest closed set exists if there is a closed set. -/
theorem exists_least {V : ZFSet.{v}} (h : Closed V) :
    ∃ W : ZFSet.{v}, Closed W ∧ ∀ W' : ZFSet.{v}, Closed W' → W ⊆ W' := by
  refine ⟨ZFSet.sep (fun x => ∀ W : ZFSet.{v}, Closed W → x ∈ W) V, ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun W hW x hx => (ZFSet.mem_sep.1 hx).2 W hW⟩
  · exact ZFSet.mem_sep.2 ⟨h.empty, fun W hW => hW.empty⟩
  · exact ZFSet.mem_sep.2 ⟨h.nat, fun W hW => hW.nat⟩
  · intro A hA B hB
    rw [ZFSet.mem_sep] at hA
    exact ZFSet.mem_sep.2 ⟨h.pi A hA.1 B fun x hx => (ZFSet.mem_sep.1 (hB x hx)).1,
      fun W hW => hW.pi A (hA.2 W hW) B fun x hx => (ZFSet.mem_sep.1 (hB x hx)).2 W hW⟩
  · intro A hA B hB
    rw [ZFSet.mem_sep] at hA
    exact ZFSet.mem_sep.2 ⟨h.sig A hA.1 B fun x hx => (ZFSet.mem_sep.1 (hB x hx)).1,
      fun W hW => hW.sig A (hA.2 W hW) B fun x hx => (ZFSet.mem_sep.1 (hB x hx)).2 W hW⟩
  · intro A hA a ha b hb
    rw [ZFSet.mem_sep] at hA
    exact ZFSet.mem_sep.2 ⟨h.eq A hA.1 a ha b hb, fun W hW => hW.eq A (hA.2 W hW) a ha b hb⟩

/-- If `κ` is strongly inaccessible, the sets of rank smaller than `κ` form a closed set. -/
theorem closed_vonNeumann {κ : Cardinal.{v}} (hκ : κ.IsInaccessible) : Closed (V_ κ.ord) := by
  have lim : Order.IsSuccLimit κ.ord := isSuccLimit_ord hκ.1.le
  have suc : ∀ {o}, o < κ.ord → Order.succ o < κ.ord := fun h => lim.succ_lt h
  have cof : κ.ord.cof = κ := hκ.isRegular.cof_ord
  -- a set in `V` has fewer than `κ` elements
  have card : ∀ A ∈ V_ κ.ord, ZFSet.card A < κ := by
    intro A hA
    calc ZFSet.card A ≤ ZFSet.card (V_ A.rank) := ZFSet.card_mono A.subset_vonNeumann_self
      _ = preBeth A.rank := ZFSet.card_vonNeumann _
      _ < preBeth κ.ord := preBeth_strictMono (ZFSet.mem_vonNeumann.1 hA)
      _ = κ := hκ.preBeth_ord
  have pow : ∀ A ∈ V_ κ.ord, ZFSet.powerset A ∈ V_ κ.ord := by
    intro A hA; rw [ZFSet.mem_vonNeumann] at hA ⊢; rw [ZFSet.rank_powerset]; exact suc hA
  have sig : ∀ A ∈ V_ κ.ord, ∀ B : ZFSet → ZFSet, (∀ x ∈ A, B x ∈ V_ κ.ord) →
      sigSet A B ∈ V_ κ.ord := by
    intro A hA B hB
    -- the ranks of the sets `B(x)` are bounded below `κ`
    have hs : (⨆ x : Shrink.{v} A, (B ((equivShrink A).symm x)).rank) < κ.ord := by
      refine iSup_lt_of_lt_cof (by rw [cof]; exact card A hA) fun x => ?_
      exact ZFSet.mem_vonNeumann.1 (hB _ ((equivShrink A).symm x).2)
    set s := ⨆ x : Shrink.{v} A, (B ((equivShrink A).symm x)).rank with s_def
    have hs' : ∀ x ∈ A, (B x).rank ≤ s := by
      intro x hx
      have := Ordinal.le_iSup (fun x : Shrink.{v} A => (B ((equivShrink A).symm x)).rank)
        (equivShrink A ⟨x, hx⟩)
      simpa using this
    rw [ZFSet.mem_vonNeumann]
    have hm : max A.rank s < κ.ord := max_lt (ZFSet.mem_vonNeumann.1 hA) hs
    refine lt_of_le_of_lt (b := Order.succ (Order.succ (max A.rank s))) ?_ (suc (suc hm))
    rw [ZFSet.rank_le_iff]
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sigSet.1 hz
    have h1 : x.rank < max A.rank s := (ZFSet.rank_lt_of_mem hx).trans_le (le_max_left _ _)
    have h2 : y.rank < max A.rank s :=
      (ZFSet.rank_lt_of_mem hy).trans_le ((hs' x hx).trans (le_max_right _ _))
    generalize max A.rank s = m at h1 h2
    have h1 := Order.succ_le_of_lt h1
    have h2 := Order.succ_le_of_lt h2
    rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair, Order.lt_succ_iff]
    exact max_le (Order.succ_le_succ h1) (Order.succ_le_succ (max_le h1 h2))
  refine ⟨?_, ?_, ?_, sig, ?_⟩
  · rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]; exact lim.bot_lt
  · have : ∀ n, (num.{v} n).rank ≤ n := by
      intro n
      induction n with
      | zero => simp [num]
      | succ n ih =>
        rw [num, ZFSet.rank_insert, Nat.cast_succ, ← Order.succ_eq_add_one]
        exact max_le (Order.succ_le_succ ih) (ih.trans (Order.le_succ _))
    rw [ZFSet.mem_vonNeumann]
    refine lt_of_le_of_lt (b := ω) ?_ (lt_ord.2 (by simpa using hκ.1))
    rw [ZFSet.rank_le_iff]
    intro y hy
    obtain ⟨n, rfl⟩ := mem_Nn.1 hy
    exact (this n).trans_lt (natCast_lt_omega0 n)
  · intro A hA B hB
    refine ZFSet.mem_vonNeumann_of_subset (y := ZFSet.powerset (sigSet A B)) ?_
      (pow _ (sig A hA B hB))
    exact fun f hf => (ZFSet.mem_sep.1 hf).1
  · intro A hA a ha b hb
    rw [ZFSet.mem_vonNeumann]
    have h0 : (0 : Ordinal) < κ.ord := lim.bot_lt
    by_cases h : a = b
    · simp only [eqSet, h, ite_true, ZFSet.rank_singleton, ZFSet.rank_empty]; exact suc h0
    · simpa only [eqSet, h, ite_false, ZFSet.rank_empty] using h0

/-! ### The interpretation -/

/-- The value of an expression, for the set `W` as the value of `U` and the values `ρ` of the
variables. -/
noncomputable def val (W : ZFSet.{v}) : Tm → (ℕ → ZFSet.{v}) → ZFSet.{v}
  | .var i, ρ => ρ i
  | .pi A B, ρ => piSet (val W A ρ) fun x => val W B (cons x ρ)
  | .lam A b, ρ => graph (val W A ρ) fun x => val W b (cons x ρ)
  | .app f a, ρ => app (val W f ρ) (val W a ρ)
  | .sig A B, ρ => sigSet (val W A ρ) fun x => val W B (cons x ρ)
  | .pair a b, ρ => ZFSet.pair (val W a ρ) (val W b ρ)
  | .fst p, ρ => fstS (val W p ρ)
  | .snd p, ρ => sndS (val W p ρ)
  | .eq _ a b, ρ => eqSet (val W a ρ) (val W b ρ)
  | .refl _, _ => ∅
  | .J a d _, ρ => val W d (cons (val W a ρ) ρ)
  | .nat, _ => Nn
  | .zero, _ => ∅
  | .succ n, ρ => insert (val W n ρ) (val W n ρ)
  | .recN c e n, ρ => recS (val W c ρ) (fun k u => val W e (cons u (cons k ρ))) (val W n ρ)
  | .bot, _ => ∅
  | .abort _ _, _ => ∅
  | .U, _ => W

variable {W : ZFSet.{v}}

/-! ### Step 1: values and substitution -/

lemma val_ren (t : Tm) : ∀ (r : ℕ → ℕ) (ρ : ℕ → ZFSet.{v}), val W (t.ren r) ρ = val W t (ρ ∘ r) := by
  have h : ∀ (r : ℕ → ℕ) (ρ : ℕ → ZFSet.{v}) x, cons x ρ ∘ up r = cons x (ρ ∘ r) := fun r ρ x => by
    funext i; cases i <;> rfl
  induction t <;> intro r ρ <;> simp_all [Tm.ren, val]

lemma val_wk (t : Tm) (x : ZFSet.{v}) (ρ : ℕ → ZFSet) : val W t.wk (cons x ρ) = val W t ρ :=
  val_ren t _ _

/-- The value of `t` after a substitution is the value of `t` for the values of the substituted
expressions. -/
lemma val_sub (t : Tm) : ∀ (σ : ℕ → Tm) (ρ : ℕ → ZFSet.{v}),
    val W (t.sub σ) ρ = val W t fun i => val W (σ i) ρ := by
  have h : ∀ (σ : ℕ → Tm) (ρ : ℕ → ZFSet.{v}) x,
      (fun i => val W (lift σ i) (cons x ρ)) = cons x fun i => val W (σ i) ρ := fun σ ρ x => by
    funext i; cases i with
    | zero => rfl
    | succ i => exact val_wk _ _ _
  induction t <;> intro σ ρ <;> simp_all [Tm.sub, val]

lemma val_at1 (B a : Tm) (ρ : ℕ → ZFSet.{v}) :
    val W (B.at1 a) ρ = val W B (cons (val W a ρ) ρ) := by
  rw [at1, val_sub]; congr 1; funext i; cases i <;> rfl

lemma val_at3 (C a b q : Tm) (ρ : ℕ → ZFSet.{v}) :
    val W (C.at3 a b q) ρ = val W C (cons (val W q ρ) (cons (val W b ρ) (cons (val W a ρ) ρ))) := by
  rw [at3, val_sub]; congr 1; funext i; rcases i with _ | _ | _ | i <;> rfl

lemma val_diag (C : Tm) (x : ZFSet) (ρ : ℕ → ZFSet.{v}) :
    val W C.diag (cons x ρ) = val W C (cons ∅ (cons x (cons x ρ))) := by
  rw [diag, val_sub]; congr 1; funext i; rcases i with _ | _ | _ | i <;> rfl

lemma val_next (C : Tm) (n u : ZFSet) (ρ : ℕ → ZFSet.{v}) :
    val W C.next (cons u (cons n ρ)) = val W C (cons (insert n n) ρ) := by
  rw [next, val_sub]; congr 1; funext i; rcases i with _ | i <;> rfl

/-- The values of the variables lie in the sets of their types. -/
def Good (W : ZFSet.{v}) : Ctx → (ℕ → ZFSet.{v}) → Prop
  | [], _ => True
  | A :: Γ, ρ => Good W Γ (ρ ∘ Nat.succ) ∧ ρ 0 ∈ val W A (ρ ∘ Nat.succ)

lemma Good.cons {Γ A} {ρ : ℕ → ZFSet.{v}} (h : Good W Γ ρ) {x : ZFSet} (hx : x ∈ val W A ρ) :
    Good W (A :: Γ) (Tm.cons x ρ) := ⟨h, hx⟩

lemma Good.var {Γ i A} (h : HasVar Γ i A) : ∀ {ρ : ℕ → ZFSet.{v}}, Good W Γ ρ → ρ i ∈ val W A ρ := by
  induction h with
  | zero => intro ρ hρ; rw [val_ren]; exact hρ.2
  | succ _ ih => intro ρ hρ; rw [val_ren]; exact ih hρ.1

/-- What a judgement says about the values. -/
def Holds (W : ZFSet.{v}) : Judg → Prop
  | ctx _ => True
  | ty _ _ => True
  | tm Γ a A => ∀ ρ, Good W Γ ρ → val W a ρ ∈ val W A ρ
  | tyEq Γ A A' => ∀ ρ, Good W Γ ρ → val W A ρ = val W A' ρ
  | tmEq Γ a a' A => ∀ ρ, Good W Γ ρ → val W a ρ ∈ val W A ρ ∧ val W a ρ = val W a' ρ

/-! ### Step 2: the rules for functions and pairs -/

lemma sound_lam {Γ A B b} (h : Holds W (tm (A :: Γ) b B)) : Holds W (tm Γ (.lam A b) (.pi A B)) :=
  fun _ hρ => mem_piSet.2 ⟨_, fun _ hx => h _ (hρ.cons hx), rfl⟩

lemma sound_app {Γ A B f a} (h : Holds W (tm Γ f (.pi A B))) (k : Holds W (tm Γ a A)) :
    Holds W (tm Γ (.app f a) (B.at1 a)) := fun ρ hρ => by
  rw [val_at1]; exact app_mem (h ρ hρ) (k ρ hρ)

lemma sound_beta {Γ A B b a} (h : Holds W (tm (A :: Γ) b B)) (k : Holds W (tm Γ a A)) :
    Holds W (tmEq Γ (.app (.lam A b) a) (b.at1 a) (B.at1 a)) := fun ρ hρ =>
  ⟨sound_app (sound_lam h) k ρ hρ, by rw [val_at1]; exact app_graph (k ρ hρ)⟩

lemma sound_pair {Γ A B a b} (h : Holds W (tm Γ a A)) (k : Holds W (tm Γ b (B.at1 a))) :
    Holds W (tm Γ (.pair a b) (.sig A B)) := fun ρ hρ =>
  mem_sigSet.2 ⟨_, h ρ hρ, _, val_at1 B a ρ ▸ k ρ hρ, rfl⟩

lemma sound_proj {Γ A B p} (h : Holds W (tm Γ p (.sig A B))) :
    Holds W (tm Γ (.fst p) A) ∧ Holds W (tm Γ (.snd p) (B.at1 (.fst p))) := by
  constructor <;> intro ρ hρ <;> obtain ⟨x, hx, y, hy, e⟩ := mem_sigSet.1 (h ρ hρ)
  · rw [val, ← e, fstS_pair]; exact hx
  · rw [val_at1, val, val, ← e, fstS_pair, sndS_pair]; exact hy

/-! ### Step 3: the rules for equations -/

lemma sound_refl {Γ A a} : Holds W (tm Γ (.refl a) (.eq A a a)) :=
  fun _ _ => mem_eqSet.2 ⟨rfl, rfl⟩

lemma sound_J {Γ A a a' d q} {C : Tm} (h : Holds W (tm Γ a A)) (k : Holds W (tm (A :: Γ) d C.diag))
    (l : Holds W (tm Γ q (.eq A a a'))) : Holds W (tm Γ (.J a d q) (C.at3 a a' q)) := by
  intro ρ hρ
  -- the set for `a = a'` is not empty, so both are the same element, and `q = ∅`
  obtain ⟨e, eq⟩ := mem_eqSet.1 (l ρ hρ)
  have := k _ (hρ.cons (h ρ hρ))
  rw [val_diag] at this
  rw [val_at3, ← e, eq]; exact this

/-! ### Step 4: the rules for numbers -/

lemma rec_mem {C : ZFSet.{v} → ZFSet.{v}} {c : ZFSet.{v}} {e : ZFSet → ZFSet → ZFSet}
    (hc : c ∈ C ∅) (he : ∀ n ∈ Nn, ∀ u ∈ C n, e n u ∈ C (insert n n)) {x} (hx : x ∈ Nn) :
    recS c e x ∈ C x := by
  obtain ⟨n, rfl⟩ := mem_Nn.1 hx
  rw [recS_num]
  induction n with
  | zero => exact hc
  | succ n ih => exact he _ (mem_Nn.2 ⟨n, rfl⟩) _ (ih (mem_Nn.2 ⟨n, rfl⟩))

lemma rec_congr {C : ZFSet.{v} → ZFSet.{v}} {c : ZFSet.{v}} {e e' : ZFSet → ZFSet → ZFSet}
    (hc : c ∈ C ∅) (he : ∀ n ∈ Nn, ∀ u ∈ C n, e n u ∈ C (insert n n))
    (h : ∀ n ∈ Nn, ∀ u ∈ C n, e n u = e' n u) {x} (hx : x ∈ Nn) : recS c e x = recS c e' x := by
  obtain ⟨n, rfl⟩ := mem_Nn.1 hx
  rw [recS_num, recS_num]
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : num n ∈ Nn := mem_Nn.2 ⟨n, rfl⟩
    have := rec_mem hc he hn
    rw [recS_num] at this
    change e _ _ = e' _ _
    rw [← ih hn]; exact h _ hn _ this

lemma zero_mem : (∅ : ZFSet.{v}) ∈ Nn := mem_Nn.2 ⟨0, rfl⟩
lemma succ_mem {x : ZFSet.{v}} (h : x ∈ Nn) : insert x x ∈ Nn := by
  obtain ⟨n, rfl⟩ := mem_Nn.1 h; exact mem_Nn.2 ⟨n + 1, rfl⟩

lemma recS_succ (c : ZFSet.{v}) (e : ZFSet → ZFSet → ZFSet) {x} (h : x ∈ Nn) :
    recS c e (insert x x) = e x (recS c e x) := by
  obtain ⟨n, rfl⟩ := mem_Nn.1 h
  rw [recS_num, show insert (num n) (num n) = num (n + 1) from rfl, recS_num]

/-- Part (a): all rules are correct. If the type of small types is used, its value has to be a
closed set. -/
theorem sound {u : Prop} (hW : u → Closed W) {j} (h : Der u j) : Holds W j := by
  induction h with
  | nil | cons | pi | sig | eq | nat | bot | U | code => trivial
  | var _ h => exact fun ρ hρ => hρ.var h
  | tyRefl => exact fun ρ hρ => rfl
  | tySymm _ h => exact fun ρ hρ => (h ρ hρ).symm
  | tyTrans _ _ h k => exact fun ρ hρ => (h ρ hρ).trans (k ρ hρ)
  | tmRefl _ h => exact fun ρ hρ => ⟨h ρ hρ, rfl⟩
  | tmSymm _ h => exact fun ρ hρ => ⟨(h ρ hρ).2 ▸ (h ρ hρ).1, (h ρ hρ).2.symm⟩
  | tmTrans _ _ h k => exact fun ρ hρ => ⟨(h ρ hρ).1, (h ρ hρ).2.trans (k ρ hρ).2⟩
  | conv _ _ h k => exact fun ρ hρ => k ρ hρ ▸ h ρ hρ
  | convEq _ _ h k => exact fun ρ hρ => ⟨k ρ hρ ▸ (h ρ hρ).1, (h ρ hρ).2⟩
  | lam _ _ _ h => exact sound_lam h
  | app _ _ h k => exact sound_app h k
  | beta _ _ _ _ h k => exact sound_beta h k
  | piEq _ _ _ _ h k =>
    intro ρ hρ
    rw [val, val, ← h ρ hρ]; exact piSet_congr fun x hx => k _ (hρ.cons hx)
  | lamEq _ _ _ _ h k =>
    intro ρ hρ
    refine ⟨sound_lam (fun ρ hρ => (k ρ hρ).1) ρ hρ, ?_⟩
    rw [val, val, ← h ρ hρ]; exact graph_congr fun x hx => (k _ (hρ.cons hx)).2
  | appEq _ _ h k =>
    intro ρ hρ
    refine ⟨sound_app (fun ρ hρ => (h ρ hρ).1) (fun ρ hρ => (k ρ hρ).1) ρ hρ, ?_⟩
    rw [val, val, (h ρ hρ).2, (k ρ hρ).2]
  | pair _ _ _ _ _ _ h k => exact sound_pair h k
  | fst _ h => exact (sound_proj h).1
  | snd _ h => exact (sound_proj h).2
  | fstPair _ _ _ _ _ _ h k =>
    exact fun ρ hρ => ⟨(sound_proj (sound_pair h k)).1 ρ hρ, fstS_pair _ _⟩
  | sndPair _ _ _ _ _ _ h k =>
    intro ρ hρ
    exact ⟨by rw [val, val, sndS_pair]; exact k ρ hρ, by rw [val, val, sndS_pair]⟩
  | sigEq _ _ _ _ h k =>
    intro ρ hρ
    rw [val, val, ← h ρ hρ]; exact sigSet_congr fun x hx => k _ (hρ.cons hx)
  | pairEq _ _ _ _ _ _ h k =>
    intro ρ hρ
    refine ⟨sound_pair (fun ρ hρ => (h ρ hρ).1) (fun ρ hρ => (k ρ hρ).1) ρ hρ, ?_⟩
    rw [val, val, (h ρ hρ).2, (k ρ hρ).2]
  | fstEq _ h =>
    exact fun ρ hρ => ⟨(sound_proj fun ρ hρ => (h ρ hρ).1).1 ρ hρ, by rw [val, val, (h ρ hρ).2]⟩
  | sndEq _ h =>
    exact fun ρ hρ => ⟨(sound_proj fun ρ hρ => (h ρ hρ).1).2 ρ hρ, by rw [val, val, (h ρ hρ).2]⟩
  | refl => exact sound_refl
  | J _ _ _ _ _ _ _ _ h _ k l => exact sound_J h k l
  | JRefl _ _ _ _ _ _ h k =>
    exact fun ρ hρ => ⟨sound_J h k sound_refl ρ hρ, (val_at1 _ _ ρ).symm⟩
  | eqEq _ _ _ _ h k => intro ρ hρ; rw [val, val, (h ρ hρ).2, (k ρ hρ).2]
  | reflEq => exact fun ρ hρ => ⟨sound_refl ρ hρ, rfl⟩
  | JEq _ _ _ _ _ _ _ _ h _ k l =>
    intro ρ hρ
    refine ⟨sound_J (fun ρ hρ => (h ρ hρ).1) (fun ρ hρ => (k ρ hρ).1)
      (fun ρ hρ => (l ρ hρ).1) ρ hρ, ?_⟩
    rw [val, val, ← (h ρ hρ).2]; exact (k _ (hρ.cons (h ρ hρ).1)).2
  | zero => exact fun ρ hρ => zero_mem
  | succ _ h => exact fun ρ hρ => succ_mem (h ρ hρ)
  | recN _ _ _ _ _ h k l =>
    intro ρ hρ
    have hc := h ρ hρ
    rw [val_at1] at hc ⊢
    refine rec_mem (C := fun n => val W _ (cons n ρ)) hc
      (fun n hn x hx => ?_) (l ρ hρ)
    rw [← val_next _ n x]; exact k _ ((hρ.cons hn).cons hx)
  | @recZero Γ C c e _ _ _ _ h _ =>
    intro ρ hρ
    have k : val W (.recN c e .zero) ρ = val W c ρ := recS_num _ _ 0
    exact ⟨by rw [k]; exact h ρ hρ, k⟩
  | recSucc _ _ _ _ _ h k l =>
    intro ρ hρ
    constructor
    · have hc := h ρ hρ
      rw [val_at1] at hc ⊢
      refine rec_mem (C := fun n => val W _ (cons n ρ)) hc
        (fun n hn x hx => ?_) (succ_mem (l ρ hρ))
      rw [← val_next _ n x]; exact k _ ((hρ.cons hn).cons hx)
    · rw [val_sub]
      refine (recS_succ _ _ (l ρ hρ)).trans ?_
      congr 1; funext i; rcases i with _ | _ | i <;> rfl
  | succEq _ h => exact fun ρ hρ => ⟨succ_mem (h ρ hρ).1, by rw [val, val, (h ρ hρ).2]⟩
  | recEq _ _ _ _ _ h k l =>
    intro ρ hρ
    have hc := (h ρ hρ).1
    rw [val_at1] at hc ⊢
    have he : ∀ n ∈ Nn, ∀ x ∈ val W _ (cons n ρ), _ := fun n hn x hx =>
      k _ ((hρ.cons hn).cons hx)
    refine ⟨rec_mem (C := fun n => val W _ (cons n ρ)) hc (fun n hn x hx => ?_) (l ρ hρ).1, ?_⟩
    · rw [← val_next _ n x]; exact (he n hn x hx).1
    · rw [val, val, ← (h ρ hρ).2, ← (l ρ hρ).2]
      refine rec_congr (C := fun n => val W _ (cons n ρ)) hc (fun n hn x hx => ?_)
        (fun n hn x hx => (he n hn x hx).2) (l ρ hρ).1
      rw [← val_next _ n x]; exact (he n hn x hx).1
  | abort _ _ _ h => exact fun ρ hρ => absurd (h ρ hρ) (ZFSet.notMem_empty _)
  | abortEq _ _ _ _ _ h => exact fun ρ hρ => absurd (h ρ hρ).1 (ZFSet.notMem_empty _)
  | codeEq _ _ h => exact fun ρ hρ => (h ρ hρ).2
  | botU hu => exact fun ρ hρ => (hW hu).empty
  | natU hu => exact fun ρ hρ => (hW hu).nat
  | piU hu _ _ h k => exact fun ρ hρ => (hW hu).pi _ (h ρ hρ) _ fun x hx => k _ (hρ.cons hx)
  | sigU hu _ _ h k => exact fun ρ hρ => (hW hu).sig _ (h ρ hρ) _ fun x hx => k _ (hρ.cons hx)
  | eqU hu _ _ _ h k l => exact fun ρ hρ => (hW hu).eq _ (h ρ hρ) _ (k ρ hρ) _ (l ρ hρ)
  | piUEq hu _ _ _ _ h k =>
    intro ρ hρ
    refine ⟨(hW hu).pi _ (h ρ hρ).1 _ fun x hx => (k _ (hρ.cons hx)).1, ?_⟩
    rw [val, val, ← (h ρ hρ).2]; exact piSet_congr fun x hx => (k _ (hρ.cons hx)).2
  | sigUEq hu _ _ _ _ h k =>
    intro ρ hρ
    refine ⟨(hW hu).sig _ (h ρ hρ).1 _ fun x hx => (k _ (hρ.cons hx)).1, ?_⟩
    rw [val, val, ← (h ρ hρ).2]; exact sigSet_congr fun x hx => (k _ (hρ.cons hx)).2
  | eqUEq hu _ _ _ h k l =>
    exact fun ρ hρ => ⟨(hW hu).eq _ (h ρ hρ).1 _ (k ρ hρ).1 _ (l ρ hρ).1,
      by rw [val, val, (k ρ hρ).2, (l ρ hρ).2]⟩

/-! ### Step 5: part (b) -/

/-- `0 = s 0` -/
abbrev zeroOne : Tm := .eq .nat .zero (.succ .zero)

/-- `Z = λ n. rec(N, (k, u) ↦ ⊥, n)` -/
abbrev Z : Tm := .lam .nat (.recN .nat .bot (.var 0))

/-- `λ q. J(d, q) 0`, where `d(x) = λ z. z`, and `z` has the type `Z x` -/
abbrev noZeroOne : Tm :=
  .lam zeroOne (.app (.J .zero (.lam (.app Z (.var 0)) (.var 0)) (.var 0)) .zero)

section
variable {u : Prop} (hu : u) {Γ : Ctx}
include hu

lemma rec_Z (h : Der u (ctx Γ)) {n} (hn : Der u (tm Γ n .nat)) :
    Der u (tm Γ (.recN .nat .bot n) .U) ∧
    Der u (tmEq Γ (.app Z n) (.recN .nat .bot n) .U) ∧ Der u (tm Γ (.app Z n) .U) := by
  have key : ∀ {Γ n}, Der u (ctx Γ) → Der u (tm Γ n .nat) → Der u (tm Γ (.recN .nat .bot n) .U) := by
    intro Γ n h hn
    have c1 := Der.cons h (.nat h)
    have hU := Der.U hu c1
    exact .recN (C := .U) hU (.natU hu h) (.botU hu (.cons c1 hU)) hn
  have c1 := Der.cons h (.nat h)
  have k := key c1 (.var c1 .zero)
  exact ⟨key h hn, .beta (B := .U) (.nat h) k hn, .app (B := .U) (.lam (.nat h) k) hn⟩

/-- `Z 0 ≡ N` and `Z (s n) ≡ ⊥` -/
lemma Z_values (h : Der u (ctx Γ)) {n} (hn : Der u (tm Γ n .nat)) :
    Der u (tyEq Γ (.app Z .zero) .nat) ∧ Der u (tyEq Γ (.app Z (.succ n)) .bot) := by
  have c1 := Der.cons h (.nat h)
  have hU := Der.U hu c1
  constructor
  · exact .codeEq hu (.tmTrans (rec_Z hu h (.zero h)).2.1
      (.recZero (C := .U) hU (.natU hu h) (.botU hu (.cons c1 hU))))
  · exact .codeEq hu (.tmTrans (rec_Z hu h (.succ hn)).2.1
      (.recSucc (C := .U) hU (.natU hu h) (.botU hu (.cons c1 hU)) hn))

/-- The term of type `(0 = s 0) → ⊥` -/
theorem der_noZeroOne : Der u (tm [] noZeroOne (arr zeroOne .bot)) := by
  have c0 : Der u (ctx []) := .nil
  have t0 : Der u (ty [] zeroOne) := .eq (.nat c0) (.zero c0) (.succ (.zero c0))
  have c1 : Der u (ctx [zeroOne]) := .cons c0 t0
  -- the type `C(x, y, q) = Z x → Z y`
  let C : Tm := arr (.app Z (.var 2)) (.app Z (.var 1))
  have cE := ctx_eq (Der.nat c1)
  have hC : Der u (ty (eqCtx [zeroOne] .nat) C) := by
    have h2 := Der.code hu (rec_Z hu cE (.var cE (.succ (.succ .zero)))).2.2
    have h1 := Der.code hu (rec_Z hu cE (.var cE (.succ .zero))).2.2
    exact .pi h2 (h1.wkTy h2)
  have c2 := Der.cons c1 (.nat c1)
  have hd : Der u (tm [.nat, zeroOne] (.lam (.app Z (.var 0)) (.var 0)) C.diag) := by
    have h := Der.code hu (rec_Z hu c2 (.var c2 .zero)).2.2
    exact .lam h (.var (.cons c2 h) .zero)
  have hJ : Der u (tm [zeroOne] (.J .zero (.lam (.app Z (.var 0)) (.var 0)) (.var 0))
      (arr (.app Z .zero) (.app Z (.succ .zero)))) :=
    .J (C := C) (.nat c1) hC (.zero c1) (.succ (.zero c1)) hd (.var c1 .zero)
  have hv := Z_values hu c1 (.zero c1)
  have happ : Der u (tm [zeroOne]
      (.app (.J .zero (.lam (.app Z (.var 0)) (.var 0)) (.var 0)) .zero) (.app Z (.succ .zero))) :=
    .app (B := (Tm.app Z (.succ .zero)).wk) hJ (.conv (.zero c1) (.tySymm hv.1))
  exact .lam t0 (.conv happ hv.2)

end

/-! ### The theorem -/

/-- `logic.lambda.set-model.proof`. Let `κ` be a strongly inaccessible cardinal. Then there is a
smallest closed set `W` of small types, and with it all rules are correct (a). For the system
without small types this holds without `κ`, for any value of `U`. There is no term of the type `⊥`
or `0 = s 0` in the empty context, but one of the type `(0 = s 0) → ⊥` (b). In the model two proofs
of an equation are equal, and functions with the same values are equal (c). -/
theorem setModel :
    (∀ κ : Cardinal.{v}, κ.IsInaccessible → ∃ W : ZFSet.{v}, Closed W ∧ ∀ W', Closed W' → W ⊆ W') ∧
    (∀ (u : Prop) (W : ZFSet.{v}), (u → Closed W) →
      (∀ Γ a A, Der u (tm Γ a A) → ∀ ρ, Good W Γ ρ → val W a ρ ∈ val W A ρ) ∧
      (∀ Γ A A', Der u (tyEq Γ A A') → ∀ ρ, Good W Γ ρ → val W A ρ = val W A' ρ) ∧
      (∀ Γ a a' A, Der u (tmEq Γ a a' A) → ∀ ρ, Good W Γ ρ → val W a ρ = val W a' ρ)) ∧
    ((¬ ∃ a, Der True (tm [] a .bot)) ∧ (¬ ∃ a, Der True (tm [] a zeroOne)) ∧
      Der True (tm [] noZeroOne (arr zeroOne .bot))) ∧
    (∀ (W : ZFSet.{v}) (A a a' : Tm) ρ, ∀ p ∈ val W (.eq A a a') ρ, ∀ q ∈ val W (.eq A a a') ρ,
      p = q) ∧
    (∀ (A : ZFSet.{v}) (B : ZFSet → ZFSet), ∀ f ∈ piSet A B, ∀ g ∈ piSet A B,
      (∀ x ∈ A, app f x = app g x) → f = g) := by
  -- a model in a universe in which there is an inaccessible cardinal
  have empty : ∀ a A, Der True (tm [] a A) → ∃ W : ZFSet.{1}, val W a (fun _ => ∅) ∈
      val W A fun _ => ∅ := by
    intro a A h
    have W := closed_vonNeumann (κ := Cardinal.univ.{0, 1}) IsInaccessible.univ
    exact ⟨_, sound (fun _ => W) h _ trivial⟩
  refine ⟨fun κ hκ => exists_least (closed_vonNeumann hκ), fun u W hW => ⟨fun Γ a A h => sound hW h,
    fun Γ A A' h => sound hW h, fun Γ a a' A h ρ hρ => (sound hW h ρ hρ).2⟩, ⟨?_, ?_,
    der_noZeroOne trivial⟩, ?_, ?_⟩
  · rintro ⟨a, h⟩
    obtain ⟨W, h⟩ := empty a _ h
    exact ZFSet.notMem_empty _ h
  · rintro ⟨a, h⟩
    obtain ⟨W, h⟩ := empty a _ h
    have e : num.{1} 0 = num 1 := (mem_eqSet.1 h).1
    exact absurd (num_injective e) (by decide)
  · intro W A a a' ρ p hp q hq
    rw [(mem_eqSet.1 hp).2, (mem_eqSet.1 hq).2]
  · intro A B f hf g hg h
    obtain ⟨f, _, rfl⟩ := mem_piSet.1 hf
    obtain ⟨g, _, rfl⟩ := mem_piSet.1 hg
    exact graph_congr fun x hx => by rw [← app_graph (b := f) hx, h x hx, app_graph hx]

end Arche.Lessons.TypesAndTruth.SetModel
