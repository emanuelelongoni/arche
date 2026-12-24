import Arche.Lessons.TypesAndTruth.SetModel

/-!
# `0 + n` and `n` are not equal by computation

`logic.lambda.eg-dependent-types` says that `0 + n = n` does not hold by computation for a variable
`n`. To prove this we give a second model of the rules. In it `∅` is an element of each type, so it
says nothing about provability, and `N` contains besides the natural numbers other numbers, for
which a recursion starts with `∅`.
-/

namespace Arche.Lessons.TypesAndTruth.LeftZero
open DependentTypes DependentTypes.Tm DependentTypes.Judg SetModel Cardinal
open scoped ZFSet

universe v

/-- The elements of a type: the members of its value, and `∅` -/
noncomputable def ins (A : ZFSet.{v}) : ZFSet.{v} := insert ∅ A
lemma mem_ins {x A : ZFSet.{v}} : x ∈ ins A ↔ x = ∅ ∨ x ∈ A := by simp [ins]
lemma empty_ins {A : ZFSet.{v}} : ∅ ∈ ins A := mem_ins.2 (.inl rfl)

lemma pair_ne (x y : ZFSet.{v}) : ZFSet.pair x y ≠ ∅ := fun h => by
  have : ({x} : ZFSet) ∈ ZFSet.pair x y := by simp [ZFSet.pair]
  rw [h] at this; exact ZFSet.notMem_empty _ this

/-- The number `k` of the copy `i`. The numbers of the copy `0` are the natural numbers. The number
`0` of the copy `2` is `∅`. -/
noncomputable def el (i k : ℕ) : ZFSet.{v} :=
  if i = 2 ∧ k = 0 then ∅ else ZFSet.pair (num i) (num k)

lemma el_inj {i k j l : ℕ} (h : el.{v} i k = el j l) : i = j ∧ k = l := by
  unfold el at h
  split_ifs at h with h1 h2 h2
  · omega
  · exact absurd h.symm (pair_ne _ _)
  · exact absurd h (pair_ne _ _)
  · obtain ⟨a, b⟩ := ZFSet.pair_inj.1 h
    exact ⟨num_injective a, num_injective b⟩

noncomputable def Ns : ZFSet.{v} := ZFSet.range fun p : ℕ × ℕ => el p.1 p.2
lemma mem_Ns {x : ZFSet.{v}} : x ∈ ins Ns ↔ ∃ i k, el i k = x := by
  rw [mem_ins]
  constructor
  · rintro (rfl | h)
    · exact ⟨2, 0, by simp [el]⟩
    · obtain ⟨p, hp⟩ := ZFSet.mem_range.1 h; exact ⟨_, _, hp⟩
  · rintro ⟨i, k, h⟩; exact .inr (ZFSet.mem_range.2 ⟨(i, k), h⟩)

open Classical in
/-- The successor -/
noncomputable def sN (x : ZFSet.{v}) : ZFSet.{v} :=
  if h : ∃ p : ℕ × ℕ, el p.1 p.2 = x then el h.choose.1 (h.choose.2 + 1) else ∅

lemma sN_el (i k : ℕ) : sN.{v} (el i k) = el i (k + 1) := by
  have h : ∃ p : ℕ × ℕ, el.{v} p.1 p.2 = el i k := ⟨(i, k), rfl⟩
  obtain ⟨a, b⟩ := el_inj h.choose_spec
  rw [sN, dite_eq_left h, a, b]

open Classical in
/-- Recursion, which starts with `c` for the natural numbers and with `∅` for the others -/
noncomputable def rS (c : ZFSet.{v}) (e : ZFSet → ZFSet → ZFSet) (x : ZFSet.{v}) : ZFSet.{v} :=
  if h : ∃ p : ℕ × ℕ, el p.1 p.2 = x then
    Nat.rec (if h.choose.1 = 0 then c else ∅) (fun n u => e (el h.choose.1 n) u) h.choose.2
  else ∅

lemma rS_el (c : ZFSet.{v}) (e : ZFSet → ZFSet → ZFSet) (i k : ℕ) : rS c e (el i k) =
    Nat.rec (if i = 0 then c else ∅) (fun n u => e (el i n) u) k := by
  have h : ∃ p : ℕ × ℕ, el.{v} p.1 p.2 = el i k := ⟨(i, k), rfl⟩
  obtain ⟨a, b⟩ := el_inj h.choose_spec
  rw [rS, dite_eq_left h, a, b]

lemma sN_mem {x : ZFSet.{v}} (h : x ∈ ins Ns) : sN x ∈ ins Ns := by
  obtain ⟨i, k, rfl⟩ := mem_Ns.1 h; rw [sN_el]; exact mem_Ns.2 ⟨_, _, rfl⟩

lemma rS_succ (c : ZFSet.{v}) (e : ZFSet → ZFSet → ZFSet) {x} (h : x ∈ ins Ns) :
    rS c e (sN x) = e x (rS c e x) := by
  obtain ⟨i, k, rfl⟩ := mem_Ns.1 h; rw [sN_el, rS_el, rS_el]

lemma rec_mem {C : ZFSet.{v} → ZFSet.{v}} {c : ZFSet.{v}} {e : ZFSet → ZFSet → ZFSet}
    (hc : c ∈ ins (C (el 0 0))) (he : ∀ n ∈ ins Ns, ∀ u ∈ ins (C n), e n u ∈ ins (C (sN n))) {x}
    (hx : x ∈ ins Ns) : rS c e x ∈ ins (C x) := by
  obtain ⟨i, n, rfl⟩ := mem_Ns.1 hx
  rw [rS_el]
  induction n with
  | zero =>
    by_cases h : i = 0
    · subst h; exact hc
    · simp only [h, ite_false]; exact empty_ins
  | succ n ih =>
    have := he _ (mem_Ns.2 ⟨i, n, rfl⟩) _ (ih (mem_Ns.2 ⟨i, n, rfl⟩))
    rwa [sN_el] at this

lemma rec_congr {C : ZFSet.{v} → ZFSet.{v}} {c : ZFSet.{v}} {e e' : ZFSet → ZFSet → ZFSet}
    (hc : c ∈ ins (C (el 0 0))) (he : ∀ n ∈ ins Ns, ∀ u ∈ ins (C n), e n u ∈ ins (C (sN n)))
    (h : ∀ n ∈ ins Ns, ∀ u ∈ ins (C n), e n u = e' n u) {x} (hx : x ∈ ins Ns) :
    rS c e x = rS c e' x := by
  obtain ⟨i, n, rfl⟩ := mem_Ns.1 hx
  rw [rS_el, rS_el]
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : el i n ∈ ins Ns := mem_Ns.2 ⟨i, n, rfl⟩
    have := rec_mem hc he hn
    rw [rS_el] at this
    change e _ _ = e' _ _
    rw [← ih hn]; exact h _ hn _ this

open Classical in
/-- The set for an equation has the member `{∅}` if both sides are the same. -/
noncomputable def eqS (a b : ZFSet.{v}) : ZFSet.{v} := if a = b then {{∅}} else ∅
lemma mem_eqS {a b q : ZFSet.{v}} : q ∈ eqS a b ↔ a = b ∧ q = {∅} := by
  by_cases h : a = b <;> simp [eqS, h]
lemma one_ne : ({∅} : ZFSet.{v}) ≠ ∅ := by
  intro h
  have : (∅ : ZFSet.{v}) ∈ ({∅} : ZFSet) := ZFSet.mem_singleton.2 rfl
  rw [h] at this; exact ZFSet.notMem_empty _ this

open Classical in
/-- `x`, or `∅` if the proof `q` is `∅` -/
noncomputable def guard (q x : ZFSet.{v}) : ZFSet.{v} := if q = ∅ then ∅ else x

/-- The value of an expression in the second model -/
noncomputable def val (W : ZFSet.{v}) : Tm → (ℕ → ZFSet.{v}) → ZFSet.{v}
  | .var i, ρ => ρ i
  | .pi A B, ρ => piSet (ins (val W A ρ)) fun x => ins (val W B (cons x ρ))
  | .lam A b, ρ => graph (ins (val W A ρ)) fun x => val W b (cons x ρ)
  | .app f a, ρ => app (val W f ρ) (val W a ρ)
  | .sig A B, ρ => sigSet (ins (val W A ρ)) fun x => ins (val W B (cons x ρ))
  | .pair a b, ρ => ZFSet.pair (val W a ρ) (val W b ρ)
  | .fst p, ρ => fstS (val W p ρ)
  | .snd p, ρ => sndS (val W p ρ)
  | .eq _ a b, ρ => eqS (val W a ρ) (val W b ρ)
  | .refl _, _ => {∅}
  | .J a d q, ρ => guard (val W q ρ) (val W d (cons (val W a ρ) ρ))
  | .nat, _ => Ns
  | .zero, _ => el 0 0
  | .succ n, ρ => sN (val W n ρ)
  | .recN c e n, ρ => rS (val W c ρ) (fun k u => val W e (cons u (cons k ρ))) (val W n ρ)
  | .bot, _ => ∅
  | .abort _ _, _ => ∅
  | .U, _ => W

variable {W : ZFSet.{v}}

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
    val W C.diag (cons x ρ) = val W C (cons {∅} (cons x (cons x ρ))) := by
  rw [diag, val_sub]; congr 1; funext i; rcases i with _ | _ | _ | i <;> rfl

lemma val_next (C : Tm) (n u : ZFSet) (ρ : ℕ → ZFSet.{v}) :
    val W C.next (cons u (cons n ρ)) = val W C (cons (sN n) ρ) := by
  rw [next, val_sub]; congr 1; funext i; rcases i with _ | i <;> rfl

/-- The values of the variables are elements of their types. -/
def Good (W : ZFSet.{v}) : Ctx → (ℕ → ZFSet.{v}) → Prop
  | [], _ => True
  | A :: Γ, ρ => Good W Γ (ρ ∘ Nat.succ) ∧ ρ 0 ∈ ins (val W A (ρ ∘ Nat.succ))

lemma Good.cons {Γ A} {ρ : ℕ → ZFSet.{v}} (h : Good W Γ ρ) {x : ZFSet}
    (hx : x ∈ ins (val W A ρ)) : Good W (A :: Γ) (Tm.cons x ρ) := ⟨h, hx⟩

lemma Good.var {Γ i A} (h : HasVar Γ i A) : ∀ {ρ : ℕ → ZFSet.{v}}, Good W Γ ρ →
    ρ i ∈ ins (val W A ρ) := by
  induction h with
  | zero => intro ρ hρ; rw [val_ren]; exact hρ.2
  | succ _ ih => intro ρ hρ; rw [val_ren]; exact ih hρ.1

/-- What a judgement says about the values -/
def Holds (W : ZFSet.{v}) : Judg → Prop
  | ctx _ => True
  | ty _ _ => True
  | tm Γ a A => ∀ ρ, Good W Γ ρ → val W a ρ ∈ ins (val W A ρ)
  | tyEq Γ A A' => ∀ ρ, Good W Γ ρ → val W A ρ = val W A' ρ
  | tmEq Γ a a' A => ∀ ρ, Good W Γ ρ → val W a ρ ∈ ins (val W A ρ) ∧ val W a ρ = val W a' ρ

lemma sound_lam {Γ A B b} (h : Holds W (tm (A :: Γ) b B)) : Holds W (tm Γ (.lam A b) (.pi A B)) :=
  fun _ hρ => mem_ins.2 (.inr (mem_piSet.2 ⟨_, fun _ hx => h _ (hρ.cons hx), rfl⟩))

lemma sound_app {Γ A B f a} (h : Holds W (tm Γ f (.pi A B))) (k : Holds W (tm Γ a A)) :
    Holds W (tm Γ (.app f a) (B.at1 a)) := fun ρ hρ => by
  rw [val_at1, val]
  rcases mem_ins.1 (h ρ hρ) with e | h
  · have : ¬ ∃! y, ZFSet.pair (val W a ρ) y ∈ (∅ : ZFSet) := fun ⟨y, hy, _⟩ =>
      ZFSet.notMem_empty _ hy
    rw [e, SetModel.app, dite_eq_right this]; exact empty_ins
  · exact app_mem h (k ρ hρ)

lemma sound_beta {Γ A B b a} (h : Holds W (tm (A :: Γ) b B)) (k : Holds W (tm Γ a A)) :
    Holds W (tmEq Γ (.app (.lam A b) a) (b.at1 a) (B.at1 a)) := fun ρ hρ =>
  ⟨sound_app (sound_lam h) k ρ hρ, by rw [val_at1]; exact app_graph (k ρ hρ)⟩

lemma sound_pair {Γ A B a b} (h : Holds W (tm Γ a A)) (k : Holds W (tm Γ b (B.at1 a))) :
    Holds W (tm Γ (.pair a b) (.sig A B)) := fun ρ hρ =>
  mem_ins.2 (.inr (mem_sigSet.2 ⟨_, h ρ hρ, _, val_at1 B a ρ ▸ k ρ hρ, rfl⟩))

lemma sound_proj {Γ A B p} (h : Holds W (tm Γ p (.sig A B))) :
    Holds W (tm Γ (.fst p) A) ∧ Holds W (tm Γ (.snd p) (B.at1 (.fst p))) := by
  have h1 : ¬ ∃ x y, (∅ : ZFSet.{v}) = ZFSet.pair x y := fun ⟨_, _, e⟩ => pair_ne _ _ e.symm
  have h2 : ¬ ∃ y x, (∅ : ZFSet.{v}) = ZFSet.pair x y := fun ⟨_, _, e⟩ => pair_ne _ _ e.symm
  constructor <;> intro ρ hρ <;> rcases mem_ins.1 (h ρ hρ) with e | h
  · rw [val, e, fstS, dite_eq_right h1]; exact empty_ins
  · obtain ⟨x, hx, y, hy, e⟩ := mem_sigSet.1 h
    rw [val, ← e, fstS_pair]; exact hx
  · rw [val, e, sndS, dite_eq_right h2]; exact empty_ins
  · obtain ⟨x, hx, y, hy, e⟩ := mem_sigSet.1 h
    rw [val_at1, val, val, ← e, fstS_pair, sndS_pair]; exact hy

lemma sound_refl {Γ A a} : Holds W (tm Γ (.refl a) (.eq A a a)) :=
  fun _ _ => mem_ins.2 (.inr (mem_eqS.2 ⟨rfl, rfl⟩))

lemma sound_J {Γ A a a' d q} {C : Tm} (h : Holds W (tm Γ a A))
    (k : Holds W (tm (A :: Γ) d C.diag)) (l : Holds W (tm Γ q (.eq A a a'))) :
    Holds W (tm Γ (.J a d q) (C.at3 a a' q)) := by
  intro ρ hρ
  rw [val, guard]
  by_cases hq : val W q ρ = ∅
  · rw [ite_eq_left hq]; exact empty_ins
  obtain ⟨e, eq⟩ := mem_eqS.1 ((mem_ins.1 (l ρ hρ)).resolve_left hq)
  have := k _ (hρ.cons (h ρ hρ))
  rw [val_diag] at this
  rw [ite_eq_right hq, val_at3, ← e, eq]; exact this

/-- The conditions for the value of `U` -/
structure Closed' (V : ZFSet.{v}) : Prop extends Closed V where
  ins : ∀ A ∈ V, ins A ∈ V
  num : Ns ∈ V
  eq' : ∀ a b, eqS a b ∈ V

lemma closed_ins {κ : Cardinal.{v}} (hκ : κ.IsInaccessible) : Closed' (V_ κ.ord) := by
  have c := closed_vonNeumann hκ
  have lim : Order.IsSuccLimit κ.ord := isSuccLimit_ord hκ.1.le
  have i : ∀ A ∈ V_ κ.ord, LeftZero.ins A ∈ V_ κ.ord := fun A hA => by
    rw [ZFSet.mem_vonNeumann] at hA ⊢
    rw [LeftZero.ins, ZFSet.rank_insert, ZFSet.rank_empty]
    exact max_lt (lim.succ_lt lim.bot_lt) hA
  refine { c with ins := i, num := ?_, eq' := fun a b => ?_ }
  · refine ZFSet.mem_vonNeumann_of_subset ?_ (i _ (c.sig Nn c.nat (fun _ => Nn) fun _ _ => c.nat))
    intro x hx
    obtain ⟨⟨i, k⟩, rfl⟩ := ZFSet.mem_range.1 hx
    rw [mem_ins]
    by_cases h : i = 2 ∧ k = 0
    · exact .inl (by simp [el, h])
    · exact .inr (mem_sigSet.2 ⟨num i, mem_Nn.2 ⟨i, rfl⟩, num k, mem_Nn.2 ⟨k, rfl⟩, by simp [el, h]⟩)
  · by_cases h : a = b
    · rw [ZFSet.mem_vonNeumann]
      simp only [eqS, h, ite_true, ZFSet.rank_singleton, ZFSet.rank_empty]
      exact lim.succ_lt (lim.succ_lt lim.bot_lt)
    · simpa only [eqS, h, ite_false] using c.empty

lemma Closed'.fam (h : Closed' W) {A : ZFSet} (hA : A ∈ LeftZero.ins W) : LeftZero.ins A ∈ W := by
  rcases mem_ins.1 hA with rfl | hA
  exacts [h.ins _ h.empty, h.ins _ hA]

lemma pi_mem (h : Closed' W) {A : ZFSet} {B : ZFSet → ZFSet} (hA : A ∈ ins W)
    (hB : ∀ x ∈ ins A, B x ∈ ins W) : piSet (ins A) (fun x => ins (B x)) ∈ W :=
  h.pi _ (h.fam hA) _ fun x hx => h.fam (hB x hx)
lemma sig_mem (h : Closed' W) {A : ZFSet} {B : ZFSet → ZFSet} (hA : A ∈ ins W)
    (hB : ∀ x ∈ ins A, B x ∈ ins W) : sigSet (ins A) (fun x => ins (B x)) ∈ W :=
  h.sig _ (h.fam hA) _ fun x hx => h.fam (hB x hx)

/-- All rules are correct in the second model. -/
theorem sound {u : Prop} (hW : u → Closed' W) {j} (h : Der u j) : Holds W j := by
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
    rw [val, val, ← h ρ hρ]; exact piSet_congr fun x hx => congrArg ins (k _ (hρ.cons hx))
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
    rw [val, val, ← h ρ hρ]; exact sigSet_congr fun x hx => congrArg ins (k _ (hρ.cons hx))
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
    exact fun ρ hρ => ⟨sound_J h k sound_refl ρ hρ, (ite_eq_right one_ne).trans (val_at1 _ _ ρ).symm⟩
  | eqEq _ _ _ _ h k => intro ρ hρ; rw [val, val, (h ρ hρ).2, (k ρ hρ).2]
  | reflEq => exact fun ρ hρ => ⟨sound_refl ρ hρ, rfl⟩
  | JEq _ _ _ _ _ _ _ _ h _ k l =>
    intro ρ hρ
    refine ⟨sound_J (fun ρ hρ => (h ρ hρ).1) (fun ρ hρ => (k ρ hρ).1)
      (fun ρ hρ => (l ρ hρ).1) ρ hρ, ?_⟩
    rw [val, val, ← (h ρ hρ).2, ← (l ρ hρ).2, (k _ (hρ.cons (h ρ hρ).1)).2]
  | zero => exact fun ρ hρ => mem_Ns.2 ⟨0, 0, rfl⟩
  | succ _ h => exact fun ρ hρ => sN_mem (h ρ hρ)
  | recN _ _ _ _ _ h k l =>
    intro ρ hρ
    have hc := h ρ hρ
    rw [val_at1] at hc ⊢
    refine rec_mem (C := fun n => val W _ (cons n ρ)) hc
      (fun n hn x hx => ?_) (l ρ hρ)
    rw [← val_next _ n x]; exact k _ ((hρ.cons hn).cons hx)
  | @recZero Γ C c e _ _ _ _ h _ =>
    intro ρ hρ
    have k : val W (.recN c e .zero) ρ = val W c ρ := rS_el _ _ 0 0
    exact ⟨by rw [k]; exact h ρ hρ, k⟩
  | recSucc _ _ _ _ _ h k l =>
    intro ρ hρ
    constructor
    · have hc := h ρ hρ
      rw [val_at1] at hc ⊢
      refine rec_mem (C := fun n => val W _ (cons n ρ)) hc
        (fun n hn x hx => ?_) (sN_mem (l ρ hρ))
      rw [← val_next _ n x]; exact k _ ((hρ.cons hn).cons hx)
    · rw [val_sub]
      refine (rS_succ _ _ (l ρ hρ)).trans ?_
      congr 1; funext i; rcases i with _ | _ | i <;> rfl
  | succEq _ h => exact fun ρ hρ => ⟨sN_mem (h ρ hρ).1, by rw [val, val, (h ρ hρ).2]⟩
  | recEq _ _ _ _ _ h k l =>
    intro ρ hρ
    have hc := (h ρ hρ).1
    rw [val_at1] at hc ⊢
    have he : ∀ n ∈ ins Ns, ∀ x ∈ ins (val W _ (cons n ρ)), _ := fun n hn x hx =>
      k _ ((hρ.cons hn).cons hx)
    refine ⟨rec_mem (C := fun n => val W _ (cons n ρ)) hc (fun n hn x hx => ?_) (l ρ hρ).1, ?_⟩
    · rw [← val_next _ n x]; exact (he n hn x hx).1
    · rw [val, val, ← (h ρ hρ).2, ← (l ρ hρ).2]
      refine rec_congr (C := fun n => val W _ (cons n ρ)) hc (fun n hn x hx => ?_)
        (fun n hn x hx => (he n hn x hx).2) (l ρ hρ).1
      rw [← val_next _ n x]; exact (he n hn x hx).1
  | abort => exact fun ρ hρ => empty_ins
  | abortEq => exact fun ρ hρ => ⟨empty_ins, rfl⟩
  | codeEq _ _ h => exact fun ρ hρ => (h ρ hρ).2
  | botU hu => exact fun ρ hρ => mem_ins.2 (.inr (hW hu).empty)
  | natU hu => exact fun ρ hρ => mem_ins.2 (.inr (hW hu).num)
  | piU hu _ _ h k =>
    exact fun ρ hρ => mem_ins.2 (.inr (pi_mem (hW hu) (h ρ hρ) fun x hx => k _ (hρ.cons hx)))
  | sigU hu _ _ h k =>
    exact fun ρ hρ => mem_ins.2 (.inr (sig_mem (hW hu) (h ρ hρ) fun x hx => k _ (hρ.cons hx)))
  | eqU hu => exact fun ρ hρ => mem_ins.2 (.inr ((hW hu).eq' _ _))
  | piUEq hu _ _ _ _ h k =>
    intro ρ hρ
    refine ⟨mem_ins.2 (.inr (pi_mem (hW hu) (h ρ hρ).1 fun x hx => (k _ (hρ.cons hx)).1)), ?_⟩
    rw [val, val, ← (h ρ hρ).2]
    exact piSet_congr fun x hx => congrArg ins (k _ (hρ.cons hx)).2
  | sigUEq hu _ _ _ _ h k =>
    intro ρ hρ
    refine ⟨mem_ins.2 (.inr (sig_mem (hW hu) (h ρ hρ).1 fun x hx => (k _ (hρ.cons hx)).1)), ?_⟩
    rw [val, val, ← (h ρ hρ).2]
    exact sigSet_congr fun x hx => congrArg ins (k _ (hρ.cons hx)).2
  | eqUEq hu _ _ _ _ k l =>
    exact fun ρ hρ => ⟨mem_ins.2 (.inr ((hW hu).eq' _ _)), by
      rw [val, val, (k ρ hρ).2, (l ρ hρ).2]⟩

/-- `0 + n ≡ n`, where `0 + n = rec(0, (k, u) ↦ s u, n)`, cannot be derived for a variable `n : N`. -/
theorem leftZero_not_computed :
    ¬ Der True (tmEq [.nat] (.recN .zero (.succ (.var 0)) (.var 0)) (.var 0) .nat) := by
  intro h
  have W := closed_ins (κ := Cardinal.univ.{0, 1}) IsInaccessible.univ
  -- the value `0` of the copy `1` for the variable
  have := (sound (fun _ => W) h (fun _ => el 1 0) ⟨trivial, mem_Ns.2 ⟨1, 0, rfl⟩⟩).2
  have e : (∅ : ZFSet.{1}) = el 1 0 := by
    refine Eq.trans ?_ this
    exact (rS_el _ _ 1 0).symm
  exact absurd e.symm (by simp only [el]; exact pair_ne _ _)

end Arche.Lessons.TypesAndTruth.LeftZero
