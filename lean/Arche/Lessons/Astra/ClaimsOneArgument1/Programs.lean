import Mathlib.Computability.Halting

namespace Arche.Lessons.Astra.ClaimsOneArgument1.Programs

open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable Encodable

/-- The natural-number enumeration of Mathlib's partial recursive programs. -/
def p (e n : ℕ) : Part ℕ := eval (ofNat Code e) n

def Total (e : ℕ) := ∀ n, (p e n).Dom

theorem some_fill :
    (¬ ∃ v, Total v ∧ ∀ n a, a ∈ p n n → a+1 ∈ p v n) ∧
    (¬ ∃ v, (∀ n, 0 ∈ p v n ∨ 1 ∈ p v n) ∧
      (∀ n, 0 ∈ p n n → 1 ∈ p v n) ∧ (∀ n, 1 ∈ p n n → 0 ∈ p v n)) := by
  constructor
  · rintro ⟨v,ht,h⟩
    obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp (ht v)
    exact Nat.ne_of_lt (Nat.lt_succ_self a) (Part.mem_unique ha (h v a ha))
  · rintro ⟨v,ht,h,k⟩
    rcases ht v with ha|ha
    · exact Nat.zero_ne_one (Part.mem_unique ha (h v ha))
    · exact Nat.zero_ne_one (Part.mem_unique (k v ha) ha)

def Player (e : ℕ) : Prop := ∀ n, ∃ a < 3, a ∈ p e n

def Wins (e b : ℕ) : Prop :=
  ∃ a < 3, a ∈ p b e ∧ (a+1)%3 ∈ p e b

private def reply (a : ℕ) := (a+1)%3

private lemma reply_comp : Computable reply :=
  (Primrec.nat_mod.comp Primrec.succ (Primrec.const 3)).to_comp

/-- Read the opponent's number using a computable function of the input.
A constant function targets one chosen player, the identity targets each new opponent. -/
private lemma challenge (opponent : ℕ → ℕ) (h : Computable opponent) :
    ∃ e, ∀ n, p e n = Part.map reply (p (opponent n) e) := by
  have hr : Partrec₂ fun c : Code => fun n : ℕ =>
      Part.map reply (p (opponent n) (encode c)) := by
    have hu : Partrec fun z : Code × ℕ => p (opponent z.2) (encode z.1) :=
      eval_part.comp ((Computable.ofNat Code).comp (h.comp Computable.snd))
        (Computable.encode.comp Computable.fst)
    exact hu.map (reply_comp.comp Computable.snd).to₂
  obtain ⟨c,hc⟩ := fixed_point₂ hr
  exact ⟨encode c, fun n => by
    change eval (ofNat Code (encode c)) n = _
    rw [ofNat_encode,hc]⟩

private lemma wins_of_response {e b : ℕ} (hb : Player b)
    (h : p e b = Part.map reply (p b e)) : Wins e b := by
  obtain ⟨a,ha,hv⟩ := hb e
  refine ⟨a,ha,hv,?_⟩
  rw [h]
  exact (Part.mem_map_iff _).mpr ⟨a,hv,rfl⟩

theorem play :
    (∀ b, Player b → ∃ e, Player e ∧ Wins e b) ∧
    (∃ e, (∀ b, Player b → Wins e b) ∧ ¬(p e e).Dom ∧
      ∀ n a, a ∈ p e n → a < 3) := by
  constructor
  · intro b hb
    obtain ⟨e,he⟩ := challenge (fun _ => b) (Computable.const b)
    refine ⟨e,?_,wins_of_response hb (he b)⟩
    intro n
    obtain ⟨a,_,ha⟩ := hb e
    refine ⟨reply a,Nat.mod_lt _ (by decide),?_⟩
    rw [he]
    exact (Part.mem_map_iff _).mpr ⟨a,ha,rfl⟩
  · obtain ⟨e,he⟩ := challenge id Computable.id
    refine ⟨e,fun b hb => wins_of_response hb (he b),?_,?_⟩
    · intro h
      obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp h
      have h' : reply a ∈ p e e := by
        rw [he]
        exact (Part.mem_map_iff _).mpr ⟨a,ha,rfl⟩
      have := Part.mem_unique ha h'
      unfold reply at this
      omega
    · intro n a ha
      rw [he] at ha
      obtain ⟨b,_,rfl⟩ := (Part.mem_map_iff _).mp ha
      exact Nat.mod_lt _ (by decide)

private lemma program {f : ℕ → Part ℕ} (hf : Partrec f) : ∃ e, p e = f := by
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp hf)
  exact ⟨encode c, by funext n; simpa [p] using congrFun hc n⟩

/-- At stage (e,k), give e if the recognizer has accepted its totality sentence
within k steps. Otherwise pad the list with a fixed program returning zero. -/
private theorem padded {P : ℕ → Prop} (hp : REPred P) (sound : ∀ e, P e → Total e) :
    ∃ q : ℕ → ℕ, Computable q ∧ (∀ n, Total (q n)) ∧ (∀ e, P e → ∃ n, q n = e) := by
  let f (e : ℕ) := Part.assert (P e) fun _ => Part.some ()
  have hf : Partrec f := hp
  obtain ⟨r,hr⟩ := program (f := fun e => (f e).map (fun _ => e))
    (hf.map Computable.fst.to₂)
  have spec (e a : ℕ) : a ∈ p r e ↔ P e ∧ e = a := by
    simp [hr,f,Part.mem_map_iff,Part.mem_assert_iff]
  let d := encode (Code.const 0)
  have hd : Total d := by
    intro n
    simp [p,d,eval_const]
  let test (n : ℕ) := evaln n.unpair.2 (ofNat Code r) n.unpair.1
  have ct : Computable test :=
    primrec_evaln.to_comp.comp (((Computable.snd.comp Computable.unpair).pair
      (Computable.const (ofNat Code r))).pair (Computable.fst.comp Computable.unpair))
  refine ⟨fun n => (test n).getD d, ct.option_getD (Computable.const d),?_,?_⟩
  · intro n
    change Total ((test n).getD d)
    cases h : test n with
    | none => exact hd
    | some a =>
      have hh := (spec n.unpair.1 a).mp (evaln_sound (k := n.unpair.2) h)
      exact sound a (hh.2 ▸ hh.1)
  · intro e he
    obtain ⟨k,hk⟩ := evaln_complete.mp ((spec e e).mpr ⟨he,rfl⟩)
    refine ⟨Nat.pair e k,?_⟩
    simp only [test,Nat.unpair_pair]
    rw [show evaln k (ofNat Code r) e = some e from hk]
    rfl

/-- T is the recursively enumerable set of theorem codes. The computable syntax
map S sends e to the code of the assertion that program e always answers.
Only soundness on this one family of assertions is used. -/
theorem certain_answer (T : ℕ → Prop) (S : ℕ → ℕ) (ht : REPred T)
    (hs : Computable S) (sound : ∀ e, T (S e) → Total e) :
    ∃ v, Total v ∧ ¬ T (S v) := by
  have hp : REPred (fun e => T (S e)) := Partrec.comp ht hs
  obtain ⟨q,hq,htot,hlist⟩ := padded hp sound
  have hu : Partrec fun n => p (q n) n :=
    eval_part.comp ((Computable.ofNat Code).comp hq) Computable.id
  obtain ⟨v,hv⟩ := program (f := fun n => (p (q n) n).map Nat.succ)
    (hu.map (Computable.succ.comp Computable.snd).to₂)
  have always : Total v := by
    intro n
    rw [hv]
    exact htot n n
  refine ⟨v,always,?_⟩
  intro h
  obtain ⟨n,hn⟩ := hlist v h
  obtain ⟨a,ha⟩ := Part.dom_iff_mem.mp (always n)
  have hh : a+1 ∈ p v n := by
    rw [hv]
    change a+1 ∈ (p (q n) n).map Nat.succ
    rw [hn]
    exact (Part.mem_map_iff _).mpr ⟨a,ha,rfl⟩
  exact Nat.ne_of_lt (Nat.lt_succ_self a) (Part.mem_unique ha hh)

end Arche.Lessons.Astra.ClaimsOneArgument1.Programs
