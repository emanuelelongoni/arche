import Mathlib

namespace Arche.Lessons.Automata.FalsePumping

inductive Letter where
  | a | b | c
deriving DecidableEq

open Letter List

def block (i j k : ℕ) := replicate i a ++ replicate j b ++ replicate k c

def L : Language Letter := {w | ∃ i j k, w = block i j k ∧ (i = 1 → j = k)}

def pumps (w : List Letter) : Prop :=
  ∃ x y z, w = x ++ y ++ z ∧ (x ++ y).length ≤ 2 ∧ y ≠ [] ∧
    ∀ n, x ++ (replicate n y).flatten ++ z ∈ L

lemma copies (n d : ℕ) (s : Letter) :
    (replicate n (replicate d s)).flatten = replicate (n*d) s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ, flatten_cons, ih, Nat.succ_mul, Nat.add_comm, replicate_add]

lemma initial (d : ℕ) (s : Letter) (z : List Letter) (lo : 0 < d) (hi : d ≤ 2)
    (h : ∀ n, replicate (n*d) s ++ z ∈ L) : pumps (replicate d s ++ z) := by
  refine ⟨[],replicate d s,z,rfl,by simpa,?_,?_⟩
  · intro e
    simpa [lo.ne'] using congrArg List.length e
  · intro n
    rw [nil_append,copies]
    exact h n

lemma pumpA (d i j k : ℕ) (lo : 0 < d) (hi : d ≤ 2)
    (h : ∀ n : ℕ, n*d+i = 1 → j = k) : pumps (block (d+i) j k) := by
  unfold block
  rw [replicate_add, append_assoc, append_assoc]
  apply initial d a _ lo hi
  intro n
  exact ⟨n*d+i,j,k,by simp [block,replicate_add,-replicate_append_replicate],h n⟩

lemma pump (w) (hw : w ∈ L) (len : 2 ≤ w.length) : pumps w := by
  obtain ⟨i,j,k,rfl,h⟩ := hw
  match i with
  | 1 => exact pumpA 1 0 j k (by decide) (by decide) fun _ _ => h rfl
  | 2 => exact pumpA 2 0 j k (by decide) (by decide) fun _ _ => by omega
  | i+3 =>
    rw [show i+3 = 1+(i+2) by omega]
    exact pumpA 1 (i+2) j k (by decide) (by decide) fun _ _ => by omega
  | 0 =>
    cases j with
    | succ j =>
      change pumps ((b :: replicate j b) ++ replicate k c)
      apply initial 1 b (replicate j b ++ replicate k c) (by decide) (by decide)
      exact fun n => ⟨0,n*1+j,k,by simp [block,replicate_add,-replicate_append_replicate],by simp⟩
    | zero =>
      cases k with
      | zero => simp [block] at len
      | succ k =>
        apply initial 1 c (replicate k c) (by decide) (by decide)
        exact fun n => ⟨0,0,n*1+k,by simp [block,replicate_add,-replicate_append_replicate],by simp⟩

def residual (n : ℕ) : Language Letter := {w | (a :: replicate n b) ++ w ∈ L}

lemma test (m n) : replicate m c ∈ residual n ↔ m = n := by
  constructor
  · rintro ⟨i,j,k,e,h⟩
    have ha := congrArg (List.count a) e
    have hb := congrArg (List.count b) e
    have hc := congrArg (List.count c) e
    simp [block,count_replicate] at ha hb hc
    exact hc.trans ((h ha.symm).symm.trans hb.symm)
  · rintro rfl
    exact ⟨1,m,m,rfl,fun _ => rfl⟩

/-- logic.automata.false-pumping.witness. Two letters suffice but the
residuals following one a and arbitrarily many b's are distinct. -/
theorem cert : (∀ w ∈ L, 2 ≤ w.length → pumps w) ∧ ¬ L.IsRegular := by
  refine ⟨pump,?_⟩
  have distinct : Function.Injective residual := by
    intro m n e
    exact (test m n).mp (e ▸ (test m m).mpr rfl)
  rintro ⟨Q,fin,D,eq⟩
  have futures (n) : residual n = D.acceptsFrom (D.eval (a :: replicate n b)) := by
    apply Language.ext
    intro w
    change (a :: replicate n b) ++ w ∈ L ↔ _
    rw [← eq, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    rfl
  have inj : Function.Injective (fun n => D.eval (a :: replicate n b)) := by
    intro m n e
    exact distinct ((futures m).trans ((congrArg D.acceptsFrom e).trans (futures n).symm))
  have : Finite ℕ := Finite.of_injective _ inj
  exact not_finite ℕ

end Arche.Lessons.Automata.FalsePumping
