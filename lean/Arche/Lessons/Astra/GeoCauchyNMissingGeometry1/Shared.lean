import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Complete
import Arche.Lessons.GeoCauchy.Count
import Arche.Lessons.GeoCauchy.FourChanges


namespace Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Shared

open Arche.Lessons.GeoCauchy.Shared
open Arche.Lessons.Polytopes.Shared
open Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening
open Arche.Lessons.GeoCauchy
open Equiv
noncomputable section

variable {P : Set E}

abbrev Dart (P : Set E) := (edgeGraph P).Dart

def rev (P : Set E) : Perm (Dart P) where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

def dart {x : Vert P} (A : Fan x) (i : ℕ) (hi : i < A.n) : Dart P :=
  ⟨(x,A.e i),A.adj i hi⟩

theorem inj {x : Vert P} (A : Fan x) {i j : ℕ} (hi : i < A.n) (hj : j < A.n)
    (e : A.e i = A.e j) : i = j := by
  have hn := A.three
  have a := A.only i hi j hj (by rw [← e]; exact (A.facets i hi).2.2.1)
  have b := A.only j hj i hi (by rw [e]; exact (A.facets j hj).2.2.1)
  unfold nxt at a b
  split_ifs at * <;> omega

variable (D : ∀ x : Vert P, Fan x)

def ix (a : Dart P) : ℕ := ((D a.fst).covers a.snd a.adj).choose

theorem bound (a : Dart P) : ix D a < (D a.fst).n :=
  ((D a.fst).covers a.snd a.adj).choose_spec.1

theorem at_ix (a : Dart P) : (D a.fst).e (ix D a) = a.snd :=
  ((D a.fst).covers a.snd a.adj).choose_spec.2

theorem repr_dart (a : Dart P) : dart (D a.fst) _ (bound D a) = a :=
  SimpleGraph.Dart.ext _ _ (Prod.ext rfl (at_ix D a))

theorem cases_dart (a : Dart P) : ∃ x i hi, a = dart (D x) i hi :=
  ⟨_,_,_,(repr_dart D a).symm⟩

theorem ix_dart (x : Vert P) (i : ℕ) (hi : i < (D x).n) :
    ix D (dart (D x) i hi) = i :=
  inj (D x) (bound D _) hi (at_ix D (dart (D x) i hi))

theorem nl {i n : ℕ} (hi : i < n) : nxt n i < n := by unfold nxt; split <;> omega
theorem pl {i n : ℕ} (hi : i < n) : prv n i < n := by unfold prv; split <;> omega

def forward (a : Dart P) : Dart P := dart (D a.fst) _ (nl (bound D a))
def back (a : Dart P) : Dart P := dart (D a.fst) _ (pl (bound D a))

theorem fwd (x : Vert P) (i : ℕ) (hi : i < (D x).n) :
    forward D (dart (D x) i hi) = dart (D x) _ (nl hi) := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (congrArg ((D x).e ∘ nxt (D x).n) (ix_dart D x i hi))

theorem bwd (x : Vert P) (i : ℕ) (hi : i < (D x).n) :
    back D (dart (D x) i hi) = dart (D x) _ (pl hi) := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (congrArg ((D x).e ∘ prv (D x).n) (ix_dart D x i hi))

def rot : Perm (Dart P) where
  toFun := forward D
  invFun := back D
  left_inv := by
    intro a
    obtain ⟨x,i,hi,rfl⟩ := cases_dart D a
    rw [fwd,bwd]
    have e : prv (D x).n (nxt (D x).n i) = i := by unfold nxt; split <;> simp [prv]; omega
    exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (congrArg (D x).e e))
  right_inv := by
    intro a
    obtain ⟨x,i,hi,rfl⟩ := cases_dart D a
    rw [bwd,fwd]
    have e : nxt (D x).n (prv (D x).n i) = i := by unfold nxt prv; split_ifs <;> omega
    exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (congrArg (D x).e e))

theorem rot_dart (x : Vert P) (i : ℕ) (hi : i < (D x).n) :
    rot D (dart (D x) i hi) = dart (D x) _ (nl hi) := fwd D x i hi

theorem power (x : Vert P) (i : ℕ) (hi : i < (D x).n) (k : ℕ) :
    ((rot D)^k) (dart (D x) i hi) =
      dart (D x) _ (Nat.mod_lt (i+k) (show 0 < (D x).n by omega)) := by
  induction k with
  | zero =>
    rw [pow_zero,Perm.one_apply]
    exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (congrArg (D x).e (Nat.mod_eq_of_lt hi).symm))
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,ih,rot_dart]
    apply SimpleGraph.Dart.ext
    refine Prod.ext rfl ?_
    apply congrArg (D x).e
    change nxt (D x).n ((i+k) % (D x).n) = (i+k+1) % (D x).n
    rw [← Nat.mod_add_mod (i+k) (D x).n 1]
    have := Nat.mod_lt (i+k) (show 0 < (D x).n by omega)
    unfold nxt
    split
    · rw [‹_ + 1 = _›,Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem cycle [Finite (Vert P)] (a b : Dart P) : (rot D).SameCycle a b ↔ a.fst = b.fst := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    obtain ⟨x,i,hi,rfl⟩ := cases_dart D a
    rw [power]; rfl
  · have aux (a : Dart P) : (rot D).SameCycle
        (dart (D a.fst) 0 (by have := (D a.fst).three; omega)) a := by
      refine ⟨(ix D a : ℤ),?_⟩
      rw [zpow_natCast,power]
      exact SimpleGraph.Dart.ext _ _ (Prod.ext rfl (by
        change (D a.fst).e ((0 + ix D a) % (D a.fst).n) = a.snd
        rw [zero_add,Nat.mod_eq_of_lt (bound D a),at_ix]))
    intro e
    let first := fun x => dart (D x) 0 (by have := (D x).three; omega)
    have q : (rot D).SameCycle (first a.fst) a := aux a
    rw [e] at q
    exact q.symm.trans (aux b)

end

end Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Shared
