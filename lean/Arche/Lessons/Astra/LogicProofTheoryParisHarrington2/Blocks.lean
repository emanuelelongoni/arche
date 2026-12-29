import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Compare

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Blocks
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Compare

variable {p n m N ℓ : ℕ}

abbrev Demand := Σ k : ℕ, Sym (k+1)

def answer (g : Demand) (u : ℕ) (v : Fin g.1 → ℕ) :=
  g.2.ev (Fin.cons u v) = 0

def first (g : Demand) (le : g.1 ≤ n) (v : Fin (2*n) → ℕ) (i : Fin g.1) :=
  v ⟨i.val,by omega⟩
def second (g : Demand) (le : g.1 ≤ n) (v : Fin (2*n) → ℕ) (i : Fin g.1) :=
  v ⟨n+i.val,by omega⟩

def diff (g : Demand) (le : g.1 ≤ n) (a : ℕ) (v : Fin (2*n) → ℕ) (u : ℕ) :=
  u < a ∧ ¬(answer g u (first g le v) ↔ answer g u (second g le v))

open Classical in
def test (g : Demand) (le : g.1 ≤ n) (a : ℕ) (v : Fin (2*n) → ℕ) :=
  if h : ∃ u, diff g le a v u then Nat.find h + 1 else 0

lemma bound (g : Demand) (le : g.1 ≤ n) (a : ℕ) (v : Fin (2*n) → ℕ) :
    test g le a v ≤ a := by
  classical
  unfold test
  split
  · rename_i h
    exact (Nat.find_spec h).1
  omega

lemma mismatch (g : Demand) (le : g.1 ≤ n) (a : ℕ) (v : Fin (2*n) → ℕ) {u : ℕ}
    (h : test g le a v = u + 1) : diff g le a v u := by
  classical
  unfold test at h
  split at h
  · rename_i e
    rw [← Nat.succ.inj h]
    exact Nat.find_spec e
  omega

lemma agree (g : Demand) (le : g.1 ≤ n) (a : ℕ) (v : Fin (2*n) → ℕ)
    (h : test g le a v = 0) {u : ℕ} (low : u < a) :
    answer g u (first g le v) ↔ answer g u (second g le v) := by
  classical
  by_contra ht
  have e : ∃ u, diff g le a v u := ⟨u,low,ht⟩
  rw [test,dite_eq_left e] at h
  omega

def join (A B : Fin n → ℕ) (i : Fin (2*n)) :=
  if hi : i.val < n then A ⟨i.val,hi⟩ else B ⟨i.val-n,by omega⟩

def before (A B : Fin n → ℕ) := ∀ i j, A i < B j

lemma sorted {A B : Fin n → ℕ} (a : StrictMono A) (b : StrictMono B) (ab : before A B) :
    StrictMono (join A B) := by
  intro i j ij
  unfold join
  split <;> split
  · exact a ij
  · exact ab _ _
  · omega
  apply b
  simp only [Fin.mk_lt_mk]
  omega

lemma between {A B : Fin n → ℕ} {a l : ℕ} (u : ∀ i, a < A i ∧ A i < l)
    (v : ∀ i, a < B i ∧ B i < l) : ∀ i, a < join A B i ∧ join A B i < l := by
  intro i
  unfold join
  split
  · exact u _
  exact v _

def part (g : Demand) (le : g.1 ≤ n) (h : ℕ → ℕ) (A : Fin n → ℕ) (i : Fin g.1) :=
  h (A ⟨i.val,by omega⟩)

lemma left (g : Demand) (le : g.1 ≤ n) (h : ℕ → ℕ) (A B : Fin n → ℕ) :
    first g le (h ∘ join A B) = part g le h A := by
  funext i
  simp [first,join,part,show i.val < n by omega]

lemma right (g : Demand) (le : g.1 ≤ n) (h : ℕ → ℕ) (A B : Fin n → ℕ) :
    second g le (h ∘ join A B) = part g le h B := by
  funext i
  simp [second,join,part]
variable {G : Fin p → Demand} {h : ℕ → ℕ} {le : ∀ j, (G j).1 ≤ n}

abbrev tests (G : Fin p → Demand) (le : ∀ j, (G j).1 ≤ n) : Tests p (2*n) :=
  fun j => test (G j) (le j)

/-- Compare the three pairs of successive blocks after the last named
constant. A positive common value would distinguish all three truth
values at the very same parameter. -/
theorem vanishes (reg : Regular (tests G le) h (ℓ+1+3*n) m N)
    (j : Fin p) (a : ℕ) (al : a ≤ ℓ) (v : Fin (2*n) → ℕ)
    (vi : StrictMono v) (vb : ∀ i, a < v i ∧ v i < ℓ+1+3*n) :
    test (G j) (le j) (h a) (h ∘ v) = 0 := by
  by_contra ht
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero ht
  let block (t : ℕ) (i : Fin n) := ℓ+1+t+i.val
  have bi (t : ℕ) : StrictMono (block t) := fun _ _ lt => Nat.add_lt_add_left lt _
  have bd (t : ℕ) (lim : t ≤ 2*n) : ∀ i, a < block t i ∧ block t i < ℓ+1+3*n := by
    intro i
    unfold block
    omega
  have different (s t : ℕ) (st : s+n ≤ t) (tn : t ≤ 2*n) :
      ¬ (answer (G j) u (part (G j) (le j) h (block s)) ↔
         answer (G j) u (part (G j) (le j) h (block t))) := by
    have sep : before (block s) (block t) := by
      intro i l
      unfold block
      omega
    have eq := reg.same j a (by omega) _ v (sorted (bi s) (bi t) sep) vi
      (between (bd s (by omega)) (bd t tn)) vb
    have ne := (mismatch (G j) (le j) _ _ (eq.trans hu)).2
    rwa [left,right] at ne
  have ab := different 0 n (by omega) (by omega)
  have bc := different n (2*n) (by omega) le_rfl
  have ac := different 0 (2*n) (by omega) le_rfl
  tauto

def pad (g : Demand) (_le : g.1 ≤ n) (ℓ : ℕ) (v : Fin g.1 → ℕ) (i : Fin n) :=
  if hi : i.val < g.1 then v ⟨i.val,hi⟩ else ℓ+1+i.val

/-- Fill unused places with indices just after ℓ, then use a fixed
last block. This includes symbols with no places beyond u. -/
lemma to_last (reg : Regular (tests G le) h (ℓ+1+3*n) m N)
    (j : Fin p) (a : ℕ) (al : a ≤ ℓ) (v : Fin (G j).1 → ℕ)
    (later : Later a v) (vb : ∀ i, v i ≤ ℓ) (u : ℕ) (low : u < h a) :
    answer (G j) u (h ∘ v) ↔
      answer (G j) u (part (G j) (le j) h (fun i => ℓ+1+2*n+i.val)) := by
  let A := pad (G j) (le j) ℓ v
  let C := fun i : Fin n => ℓ+1+2*n+i.val
  have ai : StrictMono A := by
    intro i t it
    unfold A pad
    split <;> split
    · exact later.1 it
    · exact (vb _).trans_lt (by omega)
    · omega
    omega
  have ci : StrictMono C := fun _ _ lt => Nat.add_lt_add_left lt _
  have bd (i : Fin n) : a < A i ∧ A i < ℓ+1+n := by
    unfold A pad
    split
    · exact ⟨later.2 _,(vb _).trans_lt (by omega)⟩
    omega
  have sep : before A C := by
    intro i t
    have := bd i
    unfold C
    omega
  have z := vanishes reg j a al _ (sorted ai ci sep) (between
    (fun i => ⟨(bd i).1,(bd i).2.trans_le (by omega)⟩) (by intro i; unfold C; omega))
  have ok := agree _ _ _ _ z low
  rw [left,right] at ok
  have eq : part (G j) (le j) h A = h ∘ v := by
    funext i
    simp [part,A,pad]
  rwa [eq] at ok

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Blocks
