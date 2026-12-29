import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Packed
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Prenex

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Bounded
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

open Closure Coding Facts Packed Prenex
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Matrix

variable {M : Str X} {h : ℕ → X} {i j : ℕ}

def run (i k : ℕ) : Vec ℕ k := fun l => i + 1 + l.val

lemma run_later (i k : ℕ) : Later i (run i k) := by
  constructor
  · intro a b p
    exact Nat.add_lt_add_left p _
  · intro l; unfold run; omega

lemma after_one (a : Vec ℕ (k+1)) (l : Later i a) : i < a 0 := l.2 _

lemma prepend {a : Vec ℕ k} (lo : i < j) (p : Later j a) : Later i (Fin.cons j a) := by
  constructor
  · intro x y
    refine Fin.cases ?_ (fun u => ?_) x
    · refine Fin.cases ?_ (fun v => ?_) y
      · exact fun q => (lt_irrefl _ q).elim
      · intro _; simp only [Fin.cons_zero,Fin.cons_succ]; exact p.2 v
    · refine Fin.cases ?_ (fun v => ?_) y
      · intro q; exact (Fin.not_lt_zero _ q).elim
      · intro q; simp only [Fin.cons_succ]; exact p.1 (Fin.succ_lt_succ_iff.mp q)
  · intro x
    refine Fin.cases ?_ (fun u => ?_) x
    · simp only [Fin.cons_zero]; exact lo
    · simp only [Fin.cons_succ]; exact lo.trans (p.2 _)

lemma prepend_run (lo : i < j) (p : j ≤ n) (k : ℕ) :
    Later i (Fin.cons j (run n k)) :=
  prepend lo ⟨(run_later _ _).1,fun v => p.trans_lt ((run_later _ _).2 v)⟩

lemma cons_map (h : ℕ → X) (j : ℕ) (a : Vec ℕ k) :
    h ∘ Fin.cons j a = Fin.cons (h j) (h ∘ a) := by
  funext u; refine Fin.cases ?_ (fun v => ?_) u <;> simp

/-- A zero test using exactly k later markers. -/
def Reads (M : Str X) (h : ℕ → X) (k : ℕ) (P : Vec (M.Segment h) n → Prop) : Prop :=
  ∃ g : Sym (k+1), ∀ (a : Vec (M.Segment h) n) (i : ℕ), M.lt (code M (up a)) (h i) →
    ∀ z : Vec ℕ k, Later i z → (P a ↔ holds M g (h ∘ z) (code M (up a)))

lemma Reads.neg (t : M.Arithmetic) {P : Vec (M.Segment h) n → Prop} (p : Reads M h k P) :
    Reads M h k (fun a => ¬ P a) := by
  obtain ⟨g,e⟩ := p
  obtain ⟨f,w⟩ := prefix_neg t g
  exact ⟨f,fun a i ha z hz => (not_congr (e a i ha z hz)).trans (w _ _).symm⟩

lemma Reads.change {P Q : Vec (M.Segment h) n → Prop} (p : Reads M h k P)
    (e : ∀ a, P a ↔ Q a) : Reads M h k Q := by
  obtain ⟨g,u⟩ := p
  exact ⟨g,fun a i ha z hz => (e a).symm.trans (u a i ha z hz)⟩

lemma reads_matrix (t : M.Arithmetic) (c : M.Closed (M.Segment h)) {A : Form n}
    (q : QF A) : Reads M h 0 (fun a => (M.restrict c).sat a A) := by
  obtain ⟨f,e⟩ := matrix t q
  refine ⟨f,fun a i _ z _ => ?_⟩
  simp only [same c a q,holds,e,Fin.cons_zero,read_code t]

variable [LinearOrder X]

/-- Step 3. In the reverse direction choose the tail of the marker list
*before* extracting the witness. Monotonicity of pairing then gives a
uniform bound for the code of every possible witness. -/
theorem exists_step (t : M.Arithmetic) (o : Matches M) (s : Sequence M h)
    (c : M.Closed (M.Segment h)) {P : Vec (M.Segment h) (n+1) → Prop}
    (p : Reads M h k P) : Reads M h (k+1) (fun a => ∃ x, P (Fin.snoc a x)) := by
  obtain ⟨g,e⟩ := p
  obtain ⟨f,w⟩ := search t g
  refine ⟨f,fun a i ha z hz => ?_⟩
  let u := code M (up a)
  have mem : u ∈ M.Segment h := code_mem c _ (fun j => (a j).property)
  have independence (r : Vec ℕ (k+1)) (l : Later i r) :
      holds M f (h ∘ z) u ↔ holds M f (h ∘ r) u := s.same f z r u ha hz l
  have tail (x : M.Segment h) (d : ℕ) (b : pair M x.val u < h d) :
      P (Fin.snoc a x) ↔ holds M g (h ∘ run d k) (pair M x.val u) := by
    have q := e (Fin.snoc a x) d
    rw [up_snoc,code_snoc] at q
    exact q ((o _ _).mpr b) _ (run_later d k)
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨j,ij,bj⟩ := reaches o s x.property i
    obtain ⟨d,jd,bd⟩ := reaches o s (pair_mem c x.property mem) j
    apply (independence _ (prepend_run ij jd.le k)).mpr
    rw [cons_map,w]
    exact ⟨x.val,(o _ _).mpr bj,(tail x d bd).mp hx⟩
  · intro test
    let j := z 0
    obtain ⟨d,jd,bd⟩ := reaches o s (pair_mem c (member s j) mem) j
    have q := (independence _ (prepend_run (after_one z hz) jd.le k)).mp test
    rw [cons_map,w] at q
    obtain ⟨b,hb,qb⟩ := q
    let x : M.Segment h := ⟨b,j,hb⟩
    have bn : pair M x.val u < h d :=
      ((pair_strict t o u) ((o _ _).mp hb)).trans bd
    exact ⟨x,(tail x d bn).mpr qb⟩

theorem bounded (t : M.Arithmetic) (o : Matches M) (s : Sequence M h)
    (c : M.Closed (M.Segment h)) {A : Form n} (p : InFront k A) :
    Reads M h k (fun a => (M.restrict c).sat a A) := by
  induction p with
  | matrix q => exact reads_matrix t c q
  | ex _ ih => exact exists_step t o s c ih
  | all _ ih =>
    refine ((exists_step t o s c (ih.neg t)).neg t).change ?_
    intro a; simp [Str.sat]

theorem formula (t : M.Arithmetic) (o : Matches M) (s : Sequence M h)
    (c : M.Closed (M.Segment h)) (A : Form n) :
    ∃ k, Reads M h k (fun a => (M.restrict c).sat a A) := by
  obtain ⟨k,B,v,e⟩ := Prenex.normalize (M.restrict c) A
  exact ⟨k,(bounded t o s c v).change e⟩

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Bounded
