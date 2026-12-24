import Mathlib
import Arche.Lessons.Operator.Coprime
noncomputable section
open Polynomial Module LinearMap Finset
namespace Arche.Lessons.Operator.Commutant
open Coprime
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (T : End K V) (v : V)

def Cyclic := Submodule.span K (Set.range fun n : ℕ => (T^n) v) = ⊤

lemma represent (h : Cyclic T v) (x : V) : ∃ f : K[X], aeval T f v = x := by
  have hx : x ∈ Submodule.span K (Set.range fun n : ℕ => (T^n) v) := by
    rw [show _ = ⊤ from h]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n,rfl⟩ := hy
    exact ⟨X^n, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨p,rfl⟩ := hy
    obtain ⟨q,rfl⟩ := hz
    exact ⟨p+q, by simp⟩
  | smul a y _ hy =>
    obtain ⟨p,rfl⟩ := hy
    exact ⟨C a*p, by simp [Algebra.algebraMap_eq_smul_one]⟩

lemma polynomials (f g : K[X]) : Commute (aeval T f) (aeval T g) :=
  (Commute.all f g).map (aeval T)

/-- lin.operator.commutant.proof -/
theorem commutant (h : Cyclic T v) :
    (∀ S : End K V, Commute S T → ∃ f : K[X], S = aeval T f) ∧
    ∀ S R : End K V, Commute S T → Commute R T → Commute S R := by
  have step (S : End K V) (hs : Commute S T) : ∃ f : K[X], S = aeval T f := by
    obtain ⟨f,hf⟩ := represent T v h (S v)
    refine ⟨f, LinearMap.ext fun x => ?_⟩
    obtain ⟨g,rfl⟩ := represent T v h x
    rw [← mul_apply_eq_comp, (polyComm T hs g).eq, mul_apply_eq_comp, ← hf,
      ← mul_apply_eq_comp, (polynomials T g f).eq, mul_apply_eq_comp]
  refine ⟨step, ?_⟩
  intro S R hs hr
  obtain ⟨f,rfl⟩ := step S hs
  obtain ⟨g,rfl⟩ := step R hr
  exact polynomials T f g

def shift (K : Type*) [Field K] : End K (K × K) where
  toFun x := (x.2,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma atIdentity (f : K[X]) (x : K × K) :
    aeval (1 : End K (K × K)) f x = f.eval 1 • x :=
  End.aeval_apply_of_mem_apply_eq_smul (by simp)

lemma noCyclic (x : K × K) : ¬ Cyclic (1 : End K (K × K)) x := by
  intro h
  have line (y : K × K) : ∃ a : K, a • x = y := by
    obtain ⟨f,hf⟩ := represent _ x h y
    exact ⟨_,(atIdentity f x).symm.trans hf⟩
  obtain ⟨a,ha⟩ := line (1,0)
  obtain ⟨b,hb⟩ := line (0,1)
  have both := smul_comm a b x
  rw [ha,hb] at both
  have az := congrArg Prod.snd both
  simp at az
  have bad := congrArg Prod.fst ha
  simp [az] at bad

/-- lin.operator.false-commutant.witness -/
theorem witness (K : Type*) [Field K] :
    Commute (shift K) 1 ∧
    (∀ f : K[X], aeval (1 : End K (K × K)) f = f.eval 1 • (1 : End K (K × K))) ∧
    (∀ f : K[X], shift K ≠ aeval (1 : End K (K × K)) f) ∧
    ∀ x : K × K, ¬ Cyclic (1 : End K (K × K)) x := by
  refine ⟨Commute.one_right _, fun f => LinearMap.ext (atIdentity f), ?_, noCyclic⟩
  intro f eq
  have bad := DFunLike.congr_fun eq (0,1)
  rw [atIdentity] at bad
  simp [shift] at bad
