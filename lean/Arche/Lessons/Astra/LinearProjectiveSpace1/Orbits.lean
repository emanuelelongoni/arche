import Arche.Lessons.Astra.LinearProjectiveSpace1.Triples
import Arche.Lessons.Astra.LinearProjectiveSpace1.Space
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Orbits
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix MulAction Projectivization
variable {F : Type*} [Field F] {n : ℕ}
local notation "V" => (Fin n → F)
local notation "P" => ℙ F V

open Triples
open scoped Classical
noncomputable section
local notation "T" => (Fin 3 ↪ P)
local notation "D" => (Fin 2 ↪ P)

def line (d : D) : Set P :=
  {x | x.rep ∈ Submodule.span F {(d 0).rep,(d 1).rep}}

def choices (d : D) : Set P := line d \ {d 0,d 1}

def first (t : T) : D := ⟨fun i => t i.castSucc, t.injective.comp (Fin.castSucc_injective _)⟩

def entries (t : {x : T // collinear x}) : Σ d : D, choices d :=
  ⟨first t.val,t.val 2,(collinear_iff _).mp t.property,by
    change t.val 2 ∉ ({t.val 0,t.val 1} : Set P)
    simp [t.val.injective.eq_iff]⟩

lemma same {a b : D} {u : choices a} {v : choices b}
    (h : a = b) (e : u.val = v.val) : HEq u v := by
  subst b
  exact heq_of_eq (Subtype.ext e)

lemma bij : Function.Bijective (entries (n := n) (F := F)) := by
  constructor
  · intro x y h
    have e := congrArg Sigma.fst h
    have he := congrArg (fun r : Σ d : D, choices d => r.snd.val) h
    apply Subtype.ext
    ext i
    fin_cases i
    · exact DFunLike.congr_fun e 0
    · exact DFunLike.congr_fun e 1
    · exact he
  · rintro ⟨d,z,hz,h⟩
    have hab : d 0 ≠ d 1 := d.injective.ne (by decide)
    have hza : z ≠ d 0 := fun e => h (Or.inl e)
    have hzb : z ≠ d 1 := fun e => h (Or.inr e)
    let t : T := ⟨![d 0,d 1,z],by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hab,hab.symm,hza,hza.symm,hzb,hzb.symm]⟩
    refine ⟨⟨t,(collinear_iff t).mpr hz⟩,?_⟩
    have e : first t = d := by ext i; fin_cases i <;> rfl
    apply Sigma.ext e
    exact same e rfl

lemma count [Finite F] (d : D) : Nat.card (choices d) = Nat.card F - 1 := by
  have : Finite P := Hyperplanes.finite_point
  let L : Space.Line n F := ⟨Submodule.span F {(d 0).rep,(d 1).rep},
    Triples.dim _ _ (linearIndependent_pair_iff_ne.mpr (d.injective.ne (by decide)))⟩
  have eq : line d = {x : P | x.submodule ≤ L.val} := by
    ext x
    have h := submodule_mk (K := F) x.rep x.rep_ne_zero
    rw [mk_rep] at h
    change x ∈ line d ↔ x.submodule ≤ L.val
    rw [h,Submodule.span_singleton_le_iff_mem]
    rfl
  have size : (line d).ncard = Nat.card F + 1 := by rw [eq]; exact Space.count_l L
  have le : ({d 0,d 1} : Set P) ⊆ line d := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,line,Set.mem_ofPred_eq]
    constructor <;> apply Submodule.subset_span <;> simp
  change (line d \ {d 0,d 1}).ncard = _
  rw [Set.ncard_sdiff le,Set.ncard_pair (d.injective.ne (by decide)),size]
  omega

lemma totals [Finite F] :
    let q := Nat.card F
    let N := (q^n - 1) / (q - 1)
    Nat.card {x : T // collinear x} = N*(N-1)*(q-1) ∧
      Nat.card {x : T // ¬ collinear x} = N*(N-1)*(N-q-1) := by
  have : Finite P := Hyperplanes.finite_point
  let := Fintype.ofFinite P
  let q := Nat.card F
  let N := Nat.card P
  have hd : Nat.card D = N*(N-1) := by
    simp [N,Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Nat.descFactorial,mul_comm]
  have ht : Nat.card T = N*(N-1)*(N-2) := by
    simp [N,Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Nat.descFactorial]
    ring
  have he : Nat.card {x : T // collinear x} = N*(N-1)*(q-1) := by
    rw [Nat.card_congr (Equiv.ofBijective entries bij),Nat.card_sigma,
      Finset.sum_congr rfl (fun i _ => count i),Finset.sum_const,Finset.card_univ,
      smul_eq_mul,← Nat.card_eq_fintype_card,hd]
  have hN : N = (q^n - 1)/(q-1) := by
    simpa [N,q] using Space.count (F := F) V
  dsimp only
  rw [← hN]
  refine ⟨he,?_⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,ht,he,← Nat.mul_sub]
  have hq : 1 < q := Finite.one_lt_card
  rw [show N-2-(q-1) = N-q-1 by omega]

theorem certificate (hn : 3 ≤ n) :
    (∃ x : T, collinear x) ∧ (∃ x : T, ¬ collinear x) ∧
    Two (F := F) (n := n) SL(n,F) ∧
    Two (F := F) (n := n) (GL (Fin n) F) ∧
    Two (F := F) (n := n) PSL(n,F) ∧
    Two (F := F) (n := n) PGL(Fin n,F) ∧
    (Finite F →
      let q := Nat.card F
      let N := (q^n - 1) / (q - 1)
      Nat.card {x : T // collinear x} = N*(N-1)*(q-1) ∧
      Nat.card {x : T // ¬ collinear x} = N*(N-1)*(N-q-1)) := by
  obtain ⟨a,b,c,d,e,f⟩ := Triples.certificate (F := F) hn
  exact ⟨a,b,c,d,e,f,fun _ => totals⟩

end
end Arche.Lessons.Astra.LinearProjectiveSpace1.Orbits
