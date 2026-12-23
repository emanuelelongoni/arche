import Mathlib
import Arche.Lessons.FiniteFourier.PrimeMinors
noncomputable section
open Finset ComplexConjugate
namespace Arche.Lessons.FiniteFourier.PrimeUncertainty
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

def supp (f : ZMod p → ℂ) := univ.filter (fun x => f x ≠ 0)
def ft (f : ZMod p → ℂ) (k : ZMod p) :=
  ∑ x, f x * ZMod.stdAddChar (-k * x)

lemma kernel (u v : ZMod p) : ZMod.stdAddChar (u*v) =
    (ZMod.stdAddChar (1 : ZMod p)) ^ (u.val*v.val) := by
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,Nat.cast_mul,mul_one,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

lemma primitive : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
  have e := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one,mul_one] at e
  rw [e]
  exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)

lemma uncertainty (f : ZMod p → ℂ) (hf : f ≠ 0) :
    p+1 ≤ #(supp f) + #(supp (ft f)) := by
  let A := supp f
  let B := (supp (ft f))ᶜ
  by_contra! h
  have le : #A ≤ #B := by
    unfold B A
    rw [card_compl,ZMod.card]; omega
  obtain ⟨S,_,hs,sz⟩ := exists_subsuperset_card_eq (empty_subset B) (by simp) le
  let a := A.equivFin.symm
  let b := S.equivFin.symm
  let e := (finCongr sz.symm).trans b
  let v : Fin #A → ℂ := fun i => f (a i)
  let M := Matrix.of fun i j : Fin #A =>
    ZMod.stdAddChar (-(e i).val * (a j).val)
  have det : M.det ≠ 0 := by
    unfold M
    simp_rw [kernel]
    exact PrimeMinors.minor _ primitive (fun i => -(e i).val) (fun j => (a j).val)
      (fun _ _ h => e.injective (Subtype.ext (neg_injective h)))
      (fun _ _ h => a.injective (Subtype.ext h))
  have eq (k : ZMod p) : ft f k =
      ∑ j : Fin #A, f (a j) * ZMod.stdAddChar (-k * (a j).val) := by
    unfold ft
    rw [← sum_filter_of_ne (p := fun x => f x ≠ 0) (by
      intro x _ ne z; simp [z] at ne)]
    change (∑ x ∈ A, f x * ZMod.stdAddChar (-k * x)) = _
    rw [sum_subtype A (fun x => Iff.rfl : ∀ x, x ∈ A ↔ x ∈ A)]
    exact (Fintype.sum_equiv a _ _ (fun j => rfl)).symm
  have zero : M.mulVec v = 0 := by
    funext i
    have hz : ft f (e i) = 0 := by
      have := hs (e i).property
      simpa [B,supp] using this
    rw [eq] at hz
    simpa [Matrix.mulVec,dotProduct,M,v,mul_comm] using hz
  have van := Matrix.eq_zero_of_mulVec_eq_zero det zero
  apply hf
  funext x
  by_cases hx : x ∈ A
  · obtain ⟨i,hi⟩ := a.surjective ⟨x,hx⟩
    have z := congrFun van i
    simpa [v,hi] using z
  simpa [A,supp] using hx

def extend (A : Finset (ZMod p)) (v : A → ℂ) (x : ZMod p) :=
  if h : x ∈ A then v ⟨x,h⟩ else 0

def constraints (A B : Finset (ZMod p)) : (A → ℂ) →ₗ[ℂ] (↥(Bᶜ) → ℂ) where
  toFun v k := ft (extend A v) k
  map_add' v w := by
    funext k
    simp [ft,extend,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split <;> simp [add_mul]
  map_smul' c v := by
    funext k
    simp [ft,extend,mul_sum]
    apply sum_congr rfl
    intro x _
    split <;> simp [mul_assoc]

lemma realize (A B : Finset (ZMod p)) (sz : #A+#B = p+1) :
    ∃ f : ZMod p → ℂ, supp f = A ∧ supp (ft f) = B := by
  have le := card_le_univ B
  rw [ZMod.card] at le
  have kn : (constraints A B).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [ZMod.card]
    omega
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kn
  let f := extend A v
  have nz : f ≠ 0 := by
    intro z
    apply nv
    funext x
    simpa [f,extend] using congrFun z x.val
  have sa : supp f ⊆ A := by
    intro x hx
    by_contra no
    simp [supp,f,extend,no] at hx
  have sb : supp (ft f) ⊆ B := by
    intro k hk
    by_contra no
    have z : ft f k = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨k,mem_compl.mpr no⟩
    exact (mem_filter.mp hk).2 z
  have := uncertainty f nz
  have := card_le_card sa
  have := card_le_card sb
  exact ⟨f,eq_of_subset_of_card_le sa (by omega),eq_of_subset_of_card_le sb (by omega)⟩

/-- ana.finfourier.prime-uncertainty.proof -/
theorem primeUncertainty (p : ℕ) [Fact p.Prime] :
    (∀ f : ZMod p → ℂ, f ≠ 0 → p+1 ≤ #(supp f)+#(supp (ft f))) ∧
    ∀ A B : Finset (ZMod p), A.Nonempty → B.Nonempty → #A+#B = p+1 →
      ∃ f : ZMod p → ℂ, supp f = A ∧ supp (ft f) = B :=
  ⟨uncertainty,fun A B _ _ => realize A B⟩

