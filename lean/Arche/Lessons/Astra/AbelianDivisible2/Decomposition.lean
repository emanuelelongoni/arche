import Arche.Lessons.Astra.AbelianDivisible2.Shared

noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Decomposition
open Shared Function
open Arche.Lessons.Astra.AbelianDivisible1.Prufer
open Arche.Lessons.Astra.AbelianDivisible1.Shared
open scoped Classical DirectSum
universe u
variable {J J' D : Type u} [AddCommGroup D] {I I' : Nat.Primes → Type u}

def assemble (a : J ≃ J') (b : ∀ p, I p ≃ I' p) : Model J I ≃+ Model J' I' :=
  (Finsupp.domCongr a).prodCongr (DFinsupp.mapRange.addEquiv
    (β₁ := Block I) (β₂ := Block I') (fun p => Finsupp.domCongr (b p)))

/-- The rational indices sit over none and each Prüfer family over its prime. -/
def Ind (J : Type u) (I : Nat.Primes → Type u) : Option Nat.Primes → Type u
  | none => J
  | some p => I p

def Term : Option Nat.Primes → Type
  | none => ℚ
  | some p => ↥(P p.val)

instance termGroup (i : Option Nat.Primes) : AddCommGroup (Term i) :=
  match i with
  | none => inferInstanceAs (AddCommGroup ℚ)
  | some p => inferInstanceAs (AddCommGroup (P p.val))

abbrev Idx (J : Type u) (I : Nat.Primes → Type u) := Σ i, Ind J I i
abbrev Flat (J : Type u) (I : Nat.Primes → Type u) :=
  ⨁ i : Idx J I, Term i.1

def flatten (J : Type u) (I : Nat.Primes → Type u) : Flat J I ≃+ Model J I :=
  let c := DirectSum.sigmaCurryEquiv (δ := fun i (_ : Ind J I i) => Term i)
  let d := DFinsupp.mapRange.addEquiv
    (β₁ := fun i => ⨁ _ : Ind J I i, Term i)
    (β₂ := fun i => Ind J I i →₀ Term i)
    (fun _ => (finsuppLequivDFinsupp ℤ).symm.toAddEquiv)
  (c.trans d).trans (DirectSum.addEquivProdDirectSum (α := fun i => Ind J I i →₀ Term i))

open Arche.Lessons.Astra.AbelianDivisible1 in
theorem divisible (J : Type u) (I : Nat.Primes → Type u) : Divisible (Model J I) := by
  apply Closure.image (flatten J I).toAddMonoidHom (flatten J I).surjective
  refine (Closure.sum (fun i : Idx J I => Term i.1)).mpr ?_
  rintro ⟨_|p,j⟩
  · change Divisible ℚ
    intro n hn x
    refine ⟨x / n, ?_⟩
    change n • (x / n) = x
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  exact divP p.val p.property

section internal
variable {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)] [DecidableEq ι]

def summandMap (f : (⨁ i, A i) ≃+ D) (i : ι) : A i →+ D :=
  f.toAddMonoidHom.comp (DirectSum.of A i)

def summand (f : (⨁ i, A i) ≃+ D) (i : ι) : AddSubgroup D :=
  (summandMap f i).range

def summandEquiv (f : (⨁ i, A i) ≃+ D) (i : ι) : A i ≃+ summand f i :=
  AddEquiv.ofBijective (summandMap f i).rangeRestrict
    ⟨fun _ _ h => DirectSum.of_injective i (f.injective (congrArg Subtype.val h)),
      fun y => by obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩

/-- Adding the actual subgroup elements is the original equivalence
after expressing each term in its range. -/
theorem internal (f : (⨁ i, A i) ≃+ D) :
    Bijective (DirectSum.coeAddMonoidHom (summand f)) := by
  let t : (⨁ i, A i) ≃+ (⨁ i, ↥(summand f i)) :=
    DFinsupp.mapRange.addEquiv (β₁ := A) (β₂ := fun i => ↥(summand f i)) (summandEquiv f)
  have eq : (DirectSum.coeAddMonoidHom (summand f)).comp t.toAddMonoidHom = f.toAddMonoidHom := by
    apply DirectSum.addHom_ext
    intro i x
    have he : t (DirectSum.of A i x) =
        DirectSum.of (fun j => ↥(summand f j)) i (summandEquiv f i x) := by
      change DFinsupp.mapRange (fun j y => summandEquiv f j y) (fun j => map_zero _) (DFinsupp.single i x) = _
      rw [DFinsupp.mapRange_single]
      rfl
    rw [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,he,DirectSum.coeAddMonoidHom,
      DirectSum.toAddMonoid_of]
    rfl
  have he (y : ⨁ i, ↥(summand f i)) :
      DirectSum.coeAddMonoidHom (summand f) y = (t.symm.trans f) y := by
    obtain ⟨x,rfl⟩ := t.surjective y
    rw [AddEquiv.trans_apply,t.symm_apply_apply]
    exact DFunLike.congr_fun eq x
  exact (show ⇑(DirectSum.coeAddMonoidHom (summand f)) = ⇑(t.symm.trans f) from funext he).symm ▸
    (t.symm.trans f).bijective
end internal

theorem realize (e : D ≃+ Model J I) :
    ∃ H : Idx J I → AddSubgroup D, Bijective (DirectSum.coeAddMonoidHom H) ∧
      (∀ j : J, Nonempty (ℚ ≃+ H ⟨none,j⟩)) ∧
      (∀ (p : Nat.Primes) (i : I p), Nonempty ((P p.val) ≃+ H ⟨some p,i⟩)) := by
  let f := (flatten J I).trans e.symm
  exact ⟨summand f,internal f,fun j => ⟨summandEquiv f ⟨none,j⟩⟩,
    fun p i => ⟨summandEquiv f ⟨some p,i⟩⟩⟩

theorem from_internal (H : Idx J I → AddSubgroup D) (h : Bijective (DirectSum.coeAddMonoidHom H))
    (hJ : ∀ j : J, Nonempty (ℚ ≃+ H ⟨none,j⟩))
    (hI : ∀ (p : Nat.Primes) (i : I p), Nonempty ((P p.val) ≃+ H ⟨some p,i⟩)) :
    Nonempty (D ≃+ Model J I) := by
  have g (i : Idx J I) : Nonempty (Term i.1 ≃+ H i) := by
    rcases i with ⟨_|p,j⟩
    · exact hJ j
    · exact hI p j
  let t : Flat J I ≃+ (⨁ i, ↥(H i)) :=
    DFinsupp.mapRange.addEquiv (β₁ := fun i : Idx J I => Term i.1) (β₂ := fun i => ↥(H i))
      (fun i => (g i).some)
  exact ⟨(AddEquiv.ofBijective (DirectSum.coeAddMonoidHom H) h).symm.trans
    (t.symm.trans (flatten J I))⟩

end Arche.Lessons.Astra.AbelianDivisible2.Decomposition
