import Mathlib

noncomputable section
open Module Module.End Finset ComplexConjugate
open scoped InnerProductSpace

namespace Arche.Lessons.FiniteFourier.Basis

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def pull (φ : G →+ H) : AddChar H ℂ →+ AddChar G ℂ where
  toFun χ := χ.compAddMonoidHom φ
  map_zero' := rfl
  map_add' _ _ := rfl

/-- ana.finfourier.bidual-natural.proof -/
theorem natural (φ : G →+ H) :
    (pull (pull φ)).comp AddChar.doubleDualEmb =
      (AddChar.doubleDualEmb (M := ℂ)).comp φ := by
  ext g ψ
  rfl

def shift (a : G) : End ℂ (G → ℂ) where
  toFun f x := f (x + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eigen (χ : AddChar G ℂ) (a : G) : shift a χ = χ a • (χ : G → ℂ) := by
  funext x
  exact (χ.map_add_eq_mul x a).trans (mul_comm ..)

lemma common (f : G → ℂ) (hf : f ≠ 0) :
    (∃ l : G → ℂ, ∀ a, shift a f = l a • f) ↔
      ∃ χ : AddChar G ℂ, f = f 0 • (χ : G → ℂ) := by
  constructor
  · rintro ⟨l, h⟩
    have e (x a : G) : f (x+a) = l a * f x := congrFun (h a) x
    have d (a : G) : f a = l a * f 0 := by simpa using e 0 a
    have hn : f 0 ≠ 0 := fun hz => hf (funext fun a => by simp [d a, hz])
    have unit : l 0 = 1 := mul_right_cancel₀ hn ((d 0).symm.trans (one_mul _).symm)
    have prod (a b : G) : l (a+b) = l a * l b := by
      apply mul_right_cancel₀ hn
      rw [← d, e, d a]
      ring
    exact ⟨⟨l, unit, prod⟩, funext fun a => (d a).trans (mul_comm ..)⟩
  · rintro ⟨χ,h⟩
    exact ⟨χ, fun a => by rw [h, map_smul, eigen, smul_comm]⟩

variable [Fintype G]

def U (a : G) : End ℂ (EuclideanSpace ℂ G) :=
  (EuclideanSpace.equiv G ℂ).symm.toLinearMap.comp
    ((shift a).comp (EuclideanSpace.equiv G ℂ).toLinearMap)

lemma unitary (a : G) (x y : EuclideanSpace ℂ G) :
    ⟪U a x, U a y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp (Equiv.addRight a) (fun i => ⟪x i,y i⟫_ℂ)

lemma semi (a : G) : (U a).IsSemisimple := by
  refine isSemisimple_iff.mpr fun p hp => ⟨pᗮ, ?_, p.isCompl_orthogonal⟩
  have inv (x : EuclideanSpace ℂ G) : U a (U (-a) x) = x := by
    ext i
    change x (i+a + -a) = x i
    simp
  have back (x : EuclideanSpace ℂ G) (hx : x ∈ p) : U (-a) x ∈ p := by
    have powers (n : ℕ) : U (n • a) x ∈ p := by
      induction n with
      | zero => simpa [show U (0 : G) x = x by ext i; change x (i+0) = x i; simp] using hx
      | succ n ih =>
        rw [show U ((n+1) • a) x = U a (U (n • a) x) by
              ext i
              change x (i + (n+1) • a) = x (i+a+n • a)
              rw [succ_nsmul, add_comm (n • a), add_assoc]]
        exact hp ih
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (addOrderOf_pos a).ne'
    have h := addOrderOf_nsmul_eq_zero a
    rw [hn, succ_nsmul] at h
    rw [← eq_neg_of_add_eq_zero_left h]
    exact powers n
  intro x hx y hy
  have h := unitary a (U (-a) y) x
  rw [inv] at h
  rw [h]
  exact hx _ (back y hy)

lemma spans :
    Submodule.span ℂ (Set.range ((⇑) : AddChar G ℂ → G → ℂ)) = ⊤ := by
  have comm : Pairwise fun i j : G => Commute (U i) (U j) := by
    intro i j _
    show U i * U j = U j * U i
    ext x k
    change x (k+i+j) = x (k+j+i)
    rw [add_right_comm]
  have joint := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    U comm (fun i => by
      simp_rw [(semi i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
      exact (semi i).iSup_eigenspace_eq_top)
  let e := (EuclideanSpace.equiv G ℂ).toLinearEquiv
  let S := Submodule.span ℂ (Set.range ((⇑) : AddChar G ℂ → G → ℂ))
  have sub : ⊤ ≤ S.comap e.toLinearMap := by
    rw [← joint]
    refine iSup_le fun l x hx => ?_
    change e x ∈ S
    by_cases hz : e x = 0
    · rw [hz]; exact S.zero_mem
    obtain ⟨χ,hχ⟩ := (common _ hz).mp ⟨l, fun a => by
      have ha := (iInf_le (fun i => (U i).maxGenEigenspace (l i)) a) hx
      rw [(semi a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
        mem_eigenspace_iff] at ha
      exact congrArg e ha⟩
    rw [hχ]
    exact S.smul_mem _ (Submodule.subset_span ⟨χ,rfl⟩)
  exact top_unique fun f _ => by
    obtain ⟨x,rfl⟩ := e.surjective f
    exact sub (Submodule.mem_top (x := x))

/-- ana.finfourier.characters-basis.proof -/
theorem characters (G : Type*) [AddCommGroup G] [Fintype G] :
    (∀ f : G → ℂ, f ≠ 0 → ((∃ l : G → ℂ, ∀ a, shift a f = l a • f) ↔
      ∃ χ : AddChar G ℂ, ∃ c : ℂ, f = c • (χ : G → ℂ))) ∧
    (∃ b : Basis (AddChar G ℂ) ℂ (G → ℂ), ∀ χ, b χ = χ) ∧
    Fintype.card (AddChar G ℂ) = Fintype.card G := by
  classical
  refine ⟨fun f hf => ?_, ?_⟩
  · rw [common f hf]
    constructor
    · rintro ⟨χ,h⟩; exact ⟨χ,_,h⟩
    · rintro ⟨χ,c,rfl⟩; exact ⟨χ,by simp⟩
  let v : AddChar G ℂ → G → ℂ := (⇑)
  obtain ⟨s,hs,ht,hi⟩ := exists_linearIndependent ℂ (Set.range v)
  have st : Submodule.span ℂ s = ⊤ := ht.trans spans
  let b := Basis.mk hi (by rw [Subtype.range_coe, st])
  choose χ hχ using fun i : s => hs i.property
  have hb (i : s) : b i = (χ i : G → ℂ) := by simp only [b, Basis.mk_apply]; exact (hχ i).symm
  have all (ψ : AddChar G ℂ) : v ψ ∈ s := by
    obtain ⟨i,hi'⟩ : ∃ i, b.coord i (v ψ) ≠ 0 := by
      by_contra! h
      have z : b.repr (v ψ) = 0 := Finsupp.ext h
      have eq := congrFun (b.repr.map_eq_zero_iff.mp z) 0
      simp [v] at eq
    have eq : χ i = ψ := by
      ext a
      have diag : (b.coord i).comp (shift a) = χ i a • b.coord i := by
        apply b.ext
        intro j
        have h : shift a (b j) = χ j a • b j := by rw [hb, eigen]
        rw [LinearMap.comp_apply, h]
        by_cases hij : j = i <;> simp [ Basis.coord_apply, hij]
      have h := LinearMap.congr_fun diag (ψ : G → ℂ)
      simp only [LinearMap.comp_apply, eigen, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      exact mul_right_cancel₀ hi' h.symm
    rw [← eq, hχ]
    exact i.property
  have li : LinearIndependent ℂ v :=
    hi.comp (fun ψ => ⟨v ψ,all ψ⟩) (fun _ _ h => DFunLike.coe_injective (congrArg Subtype.val h))
  let B := Basis.mk li (le_of_eq spans.symm)
  exact ⟨⟨B,fun _ => by simp [B,v]⟩, (finrank_eq_card_basis B).symm.trans (finrank_fintype_fun_eq_card ..)⟩

end Arche.Lessons.FiniteFourier.Basis
