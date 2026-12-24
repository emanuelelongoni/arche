import Arche.Lessons.Rings.ArtinianTests
import Mathlib
import Arche.Lessons.Rings.LocalCriteria

namespace Arche.ArtinianProducts
open Arche.LocalCriteria
variable {R : Type*} [CommRing R]

def Strong (A : Type*) [CommRing A] :=
  ∀ a b : A, a ∣ b → b ∣ a → ∃ u : A, IsUnit u ∧ b = u*a

theorem powerInside {M N : Ideal R} (hM : M.IsMaximal) (hN : N.IsMaximal)
    {k : ℕ} (h : M^k ≤ N) : M = N := by
  apply hM.eq_of_le hN.ne_top
  intro a ha
  exact hN.isPrime.mem_of_pow_mem k (h (Ideal.pow_mem_pow ha k))

theorem coprime {M N : Ideal R} (hM : M.IsMaximal) (hN : N.IsMaximal)
    (ne : M ≠ N) (k l : ℕ) : IsCoprime (M^k) (N^l) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨P,hP,le⟩ := Ideal.exists_le_maximal _ h
  exact ne ((powerInside hM hP (le_sup_left.trans le)).trans
    (powerInside hN hP (le_sup_right.trans le)).symm)

section General
variable {A : Type*} [Ring A]

def MaxTwo (M : Ideal A) : Prop :=
  M.IsTwoSided ∧ M ≠ ⊤ ∧ ∀ I : Ideal A, I.IsTwoSided → M ≤ I → I ≠ ⊤ → M = I

theorem raiseLeft (M N : Ideal A) (s : M ⊔ N = ⊤) (k : ℕ) :
    M^k ⊔ N = ⊤ := by
  obtain ⟨x,hx,y,hy,xy⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp s)
  have hy' : 1-x ∈ N := by rwa [←xy,add_sub_cancel_left]
  have sub (n : ℕ) : 1-x^n ∈ N := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 1-x^(n+1) = (1-x^n)+x^n*(1-x) by
        rw [mul_sub,mul_one,←pow_succ,←add_sub_assoc,sub_add_cancel]]
      exact N.add_mem ih (N.mul_mem_left _ hy')
  apply (Ideal.eq_top_iff_one _).mpr
  exact Submodule.mem_sup.mpr ⟨_,Ideal.pow_mem_pow hx k,_,sub k,add_sub_cancel _ _⟩

theorem generalPowers (M N : Ideal A) (m : MaxTwo M) (n : MaxTwo N) (k l : ℕ) :
    (M^k ≤ N → M = N) ∧ (M ≠ N → M^k ⊔ N^l = ⊤) := by
  have sm : M.IsTwoSided := m.1
  have sn : N.IsTwoSided := n.1
  have both : (M ⊔ N).IsTwoSided := by
    constructor
    intro a b ha
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul]
    exact Submodule.mem_sup.mpr ⟨_,sm.mul_mem_of_left b hx,_,sn.mul_mem_of_left b hy,rfl⟩
  have first (ne : M ≠ N) : M^k ⊔ N = ⊤ := by
    apply raiseLeft
    by_contra h
    exact ne ((m.2.2 _ inferInstance le_sup_left h).trans
      (n.2.2 _ inferInstance le_sup_right h).symm)
  constructor
  · intro sub
    by_contra ne
    exact n.2.1 ((sup_eq_right.mpr sub).symm.trans (first ne))
  intro ne
  rw [sup_comm]
  exact raiseLeft _ _ ((sup_comm _ _).trans (first ne)) l
end General

theorem localStrong (h : Local R) : Strong R := by
  obtain ⟨M,hm,hc⟩ := localMembers h
  rintro a b ⟨r,rfl⟩ ⟨s,e⟩
  by_cases z : a = 0
  · exact ⟨1,isUnit_one,by simp [z]⟩
  refine ⟨r,?_,mul_comm _ _⟩
  by_contra nr
  have x : r*s ∈ M := Ideal.mul_mem_right _ _ ((hc _).mpr nr)
  have y : IsUnit (1-r*s) := by
    by_contra hy
    have := M.add_mem ((hc _).mpr hy) x
    rw [sub_add_cancel] at this
    exact hm.ne_top ((Ideal.eq_top_iff_one M).mpr this)
  have ann : a * (1-r*s) = 0 := by rw [mul_sub,mul_one,←mul_assoc,sub_eq_zero]; exact e
  exact z (y.mul_left_eq_zero.mp ann)

theorem productStrong {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (h : ∀ i, Strong (A i)) : Strong (∀ i, A i) := by
  rintro a b ⟨r,e⟩ ⟨s,g⟩
  choose u hu eq using fun i => h i (a i) (b i) ⟨r i,congrFun e i⟩ ⟨s i,congrFun g i⟩
  exact ⟨u,Pi.isUnit_iff.mpr hu,funext eq⟩

theorem transfer {S : Type*} [CommRing S] (e : R ≃+* S) (h : Strong S) : Strong R := by
  intro a b hab hba
  obtain ⟨v,hv,eq⟩ := h (e a) (e b) (map_dvd e hab) (map_dvd e hba)
  exact ⟨e.symm v,hv.map e.symm,by simpa using congrArg e.symm eq⟩

theorem localFactor {M : Ideal R} (hM : M.IsMaximal) {n : ℕ} (hn : 0 < n) :
    (M.map (Ideal.Quotient.mk (M^n))).IsMaximal ∧
    ∀ J : Ideal (R ⧸ M^n), J.IsMaximal → J = M.map (Ideal.Quotient.mk (M^n)) := by
  let q := Ideal.Quotient.mk (M^n)
  have sur : Function.Surjective q := Ideal.Quotient.mk_surjective
  have he : RingHom.ker q = M^n := Ideal.mk_ker
  refine ⟨Ideal.IsMaximal.map_of_surjective_of_ker_le sur (by rw [he];exact Ideal.pow_le_self hn.ne'),?_⟩
  intro J hJ
  have hj : (J.comap q).IsMaximal := Ideal.comap_isMaximal_of_surjective q sur
  have sub : M^n ≤ J.comap q := by
    intro x hx
    change q x ∈ J
    rw [←he] at hx
    rw [RingHom.mem_ker.mp hx]
    exact J.zero_mem
  rw [← Ideal.map_comap_of_surjective q sur J,←powerInside hM hj sub]

theorem localDescription [IsArtinianRing R] (h : Local R) {M : Ideal R} (hM : M.IsMaximal) :
    (∀ a, a ∈ M ↔ ¬ IsUnit a) ∧
    ∀ a, a ∈ M ↔ a = 0 ∨ (a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ a*b = 0) := by
  obtain ⟨N,hN,cap⟩ := localMembers h
  have eq := h.unique hM hN
  subst M
  refine ⟨cap, fun a => ?_⟩
  by_cases z : a = 0
  · simp [z]
  rw [cap]
  constructor
  · exact fun h => Or.inr ⟨z, ArtinianTests.nonunit a h⟩
  rintro (ha | ⟨_,x,hx,he⟩) hu
  · exact z ha
  exact (ArtinianTests.unitAvoids hu hx).1 he

open MaximalSpectrum
variable [IsArtinianRing R]


theorem decomposeAt (n : ℕ) (hn : 0 < n) (hz : nilradical R ^ n = ⊥) :
    (∃ e : R ≃+* (∀ M : MaximalSpectrum R, R ⧸ M.asIdeal ^ n),
      ∀ a M, e a M = Ideal.Quotient.mk (M.asIdeal^n) a) ∧
    ∀ M : MaximalSpectrum R, IsArtinianRing (R ⧸ M.asIdeal^n) ∧ Local (R ⧸ M.asIdeal^n) := by
  classical
  let J := fun M : MaximalSpectrum R => M.asIdeal ^ n
  have pair : Pairwise (Function.onFun IsCoprime J) := by
    intro M N h
    exact coprime M.isMaximal N.isMaximal (fun eq => h (MaximalSpectrum.ext eq)) n n
  let s := (ArtinianTests.finitelyMany R).toFinset
  have hs : ∀ M, M ∈ s ↔ M.IsMaximal := fun M => Set.Finite.mem_toFinset _
  have product := ArtinianTests.maximalPowers s hs n (by rw [(ArtinianTests.radicals R).1, hz])
  have disjointPowers : (s : Set (Ideal R)).Pairwise
      (fun I K => IsCoprime (I ^ n) (K ^ n)) :=
    fun I hi K hk ne => coprime ((hs I).mp hi) ((hs K).mp hk) ne n n
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun I => I ^ n) disjointPowers] at product
  have inf : (⨅ M, J M) = ⊥ := by
    refine le_bot_iff.mp (le_trans ?_ product.le)
    exact le_iInf fun I => le_iInf fun hi => iInf_le J ⟨I, (hs I).mp hi⟩
  let e := ((RingEquiv.quotientBot R).symm.trans (Ideal.quotEquivOfEq inf.symm)).trans
    (Ideal.quotientInfRingEquivPiQuotient J pair)
  refine ⟨⟨e,fun _ _ => rfl⟩,fun M => ⟨?_,?_⟩⟩
  · infer_instance
  exact ⟨_,localFactor M.isMaximal hn⟩

theorem decomposition (R : Type*) [CommRing R] [IsArtinianRing R] :
    Finite (MaximalSpectrum R) ∧
    (IsEmpty (MaximalSpectrum R) ↔ Subsingleton R) ∧
    (∃ n : ℕ, 0 < n ∧ nilradical R ^ n = ⊥) ∧
    ∀ n : ℕ, 0 < n → nilradical R ^ n = ⊥ →
      (∃ e : R ≃+* (∀ M : MaximalSpectrum R, R ⧸ M.asIdeal ^ n),
        ∀ a M, e a M = Ideal.Quotient.mk (M.asIdeal ^ n) a) ∧
      ∀ M : MaximalSpectrum R, IsArtinianRing (R ⧸ M.asIdeal^n) ∧ Local (R ⧸ M.asIdeal^n) := by
  obtain ⟨m,hm,hz⟩ := ArtinianTests.nilpotent R
  rw [(ArtinianTests.radicals R).1] at hz
  refine ⟨inferInstance,?_,⟨m,hm,hz⟩,decomposeAt⟩
  constructor
  · intro empty
    obtain ⟨⟨e,_⟩,_⟩ := decomposeAt m hm hz
    exact ⟨fun a b => e.injective (funext fun i => isEmptyElim i)⟩
  intro sub
  exact ⟨fun M => M.isMaximal.ne_top (Subsingleton.elim _ _)⟩

theorem artinianStrong (R : Type*) [CommRing R] [IsArtinianRing R] : Strong R := by
  obtain ⟨_,_,⟨n,hn,hz⟩,h⟩ := decomposition R
  obtain ⟨⟨e,_⟩,hs⟩ := h n hn hz
  exact transfer e (productStrong _ fun i => localStrong (hs i).2)

omit [IsArtinianRing R] in
theorem localProduct {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]
    (h : ∀ i, Local (A i)) (e : R ≃+* (∀ i, A i)) : Strong R :=
  transfer e (productStrong _ fun i => localStrong (h i))

end Arche.ArtinianProducts
