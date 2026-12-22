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
  rw [cap,IsArtinianRing.isUnit_iff_mem_nonZeroDivisors,mem_nonZeroDivisors_iff]
  simp only [mul_comm _ a, and_self, not_forall, z, false_or]
  constructor
  · rintro ⟨x,hx,nx⟩
    exact ⟨z,x,nx,hx⟩
  rintro ⟨_,x,nx,hx⟩
  exact ⟨x,hx,nx⟩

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
  have inf : (⨅ M, J M) = ⊥ := (IsArtinianRing.nilradical_pow_eq_iInf R n).symm.trans hz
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
  obtain ⟨m,hm⟩ := IsArtinianRing.isNilpotent_nilradical R
  have hz : nilradical R ^ (m+1) = ⊥ := by rw [pow_succ,hm,zero_mul,Ideal.zero_eq_bot]
  refine ⟨inferInstance,?_,⟨m+1,Nat.succ_pos _,hz⟩,decomposeAt⟩
  constructor
  · intro empty
    obtain ⟨⟨e,_⟩,_⟩ := decomposeAt _ (Nat.succ_pos _) hz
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
