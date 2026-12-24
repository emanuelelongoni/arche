import Arche.Lessons.Depth.Shared
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.Algebra.Module.LocalizedModule.AtPrime

namespace Arche.Lessons.Depth.Associated

open Arche.Lessons.Depth.Shared Submodule

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]

/-- Step 1. A largest annihilator above `ann z` is a prime ideal. -/
lemma largest {z : M} (hz : z ≠ 0) : ∃ P ∈ Ass R M, ann R z ≤ P := by
  let C : Set (Ideal R) := {I | ann R z ≤ I ∧ ∃ y : M, y ≠ 0 ∧ I = ann R y}
  obtain ⟨P, ⟨le, y, hy, rfl⟩, big⟩ :=
    set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing R› C ⟨_, le_rfl, z, hz, rfl⟩
  refine ⟨ann R y, ⟨Ideal.isPrime_iff.mpr ⟨?_, ?_⟩, y, rfl⟩, le⟩
  · rw [Ne, Ideal.eq_top_iff_one, mem_ann, one_smul]
    exact hy
  · intro a b hab
    by_contra! h
    have hb : b • y ≠ 0 := fun e => h.2 (mem_ann.mpr e)
    have up : ann R y ≤ ann R (b • y) := fun c hc => by
      rw [mem_ann] at hc ⊢
      rw [smul_comm, hc, smul_zero]
    have eq : ann R y = ann R (b • y) := by
      by_contra ne
      exact big _ ⟨le.trans up, _, hb, rfl⟩ (lt_of_le_of_ne up ne)
    refine h.1 (eq.symm ▸ ?_)
    rw [mem_ann] at hab ⊢
    rwa [← mul_smul]

/-- Step 1, second half. The zero divisors are the union of the associated prime ideals. -/
lemma zeroDivisors : {a : R | ¬ IsSMulRegular M a} = ⋃ P ∈ Ass R M, (P : Set R) := by
  ext a
  simp only [Set.mem_ofPred, not_regular_iff, Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨P, hP, le⟩ := largest (R := R) hz
    exact ⟨P, hP, le (mem_ann.mpr h)⟩
  · rintro ⟨_, ⟨pr, z, rfl⟩, h⟩
    refine ⟨z, ?_, mem_ann.mp h⟩
    rintro rfl
    exact pr.ne_top ((Ideal.eq_top_iff_one _).mpr (by simp))

/-- Step 2. A submodule that is not everything has a larger one with quotient `R/P`: it is
generated over `N` by one element `w` with `{a : a w ∈ N} = P`. -/
lemma nextStep (N : Submodule R M) (h : N ≠ ⊤) : ∃ (w : M) (P : Ideal R),
    P.IsPrime ∧ w ∉ N ∧ ∀ a : R, a • w ∈ N ↔ a ∈ P := by
  have : Nontrivial (M ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr h
  obtain ⟨v, hv⟩ := exists_ne (0 : M ⧸ N)
  obtain ⟨_, ⟨pr, u, rfl⟩, -⟩ := largest (R := R) hv
  obtain ⟨w, rfl⟩ := N.mkQ_surjective u
  have key (a : R) : a • w ∈ N ↔ a ∈ ann R (N.mkQ w) := by
    rw [mem_ann, ← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨w, _, pr, fun hw => pr.ne_top ((Ideal.eq_top_iff_one _).mpr ?_), key⟩
  exact (key 1).mp (by simpa using hw)

/-- Step 2. A finite chain of submodules from `0` to `M` with quotients `R/P i`. -/
lemma chain [Module.Finite R M] : ∃ (r : ℕ) (N : ℕ → Submodule R M) (P : ℕ → Ideal R),
    N 0 = ⊥ ∧ N r = ⊤ ∧ ∀ i < r, (P i).IsPrime ∧ ∃ w, w ∉ N i ∧ N (i+1) = N i ⊔ span R {w} ∧
      ∀ a : R, a • w ∈ N i ↔ a ∈ P i := by
  classical
  choose w P pr out mem using nextStep (R := R) (M := M)
  let next (N : Submodule R M) : Submodule R M := if h : N = ⊤ then ⊤ else N ⊔ span R {w N h}
  let N (i : ℕ) : Submodule R M := next^[i] ⊥
  have succ (i : ℕ) : N (i+1) = next (N i) := Function.iterate_succ_apply' _ _ _
  have grow (i : ℕ) (h : N i ≠ ⊤) : N i < N (i+1) := by
    rw [succ]; simp only [next, h, dite_false]
    exact lt_of_le_of_ne le_sup_left fun e => out _ h (e.ge (mem_sup_right (mem_span_singleton_self _)))
  have mono : Monotone N := monotone_nat_of_le_succ fun i => by
    by_cases h : N i = ⊤
    · rw [succ]; simp [next, h]
    · exact (grow i h).le
  have stop : ∃ r, N r = ⊤ := by
    obtain ⟨r, hr⟩ := monotone_stabilizes_iff_noetherian.mpr
      (inferInstanceAs (IsNoetherian R M)) ⟨N, mono⟩
    by_contra! h
    exact (grow r (h r)).ne (hr (r+1) r.le_succ)
  refine ⟨Nat.find stop, N, fun i => if h : N i = ⊤ then ⊤ else P _ h, rfl, Nat.find_spec stop,
    fun i hi => ?_⟩
  have h := Nat.find_min stop hi
  simp only [h, dite_false]
  exact ⟨pr _ h, w _ h, out _ h, by rw [succ]; simp [next, h], mem _ h⟩

omit [IsNoetherianRing R] in
/-- Step 2. Each associated prime ideal is one of the ideals of the chain. -/
lemma inChain {r : ℕ} {N : ℕ → Submodule R M} {P : ℕ → Ideal R} (h0 : N 0 = ⊥) (hr : N r = ⊤)
    (h : ∀ i < r, (P i).IsPrime ∧ ∃ w, w ∉ N i ∧ N (i+1) = N i ⊔ span R {w} ∧
      ∀ a : R, a • w ∈ N i ↔ a ∈ P i) {Q : Ideal R} (hQ : Q ∈ Ass R M) : ∃ i < r, Q = P i := by
  classical
  obtain ⟨prQ, z, rfl⟩ := hQ
  have hz : z ≠ 0 := by
    rintro rfl
    exact prQ.ne_top ((Ideal.eq_top_iff_one _).mpr (by simp))
  have ex : ∃ i, ∃ y ∈ span R {z}, y ∈ N i ∧ y ≠ 0 :=
    ⟨r, z, mem_span_singleton_self z, hr ▸ mem_top, hz⟩
  obtain ⟨y, yz, yN, hy⟩ := Nat.find_spec ex
  have least : ∀ j < Nat.find ex, ∀ y ∈ span R {z}, y ∈ N j → y = 0 := fun j hj y a b => by
    by_contra c; exact Nat.find_min ex hj ⟨y, a, b, c⟩
  have le : Nat.find ex ≤ r := Nat.find_min' ex
    ⟨z, mem_span_singleton_self z, hr ▸ mem_top, hz⟩
  rcases e : Nat.find ex with _ | j
  · rw [e, h0] at yN; exact (hy ((mem_bot R).mp yN)).elim
  rw [e] at yN least le
  obtain ⟨prP, w, -, step, mem⟩ := h j le
  refine ⟨j, le, ?_⟩
  -- The annihilator of `y` is that of `z`, because `R/Q` is a domain.
  have annY (a : R) : a • y = 0 ↔ a ∈ ann R z := by
    obtain ⟨b, rfl⟩ := mem_span_singleton.mp yz
    have hb : b ∉ ann R z := fun h => hy (mem_ann.mp h)
    rw [← mul_smul, ← mem_ann, prQ.mul_mem_iff_mem_or_mem]
    exact or_iff_left hb
  -- The image of `y` modulo `N j` has the same annihilator.
  have annBar (a : R) : a • y ∈ N j ↔ a • y = 0 :=
    ⟨least j j.lt_succ_self _ (smul_mem _ _ yz), fun e => e ▸ zero_mem _⟩
  -- Every nonzero element of `R/P j` has the annihilator `P j`.
  rw [step] at yN
  obtain ⟨n, hn, v, hv, sum⟩ := mem_sup.mp yN
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
  have move (a : R) : a • y ∈ N j ↔ a * c ∈ P j := by
    rw [← mem, ← sum, smul_add, ← mul_smul]
    exact (N j).add_mem_iff_right (smul_mem _ _ hn)
  have hc : c ∉ P j := fun hc => hy (by
    have := (annBar 1).mp ((move 1).mpr (by simpa using hc))
    simpa using this)
  ext a
  rw [← annY, ← annBar, move, prP.mul_mem_iff_mem_or_mem]
  exact or_iff_left hc

lemma finite [Module.Finite R M] : (Ass R M).Finite := by
  obtain ⟨r, N, P, h0, hr, h⟩ := chain (R := R) (M := M)
  refine ((Set.finite_lt_nat r).image P).subset fun Q hQ => ?_
  obtain ⟨i, hi, e⟩ := inChain h0 hr h hQ
  exact ⟨i, hi, e.symm⟩

/-- Step 3. An ideal of zero divisors kills one element. -/
lemma kills [Module.Finite R M] (I : Ideal R) (h : ∀ a ∈ I, ¬ IsSMulRegular M a) :
    ∃ z : M, z ≠ 0 ∧ ∀ a ∈ I, a • z = 0 := by
  have cover : (I : Set R) ⊆ ⋃ P ∈ Ass R M, ((id P : Ideal R) : Set R) := fun a ha =>
    zeroDivisors.le (h a ha)
  obtain ⟨_, ⟨pr, z, rfl⟩, le⟩ := (Ideal.subset_union_prime_finite finite ⊥ ⊥
    fun P hP _ _ => hP.1).mp cover
  refine ⟨z, ?_, fun a ha => mem_ann.mp (le ha)⟩
  rintro rfl
  exact pr.ne_top ((Ideal.eq_top_iff_one _).mpr (by simp))

omit [IsNoetherianRing R] in
/-- A product of denominators serves finitely many equations. -/
lemma common {P : Ideal R} (pr : P.IsPrime) {ι : Type*} (t : Finset ι) (g : ι → M)
    (h : ∀ i ∈ t, ∃ s ∉ P, s • g i = 0) : ∃ s ∉ P, ∀ i ∈ t, s • g i = 0 := by
  classical
  choose! s hs e using h
  refine ⟨∏ i ∈ t, s i, fun hm => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi, h⟩ := pr.prod_mem_iff.mp hm
    exact hs i hi h
  · rw [← Finset.prod_erase_mul _ _ hi, mul_smul, e i hi, smul_zero]

/-- Step 4. A minimal prime ideal over `ann M` is associated to `M`. -/
lemma minimal [Module.Finite R M] {P : Ideal R} (hP : P ∈ (Module.annihilator R M).minimalPrimes) :
    P ∈ Ass R M := by
  classical
  have pr : P.IsPrime := hP.isPrime
  let L := Localization.AtPrime P
  let MP := LocalizedModule P.primeCompl M
  let f : M →ₗ[R] MP := LocalizedModule.mkLinearMap P.primeCompl M
  have f0 (z : M) : f z = 0 ↔ ∃ s ∉ P, s • z = 0 := by
    rw [IsLocalizedModule.eq_zero_iff P.primeCompl f]
    exact ⟨fun ⟨s, h⟩ => ⟨s, s.2, h⟩, fun ⟨s, h, e⟩ => ⟨⟨s, h⟩, e⟩⟩
  -- The localised module is not zero.
  have : Nontrivial MP := by
    by_contra triv
    rw [not_nontrivial_iff_subsingleton] at triv
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
    obtain ⟨s, hs, k⟩ := common pr t id fun y _ => (f0 y).mp (Subsingleton.elim _ _)
    refine hs (hP.1.2 (Module.mem_annihilator.mpr fun m => ?_))
    have : span R (t : Set M) ≤ LinearMap.ker (LinearMap.lsmul R M s) :=
      span_le.mpr fun y hy => by simpa using k y hy
    simpa using this (ht ▸ mem_top : m ∈ _)
  -- Part (a) over the local ring.
  obtain ⟨u, hu⟩ := exists_ne (0 : MP)
  obtain ⟨Q', ⟨prQ, v, rfl⟩, -⟩ := largest (R := L) hu
  obtain ⟨⟨z, t⟩, hv⟩ := IsLocalizedModule.surj P.primeCompl f v
  change (t : R) • v = f z at hv
  have unit (s : R) (hs : s ∉ P) (y : MP) : s • y = 0 ↔ y = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h, smul_zero]⟩
    have := (IsLocalizedModule.map_units f (⟨s, hs⟩ : P.primeCompl))
    exact (Module.End.isUnit_iff _).mp this |>.1 (by simpa [Submonoid.smul_def] using h)
  have annv (a : R) : algebraMap R L a ∈ ann L v ↔ a • f z = 0 := by
    rw [mem_ann, algebraMap_smul, ← hv, smul_comm, unit _ t.2]
  -- Its preimage `Q` lies in `P` and contains `ann M`, so it is `P`.
  let Q := (ann L v).comap (algebraMap R L)
  have prQ' : Q.IsPrime := prQ.comap _
  have QP : Q ≤ P := fun a ha => by
    by_contra h
    exact prQ.ne_top (Ideal.eq_top_of_isUnit_mem _ ha
      (IsLocalization.map_units L (⟨a, h⟩ : P.primeCompl)))
  have annQ : Module.annihilator R M ≤ Q := fun a ha => by
    rw [Ideal.mem_comap, annv, ← map_smul, Module.mem_annihilator.mp ha, map_zero]
  have eq : Q = P := le_antisymm QP (hP.2 ⟨prQ', annQ⟩ QP)
  have annz (a : R) : a • f z = 0 ↔ a ∈ P := (annv a).symm.trans (Ideal.ext_iff.mp eq a)
  -- Clear the denominators for finitely many generators of `P`.
  obtain ⟨g, hg⟩ := (isNoetherianRing_iff_ideal_fg R).mp ‹_› P
  obtain ⟨s, hs, k⟩ := common pr g (fun a => a • z) fun a ha =>
    (f0 _).mp (by rw [map_smul]; exact (annz a).mpr (hg ▸ subset_span ha))
  refine ⟨pr, s • z, le_antisymm ?_ fun a ha => ?_⟩
  · rw [← hg]
    refine span_le.mpr fun a ha => ?_
    exact mem_ann.mpr (by rw [smul_comm]; exact k a ha)
  · rw [mem_ann, ← mul_smul] at ha
    have : a * s ∈ P := (annz _).mp (by rw [← map_smul, ha, map_zero])
    exact (pr.mem_or_mem this).resolve_right hs

/-- ring.depth.associated.proof, parts (a) to (d). -/
theorem associated [Module.Finite R M] [Nontrivial M] :
    ((∀ z : M, z ≠ 0 → ∃ P ∈ Ass R M, ann R z ≤ P) ∧
      {a : R | ¬ IsSMulRegular M a} = ⋃ P ∈ Ass R M, (P : Set R)) ∧
    ((Ass R M).Finite ∧ (Ass R M).Nonempty) ∧
    (∀ I : Ideal R, (∀ a ∈ I, ¬ IsSMulRegular M a) → ∃ z : M, z ≠ 0 ∧ ∀ a ∈ I, a • z = 0) ∧
    (∀ P ∈ (Module.annihilator R M).minimalPrimes, P ∈ Ass R M) := by
  refine ⟨⟨fun z hz => largest hz, zeroDivisors⟩, ⟨finite, ?_⟩, kills, fun P => minimal⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : M)
  obtain ⟨P, hP, -⟩ := largest (R := R) hz
  exact ⟨P, hP⟩

end Arche.Lessons.Depth.Associated
