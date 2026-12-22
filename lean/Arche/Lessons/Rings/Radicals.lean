import Mathlib

namespace Arche.Radicals
variable {R : Type*} [CommRing R]

theorem prime (I M : Ideal R) (S : Submonoid R) (hi : I ≤ M)
    (hd : Disjoint (M : Set R) S)
    (hm : ∀ J : Ideal R, I ≤ J → M < J → ¬Disjoint (J : Set R) S) :
    M.IsPrime := by
  have hit (x : R) (hx : x ∉ M) : ∃ m ∈ M, ∃ r : R, m + x*r ∈ S := by
    have h := hm (M ⊔ Ideal.span {x}) (hi.trans le_sup_left)
      (Submodule.lt_sup_iff_notMem.mpr hx)
    obtain ⟨z,hz,hs⟩ := Set.not_disjoint_iff.mp h
    obtain ⟨m,hm',b,hb,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact ⟨m,hm',r,hs⟩
  refine ⟨fun h => Set.disjoint_left.mp hd (show (1:R) ∈ M by simp [h]) S.one_mem, ?_⟩
  intro a b hab
  by_contra! h
  obtain ⟨m,hm',r,hr⟩ := hit a h.1
  obtain ⟨n,hn,s,hs⟩ := hit b h.2
  apply Set.disjoint_left.mp hd _ (S.mul_mem hr hs)
  change (m+a*r)*(n+b*s) ∈ M
  rw [show (m+a*r)*(n+b*s) = m*n + m*(b*s) + a*r*n + r*s*(a*b) by ring]
  exact M.add_mem (M.add_mem (M.add_mem (M.mul_mem_right n hm')
    (M.mul_mem_right _ hm')) (M.mul_mem_left _ hn)) (M.mul_mem_left _ hab)

theorem separate (I : Ideal R) (S : Submonoid R) (hd : Disjoint (I : Set R) S) :
    ∃ P : Ideal R, P.IsPrime ∧ I ≤ P ∧ Disjoint (P : Set R) S ∧
      ∀ J : Ideal R, I ≤ J → P < J → ¬ Disjoint (J : Set R) S := by
  have bound : ∀ c ⊆ {J : Ideal R | Disjoint (J : Set R) S},
      IsChain (· ≤ ·) c → ∀ A ∈ c, ∃ B : Ideal R, Disjoint (B : Set R) S ∧ ∀ J ∈ c, J ≤ B := by
    intro c hc chain A ha
    let : Nonempty c := ⟨⟨A,ha⟩⟩
    refine ⟨sSup c, Set.disjoint_left.mpr ?_, fun _ => le_sSup⟩
    intro x hx
    obtain ⟨J,hJ⟩ := (Submodule.mem_iSup_of_directed _ chain.directed).mp (sSup_eq_iSup' c ▸ hx)
    exact Set.disjoint_left.mp (hc J.property) hJ
  obtain ⟨M,hi,hm⟩ := zorn_le_nonempty₀ _ bound I hd
  exact ⟨M, prime I M S hi hm.1 (fun _ _ => hm.not_prop_of_gt), hi, hm.1, fun _ _ => hm.not_prop_of_gt⟩

def nil (R : Type*) [CommRing R] := sInf {P : Ideal R | P.IsPrime}

theorem avoidsOne (M : Ideal R) (h : M ≠ ⊤) :
    Disjoint (M : Set R) ((⊥ : Submonoid R) : Set R) := by
  apply Set.disjoint_left.mpr
  intro x hx hu
  rw [Submonoid.mem_bot.mp hu] at hx
  exact h ((Ideal.eq_top_iff_one M).mpr hx)

theorem inclusion : nil R ≤ sInf {M : Ideal R | M.IsMaximal} := by
  intro x hx
  apply Ideal.mem_sInf.mpr
  intro M hm
  have maximal : M.IsMaximal := hm
  have hp := prime M M ⊥ le_rfl (avoidsOne M maximal.ne_top) (by
    intro J _ hlt hd
    have top := maximal.out.2 J hlt
    exact Set.disjoint_left.mp hd (show (1:R) ∈ J by simp [top]) (Submonoid.one_mem _))
  exact Ideal.mem_sInf.mp hx hp

theorem radical (a : R) : a ∈ nil R ↔ IsNilpotent a := by
  constructor
  · intro ha
    by_contra hn
    have hd : Disjoint ((⊥ : Ideal R) : Set R) (Submonoid.powers a) := by
      apply Set.disjoint_left.mpr
      rintro x hx ⟨n,rfl⟩
      exact hn ⟨n, Ideal.mem_bot.mp hx⟩
    obtain ⟨P,hP,_,hp,_⟩ := separate ⊥ _ hd
    exact Set.disjoint_left.mp hp (Ideal.mem_sInf.mp ha hP) ⟨1,pow_one a⟩
  · rintro ⟨n,hn⟩
    apply Ideal.mem_sInf.mpr
    intro P hp
    exact Ideal.IsPrime.mem_of_pow_mem hp n (by rw [hn]; exact P.zero_mem)

theorem reduced (z : R ⧸ nil R) (hz : IsNilpotent z) : z = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨n,hn⟩ := hz
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  obtain ⟨m,hm⟩ := (radical _).mp hn
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((radical a).mpr ⟨n*m,by rw [pow_mul,hm]⟩)

theorem unitSum (u r : R) (hu : IsUnit u) (hr : IsNilpotent r) : IsUnit (u+r) := by
  by_contra h
  obtain ⟨M,hm,hM,_,_⟩ := separate (Ideal.span {u+r}) ⊥
    (avoidsOne _ (mt Ideal.span_singleton_eq_top.mp h))
  have hsum := hM (Ideal.subset_span (Set.mem_singleton (u+r)))
  have hrM : r ∈ M := Ideal.mem_sInf.mp ((radical r).mpr hr) hm
  have hum : u ∈ M := by simpa using M.sub_mem hsum hrM
  have hle : Ideal.span {u} ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hum)
  rw [Ideal.span_singleton_eq_top.mpr hu] at hle
  exact hm.ne_top (top_unique hle)

theorem commuteSum {A : Type*} [Ring A] (u : Aˣ) (r : A) (hr : IsNilpotent r)
    (hc : Commute r (u : A)) : IsUnit ((u:A) + r) := by
  have hi := hc.units_inv_right
  obtain ⟨n,hn⟩ := hr
  have hn' : IsNilpotent (r * (↑u⁻¹ : A)) := ⟨n,by rw [hi.mul_pow,hn,zero_mul]⟩
  let a := -(r * (↑u⁻¹ : A))
  obtain ⟨m,hm⟩ := hn'.neg
  have hzero : a^m = 0 := hm
  have left := mul_neg_geom_sum a m
  have right := geom_sum_mul_neg a m
  rw [hzero,sub_zero] at left right
  have hu : IsUnit (1-a) := ⟨⟨1-a,_,left,right⟩,rfl⟩
  simpa [a,add_mul] using hu.mul u.isUnit

open Matrix in
theorem matrixFailure :
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;1,0]
    let N : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;0,0]
    IsUnit U ∧ IsNilpotent N ∧ ¬ IsUnit (U+N) := by
  intro U N
  have hu : U * U = 1 := by decide
  refine ⟨⟨⟨U,U,hu,hu⟩,rfl⟩, ⟨2,by decide⟩, ?_⟩
  rintro ⟨v,hv⟩
  have h := v.val_inv
  rw [hv] at h
  have he := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) h
  simp [U,N,Matrix.mul_apply,Fin.sum_univ_two] at he

theorem combinations {x y : R} (hx : IsNilpotent x) (hy : IsNilpotent y)
    (a b : R) : IsNilpotent (a*x + b*y) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  let n := max p q
  refine ⟨2*n, ?_⟩
  rw [add_pow]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_pow,mul_pow]
  by_cases h : n ≤ i
  · simp [pow_eq_zero_of_le (show p ≤ i by unfold n at h; omega) hp]
  · simp [pow_eq_zero_of_le (show q ≤ 2*n-i by unfold n at *; omega) hq]

theorem nilIdeal : ∃ J : Ideal R, ∀ x, x ∈ J ↔ IsNilpotent x := by
  refine ⟨{ carrier := {x : R | IsNilpotent x}
            zero_mem' := ⟨1,pow_one _⟩
            add_mem' := fun hx hy => by simpa using combinations hx hy 1 1
            smul_mem' := fun a _ hx => by simpa using combinations hx hx a 0 },fun _ => Iff.rfl⟩

def regular (R : Type*) [CommRing R] : Submonoid R where
  carrier := {x | ∀ y, x*y = 0 → y = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb y h
    rw [mul_assoc] at h
    exact hb y (ha _ h)

theorem unionPrimes [Nontrivial R] (z : R) :
    (z = 0 ∨ (z ≠ 0 ∧ ∃ y ≠ 0, z*y = 0)) ↔
    ∃ P : Ideal R, P.IsPrime ∧ z ∈ P ∧ ∀ x ∈ P, ∃ y ≠ 0, x*y = 0 := by
  constructor
  · intro hz
    have h : ∃ y ≠ 0, z*y = 0 := by
      rcases hz with rfl|h
      · exact ⟨1,one_ne_zero,zero_mul _⟩
      · exact h.2
    obtain ⟨y,hy,hzy⟩ := h
    have hd : Disjoint ((Ideal.span {z} : Ideal R) : Set R) (regular R) := by
      apply Set.disjoint_left.mpr
      intro x hx hs
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact hy (hs y (by rw [mul_right_comm,hzy,zero_mul]))
    obtain ⟨P,hP,hle,hmiss,_⟩ := separate _ _ hd
    refine ⟨P,hP,hle (Ideal.subset_span (Set.mem_singleton z)), ?_⟩
    intro x hx
    have hn : ¬ ∀ y, x*y = 0 → y = 0 := Set.disjoint_left.mp hmiss hx
    push Not at hn
    exact hn.imp fun _ h => h.symm
  · rintro ⟨P,_,hz,h⟩
    exact or_iff_not_imp_left.mpr (fun hn => ⟨hn,h z hz⟩)

theorem falseUnion :
    ¬ ∃ s : Set (Ideal (ZMod 6)), ∀ z, (z ≠ 0 ∧ ∃ y ≠ 0, z*y = 0) ↔
      ∃ P ∈ s, z ∈ P := by
  rintro ⟨s,h⟩
  obtain ⟨P,hP,_⟩ := (h 2).mp ⟨by decide,3,by decide,by decide⟩
  exact ((h 0).mpr ⟨P,hP,P.zero_mem⟩).1 rfl

theorem unitAnswers {A : Type*} [Ring A] :
    (∀ u r : R, IsUnit u → IsNilpotent r → IsUnit (u+r)) ∧
    (∀ (u : Aˣ) (r : A), IsNilpotent r → Commute r (u : A) → IsUnit ((u:A)+r)) :=
  ⟨unitSum,commuteSum⟩

theorem domainFamily [IsDomain R] (P : Ideal R) :
    (P.IsPrime ∧ ∀ x ∈ P, ∃ y ≠ 0, x*y = 0) ↔ P = ⊥ := by
  have only (Q : Ideal R) (h : ∀ x ∈ Q, ∃ y ≠ 0, x*y = 0) : Q = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨y,hy,hxy⟩ := h x hx
    exact Ideal.mem_bot.mpr ((mul_eq_zero.mp hxy).resolve_right hy)
  refine ⟨fun h => only P h.2, ?_⟩
  rintro rfl
  obtain ⟨Q,hQ,_,h⟩ := (unionPrimes (0:R)).mp (Or.inl rfl)
  rw [← only Q h]
  exact ⟨hQ,h⟩

end Arche.Radicals
