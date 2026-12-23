import Mathlib
noncomputable section
namespace Arche.Lessons.QuadraticIdeals.Split
open Polynomial hiding map
open Ideal
variable {p : ℕ} [Fact p.Prime] {D E : ℤ}
def poly (p : ℕ) (D E : ℤ) : (ZMod p)[X] := X^2 - C (D:ZMod p)*X + C (E:ZMod p)
def root (D E : ℤ) (x : ZMod p) := x^2-D*x+E = 0

variable {R : Type} [CommRing R]
abbrev N (I : Ideal R) := Nat.card (R ⧸ I)
structure Data (R : Type) [CommRing R] (p : ℕ) (D E : ℤ) where
  w : R
  coords : ∀ z : R, ∃ a b : ℤ, z = a+b*w
  bar : R ≃+* R
  conj : bar w = D-w
  norm : ∀ I : Ideal R, I ≠ ⊥ → I * map bar I = span {(N I:R)}
  intNorm : N (span {(p:R)}) = p^2
  rel : w^2-D*w+E = 0

namespace Data
variable (F : Data R p D E)
def iso : {e : R ⧸ span {(p:R)} ≃+* AdjoinRoot (poly p D E) //
    e (Ideal.Quotient.mk _ F.w) = AdjoinRoot.root _} := by
  let I := span {(p:R)}
  let Q := R ⧸ I
  have hp := Fact.out (p := p.Prime)
  have size : Nat.card Q = p^2 := F.intNorm
  have : Nontrivial Q := by
    by_contra! h
    have hone : Nat.card Q = 1 := Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩
    have := hp.two_le
    nlinarith
  let q := Ideal.Quotient.mk I
  letI : CharP Q p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    change (p:R ⧸ I) = 0
    rw [← map_natCast q,Ideal.Quotient.eq_zero_iff_mem]
    exact subset_span (by simp))
  let i := ZMod.castHom (dvd_refl p) Q
  have ev : eval₂ i (q F.w) (poly p D E) = 0 := by
    unfold poly
    rw [eval₂_add,eval₂_sub,eval₂_mul,eval₂_C,eval₂_C,eval₂_pow,eval₂_X]
    simpa using congrArg q F.rel
  let f := AdjoinRoot.lift i _ ev
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,b,rfl⟩ := F.coords r
    exact ⟨(a:AdjoinRoot (poly p D E))+(b:AdjoinRoot (poly p D E))*AdjoinRoot.root (poly p D E),by simp [f,AdjoinRoot.lift_root,q]⟩
  have deg : (poly p D E).natDegree = 2 := by unfold poly; compute_degree!
  have nz : poly p D E ≠ 0 := by intro e; simp [e] at deg
  let B := AdjoinRoot.powerBasis nz
  let := Finite.of_injective _ B.basis.equivFun.injective
  letI := Fintype.ofFinite (AdjoinRoot (poly p D E))
  have card : Nat.card (AdjoinRoot (poly p D E)) = Nat.card Q := by
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),
      B.finrank,AdjoinRoot.powerBasis_dim,deg,ZMod.card,size]
  let e := RingEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨sur,card⟩)
  exact ⟨e.symm,e.symm_apply_eq.mpr (AdjoinRoot.lift_root ev).symm⟩

def presentation := F.iso.val
lemma generator : F.presentation (Ideal.Quotient.mk _ F.w) = AdjoinRoot.root _ := F.iso.property
end Data

variable (F : Data R p D E)
def P (x : ZMod p) : Ideal R := span {(p:R),F.w-x.val}

include F in
lemma inert (h : ∀ x : ZMod p, ¬ root D E x) :
    (span {(p:R)}).IsPrime ∧ N (span {(p:R)}) = p^2 := by
  have deg : (poly p D E).natDegree = 2 := by
    unfold poly
    compute_degree!
  have nz : poly p D E ≠ 0 := by intro e; simp [e] at deg
  have irr : Irreducible (poly p D E) := by
    apply (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
    apply Multiset.eq_zero_of_forall_notMem
    intro x m
    apply h x
    simpa [IsRoot,poly,root] using (mem_roots nz).mp m
  let : Fact (Irreducible (poly p D E)) := ⟨irr⟩
  let f := F.presentation.toRingHom.comp (Ideal.Quotient.mk _)
  have ker : RingHom.ker f = span {(p:R)} := by
    ext x; simp [RingHom.mem_ker,f,Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨ker ▸ RingHom.ker_isPrime f,F.intNorm⟩

lemma residue (x : ZMod p) (h : root D E x) :
    (P F x).IsPrime ∧ N (P F x) = p ∧
    ∀ z : ℤ, F.w-z ∈ P F x ↔ x = z := by
  have ev : eval₂ (RingHom.id _) x (poly p D E) = 0 := by
    simpa [poly,root] using h
  let f := (AdjoinRoot.lift _ x ev).comp
    (F.presentation.toRingHom.comp (Ideal.Quotient.mk _))
  have fw : f F.w = x := by simp [f,F.generator,AdjoinRoot.lift_root]
  have sur : Function.Surjective f := fun y => ⟨y.val,by simp⟩
  have ker : P F x = RingHom.ker f := by
    apply le_antisymm
    · apply span_le.mpr
      intro z m
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
      rcases m with rfl|rfl <;> change _ ∈ RingHom.ker f <;> simp [RingHom.mem_ker,fw]
    · intro z m
      obtain ⟨a,b,rfl⟩ := F.coords z
      have eq : ((a+b*(x.val:ℤ):ℤ):ZMod p) = 0 := by
        simpa [RingHom.mem_ker,fw] using m
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq
      apply mem_span_pair.mpr
      refine ⟨k,b,?_⟩
      have e := congrArg (Int.cast : ℤ → R) hk
      push_cast at e
      linear_combination -e
  rw [ker]
  refine ⟨RingHom.ker_isPrime f,?_,by simp [RingHom.mem_ker,fw,sub_eq_zero]⟩
  unfold N
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]

lemma conjugate (x : ZMod p) :
    map F.bar (P F x) = P F (D-x) := by
  let y : ZMod p := D-x
  have eq : ((D-x.val-y.val:ℤ):ZMod p) = 0 := by simp [y]
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq
  have e := congrArg (Int.cast : ℤ → R) hk
  push_cast at e
  change map F.bar (P F x) = P F y
  unfold P
  rw [map_span,Set.image_insert_eq,Set.image_singleton,map_natCast,map_sub,
    show (F.bar : R →+* R) F.w = D - F.w from F.conj,map_natCast]
  apply le_antisymm <;> apply span_le.mpr <;> intro z m <;>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m <;> rcases m with rfl|rfl
  · exact subset_span (by simp)
  · exact mem_span_pair.mpr ⟨k,-1,by linear_combination -e⟩
  · exact subset_span (by simp)
  · exact mem_span_pair.mpr ⟨k,-1,by linear_combination -e⟩
def two (p : ℕ) [Fact p.Prime] (D E : ℤ) := ∃ x y : ZMod p, root D E x ∧ root D E y ∧ x ≠ y

lemma disc (h : D^2-4*E = D) (x : ZMod p) :
    (2*x-D)^2-(D:ZMod p) = 4*(x^2-D*x+E) := by
  have e := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at e
  linear_combination e

lemma other (x : ZMod p) (h : root D E x) :
    ∀ y, root D E y ↔ y = x ∨ y = D-x := by
  intro y
  unfold root at *
  have e : y^2-D*y+E = (y-x)*(y-(D-x)) := by linear_combination h
  rw [e,mul_eq_zero,sub_eq_zero,sub_eq_zero]

lemma oddTest (h : D^2-4*E = D) (hp : p ≠ 2) (nd : (D:ZMod p) ≠ 0) :
    two p D E ↔ IsSquare (D:ZMod p) := by
  have n : (2:ZMod p) ≠ 0 := by
    have a : 2 < p := by have := (Fact.out (p := p.Prime)).two_le; omega
    exact_mod_cast (show ((2:ℕ):ZMod p) ≠ 0 from fun e =>
      (Nat.not_dvd_of_pos_of_lt (by decide) a) ((ZMod.natCast_eq_zero_iff _ _).mp e))
  constructor
  · rintro ⟨x,_,hx,_,_⟩
    refine ⟨2*x-D,?_⟩
    have e := disc h x
    rw [show x^2-D*x+E = 0 from hx,mul_zero,sub_eq_zero,sq] at e
    exact e.symm
  · rintro ⟨z,hz⟩
    let x := ((D:ZMod p)+z)/2
    have e : 2*x-D = z := by unfold x; field_simp; ring
    have r := disc h x
    rw [e,sq,← hz,sub_self] at r
    have hx : root D E x := (mul_eq_zero.mp r.symm).resolve_left (by
      rw [show (4:ZMod p) = 2*2 by norm_num]; exact mul_ne_zero n n)
    refine ⟨x,D-x,hx,(other x hx _).mpr (.inr rfl),?_⟩
    intro eq
    have z0 : z = 0 := by linear_combination eq - e
    exact nd (by rw [hz,z0,zero_mul])

lemma atTwo (h : D^2-4*E = D) (odd : D%2 = 1) :
    two 2 D E ↔ D%8 = 1 := by
  have d : (D:ZMod 2) = 1 := by
    rw [← Int.cast_one (R := ZMod 2),ZMod.intCast_eq_intCast_iff]
    exact odd
  have r (x : ZMod 2) : root D E x ↔ (E:ZMod 2) = 0 := by
    have sqx : ∀ t : ZMod 2, t^2 = t := by decide
    simp [root,sqx,d]
  have iff : two 2 D E ↔ (E:ZMod 2) = 0 := by
    constructor
    · rintro ⟨x,_,hx,_,_⟩; exact (r x).mp hx
    · exact fun a => ⟨0,1,(r _).mpr a,(r _).mpr a,zero_ne_one⟩
  rw [iff,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have ds : D^2%8 = 1 := by
    rw [sq,Int.mul_emod]
    have cases : D%8 = 1 ∨ D%8 = 3 ∨ D%8 = 5 ∨ D%8 = 7 := by omega
    rcases cases with a|a|a|a <;> rw [a] <;> decide
  omega

private lemma binary : ∀ x y : ZMod 2, x^2-0*x+(4*y^2-y) = 0 ↔ x = y := by decide

lemma ramified (h : D^2-4*E = D) (dvd : (p:ℤ) ∣ D) :
    ∃ x : ZMod p, ∀ z, root D E z ↔ z = x := by
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr dvd
  by_cases hp : p = 2
  · subst p
    have d4 : D%4 = 0 := by
      obtain ⟨k,hk⟩ := dvd
      have e : D^2 = 4*k^2 := by rw [hk]; norm_num; ring
      omega
    let d := D/4
    have eq : D = 4*d := by unfold d; omega
    have ec : E = 4*d^2-d := by rw [eq] at h; nlinarith
    refine ⟨d,fun z => ?_⟩
    unfold root
    rw [zero,ec]; push_cast; exact binary _ _
  · have n : (2:ZMod p) ≠ 0 := by
      have a : 2 < p := by have := (Fact.out (p := p.Prime)).two_le; omega
      exact_mod_cast (show ((2:ℕ):ZMod p) ≠ 0 from fun e =>
        (Nat.not_dvd_of_pos_of_lt (by decide) a) ((ZMod.natCast_eq_zero_iff _ _).mp e))
    have four : (4:ZMod p) ≠ 0 := by
      rw [show (4:ZMod p) = 2*2 by norm_num]; exact mul_ne_zero n n
    have e := disc h (0:ZMod p)
    have en : (E:ZMod p) = 0 := by simpa [zero,four] using e.symm
    exact ⟨0,fun z => by simp [root,zero,en]⟩

/-- nt.ideals.split.proof. The alternatives are distinguished by zero, two or one roots. -/
theorem splitting [CharZero R] (h : D^2-4*E = D) :
    ((∀ x : ZMod p, ¬ root D E x) ∧ (span {(p:R)}).IsPrime ∧ N (span {(p:R)}) = p^2 ∨
     (∃ x y : ZMod p, (∀ z, root D E z ↔ z = x ∨ z = y) ∧ x ≠ y ∧
       (P F x).IsPrime ∧ (P F y).IsPrime ∧ N (P F x) = p ∧ N (P F y) = p ∧
       P F x ≠ P F y ∧ map F.bar (P F x) = P F y ∧ span {(p:R)} = P F x * P F y) ∨
     ((p:ℤ) ∣ D ∧ ∃ x : ZMod p, (∀ z, root D E z ↔ z = x) ∧ (P F x).IsPrime ∧
       N (P F x) = p ∧ span {(p:R)} = P F x ^ 2)) ∧
    ((p:ℤ) ∣ D → ∃ x : ZMod p, ∀ z, root D E z ↔ z = x) ∧
    (p ≠ 2 → ¬ (p:ℤ) ∣ D → (two p D E ↔ IsSquare (D:ZMod p))) ∧
    (p = 2 → D%2 = 1 → (two p D E ↔ D%8 = 1)) := by
  refine ⟨?_,ramified h,fun hp nd => oddTest h hp (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nd),
    by rintro rfl; exact atTwo h⟩
  by_cases ex : ∃ x : ZMod p, root D E x
  · obtain ⟨x,hx⟩ := ex
    obtain ⟨prime,n,ev⟩ := residue F x hx
    have nz : P F x ≠ ⊥ := by
      have m : (p:R) ∈ P F x := subset_span (by simp)
      intro e; simp [e,(Fact.out (p := p.Prime)).ne_zero] at m
    have prod := F.norm _ nz
    rw [n,conjugate] at prod
    right
    by_cases same : x = D-x
    · right
      have zero : 2*x-D = 0 := by linear_combination same
      have e := disc h x
      rw [zero,show x^2-D*x+E = 0 from hx] at e
      have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp (by simpa using e)
      rw [← same,← sq] at prod
      exact ⟨dvd,x,fun z => by rw [other x hx,← same,or_self],prime,n,prod.symm⟩
    · left
      obtain ⟨q,m,_⟩ := residue F (D-x) ((other x hx _).mpr (.inr rfl))
      refine ⟨x,D-x,other x hx,same,prime,q,n,m,?_,conjugate F x,prod.symm⟩
      intro eq
      have value := (ev ((D-x : ZMod p).val:ℤ)).mp (by
        rw [eq,Int.cast_natCast]; exact subset_span (by simp))
      exact same (by simpa using value)
  · push Not at ex
    exact .inl ⟨ex,inert F ex⟩
end Arche.Lessons.QuadraticIdeals.Split
