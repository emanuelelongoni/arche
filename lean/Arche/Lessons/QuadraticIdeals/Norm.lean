import Mathlib
noncomputable section
namespace Arche.Lessons.QuadraticIdeals.Norm
open Ideal
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

-- Coordinates in the integral basis, and the trace-norm test of nt.ideals.integers
-- applied to the fraction z/g (after clearing denominators).
structure OrderData (R : Type) [CommRing R] where
  w : R
  bar : R ≃+* R
  invol : ∀ z, bar (bar z) = z
  coords : ∀ z : R, ∃ x y : ℤ, z = x + y*w
  unique : ∀ x y : ℤ, (x:R)+y*w = 0 → x = 0 ∧ y = 0
  rel : ∃ D E : ℤ, w*w = D*w+(E:R)
  nm : R → ℤ
  norm : ∀ z, z * bar z = nm z
  trace : ∀ z, ∃ t : ℤ, z + bar z = t
  test : ∀ (z : R) (g t n : ℤ), g ≠ 0 → z + bar z = g*(t:R) →
    z * bar z = (g:R)^2*n → (g:R) ∣ z

variable (F : OrderData R)
omit [IsDomain R] [CharZero R] in
lemma bezout (J : Ideal R) (a b : ℤ) (ha : (a:R) ∈ J) (hb : (b:R) ∈ J) :
    (↑(a.gcd b) : R) ∈ J := by
  have e := congrArg (Int.cast : ℤ → R) (Int.gcd_eq_gcd_ab a b)
  push_cast at e
  rw [e]
  exact J.add_mem (J.mul_mem_right _ ha) (J.mul_mem_right _ hb)

lemma pair (a b : R) (ha : a ≠ 0) :
    ∃ g : ℕ, span {a,b} * map F.bar (span {a,b}) = span {(g:R)} ∧
      ∀ k : ℕ, (k:ℤ) ∣ F.nm a → (k:ℤ) ∣ F.nm b →
      (k:R) ∣ a*F.bar b + F.bar a*b → (∀ z : R, (k:R) ∣ (z:R) →
        ∀ t : ℤ, z = t → (k:ℤ) ∣ t) → k ∣ g := by
  let z := a*F.bar b
  obtain ⟨t,ht⟩ := F.trace z
  have bz : F.bar z = F.bar a*b := by simp [z,F.invol]
  let m := (F.nm a).gcd (F.nm b)
  let g := Int.gcd m t
  have gm : (g:ℤ) ∣ m := Int.gcd_dvd_left _ _
  have ga := gm.trans (Int.gcd_dvd_left (F.nm a) (F.nm b))
  have gb := gm.trans (Int.gcd_dvd_right (F.nm a) (F.nm b))
  refine ⟨g,?_,?_⟩
  · have ng : (g:ℤ) ≠ 0 := by
      intro h
      rw [h,zero_dvd_iff] at ga
      have := F.norm a
      simp [ga,ha] at this
    obtain ⟨u,hu⟩ := ga
    obtain ⟨v,hv⟩ := gb
    obtain ⟨s,hs⟩ := Int.gcd_dvd_right (m:ℤ) t
    have dz : (g:R) ∣ z := by
      have := F.test z g s (u*v) ng (by rw [ht,hs]; push_cast; rfl) (by
        rw [bz]; unfold z
        calc
          _ = (a*F.bar a)*(b*F.bar b) := by ring
          _ = _ := by rw [F.norm,F.norm,hu,hv]; push_cast; ring)
      exact_mod_cast this
    have db := map_dvd F.bar dz
    rw [map_natCast] at db
    rw [map_span,Set.image_insert_eq,Set.image_singleton,span_pair_mul_span_pair]
    change span {a * F.bar a, a * F.bar b, b * F.bar a, b * F.bar b} = span {(g:R)}
    rw [
      F.norm,F.norm,mul_comm b,← bz]
    let J : Ideal R := span {(F.nm a:R),z,F.bar z,(F.nm b:R)}
    have ma : (F.nm a:R) ∈ J := subset_span (by simp)
    have mb : (F.nm b:R) ∈ J := subset_span (by simp)
    have mt : (t:R) ∈ J := by
      rw [← ht]; exact J.add_mem (subset_span (by simp)) (subset_span (by simp))
    refine le_antisymm (span_le.mpr ?_) ((span_singleton_le_iff_mem _).mpr
      (bezout J m t (by simpa [m] using bezout J _ _ ma mb) mt))
    intro x hx
    apply mem_span_singleton.mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · rw [hu]; push_cast; exact dvd_mul_right _ _
    · exact dz
    · exact db
    · rw [hv]; push_cast; exact dvd_mul_right _ _
  · intro k ka kb kt pull
    rw [← bz,show a*F.bar b = z from rfl,ht] at kt
    exact Int.dvd_gcd (by exact_mod_cast (Int.dvd_gcd ka kb : k ∣ m)) (pull _ kt t rfl)

lemma least (P : ℤ → Prop) (sub : ∀ x y, P x → P y → P (x-y))
    (mul : ∀ x y, P x → P (y*x)) (ex : ∃ x, x ≠ 0 ∧ P x) :
    ∃ a : ℤ, 0 < a ∧ P a ∧ ∀ x, P x → a ∣ x := by
  classical
  obtain ⟨z,n,h⟩ := ex
  have pos : ∃ m : ℕ, 0 < m ∧ P m := by
    refine ⟨z.natAbs,by omega,?_⟩
    rcases le_total 0 z with p|p
    · rwa [Int.natAbs_of_nonneg p]
    · rw [show (z.natAbs:ℤ) = -z by omega]; simpa using mul z (-1) h
  obtain ⟨p,hp⟩ := Nat.find_spec pos
  let a : ℤ := Nat.find pos
  have pa : 0 < a := by unfold a; omega
  refine ⟨a,pa,hp,fun x hx => Int.dvd_of_emod_eq_zero ?_⟩
  have r : P (x%a) := by rw [Int.emod_def,mul_comm]; exact sub _ _ hx (mul _ _ hp)
  have := Int.emod_nonneg x pa.ne'
  have := Int.emod_lt_of_pos x pa
  by_contra hn
  have := Nat.find_min' pos (m := (x%a).toNat) ⟨by omega,by rwa [Int.toNat_of_nonneg (by omega)]⟩
  unfold a at *
  omega

def elem (x y : ℤ) := (x:R)+y*F.w
omit [IsDomain R] [CharZero R] in
lemma inj {x y u v : ℤ} (e : elem F x y = elem F u v) : x = u ∧ y = v := by
  have := F.unique (x-u) (y-v) (by
    push_cast; unfold elem at e; linear_combination e)
  simpa [sub_eq_zero] using this

omit [CharZero R] in
lemma basis (I : Ideal R) (h : I ≠ ⊥) : ∃ a b c : ℤ, 0 < a ∧ 0 < c ∧
    (↑(c*a):R) ∈ I ∧ elem F (c*b) c ∈ I ∧
    (∀ x y, elem F x y ∈ I → c ∣ y ∧ c*a ∣ x-y*b) := by
  obtain ⟨z,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have nz : F.nm z ≠ 0 := by
    intro e
    have := F.norm z
    simp [e,n] at this
  obtain ⟨A,pA,hA,dA⟩ := least (fun x => (x:R) ∈ I)
    (by intro x y u v; push_cast; exact I.sub_mem u v)
    (by intro x y u; push_cast; exact I.mul_mem_left _ u)
    ⟨F.nm z,nz,by rw [← F.norm]; exact I.mul_mem_right _ m⟩
  let P (y : ℤ) := ∃ x, elem F x y ∈ I
  have PA : P A := ⟨0,by simpa [elem] using I.mul_mem_right F.w hA⟩
  obtain ⟨c,pc,⟨B,hB⟩,dc⟩ := least P (by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u-v,?_⟩
    convert I.sub_mem hu hv using 1; unfold elem; push_cast; ring) (by
    rintro x y ⟨u,hu⟩
    refine ⟨y*u,?_⟩
    convert I.mul_mem_left (y:R) hu using 1; unfold elem; push_cast; ring) ⟨A,pA.ne',PA⟩
  obtain ⟨D,E,rel⟩ := F.rel
  have pb : P (B+c*D) := by
    refine ⟨c*E,?_⟩
    convert I.mul_mem_right F.w hB using 1
    unfold elem; push_cast; linear_combination -(c:R)*rel
  have cb := dvd_sub (dc _ pb) (dvd_mul_right c D)
  rw [add_sub_cancel_right] at cb
  obtain ⟨a,rfl⟩ := dc _ PA
  obtain ⟨b,rfl⟩ := cb
  refine ⟨a,b,c,pos_of_mul_pos_right pA pc.le,pc,hA,hB,?_⟩
  intro x y hy
  obtain ⟨k,rfl⟩ := dc y ⟨x,hy⟩
  refine ⟨dvd_mul_right _ _,dA _ ?_⟩
  convert I.sub_mem hy (I.mul_mem_left (k:R) hB) using 1
  unfold elem; push_cast; ring

omit [IsDomain R] [CharZero R] in
lemma count (I : Ideal R) (a b c : ℤ) (pa : 0 < a) (pc : 0 < c)
    (ha : (↑(c*a):R) ∈ I) (hb : elem F (c*b) c ∈ I)
    (d : ∀ x y, elem F x y ∈ I → c ∣ y ∧ c*a ∣ x-y*b) :
    Finite (R ⧸ I) ∧ (Nat.card (R ⧸ I) : ℤ) = c^2*a := by
  let A := c*a
  have p : 0 < A := mul_pos pc pa
  let S := Fin A.toNat × Fin c.toNat
  let f (z : S) := Ideal.Quotient.mk I (elem F z.1.val z.2.val)
  have bij : Function.Bijective f := by
    constructor
    · intro u v e
      have m := Ideal.Quotient.eq.mp e
      obtain ⟨dy,dx⟩ := d ((u.1.val:ℤ)-v.1.val) ((u.2.val:ℤ)-v.2.val) (by
        convert m using 1; unfold elem; push_cast; ring)
      have uniq (n i j : ℤ) (l : -n < i-j) (r : i-j < n) (dvd : n ∣ i-j) : i=j := by
        obtain ⟨t,eq⟩ := dvd
        rcases lt_trichotomy t 0 with h|h|h <;> nlinarith
      have y := uniq _ _ _ (by omega) (by omega) dy
      rw [y,sub_self,zero_mul,sub_zero] at dx
      change A ∣ _ at dx
      have x := uniq _ _ _ (by omega) (by omega) dx
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro z
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨x,y,rfl⟩ := F.coords r
      let k := y/c
      let X := x-k*(c*b)
      have rem (i n : ℤ) (pn : 0 < n) : ∃ u : Fin n.toNat, (u.val:ℤ) = i-n*(i/n) := by
        have := Int.emod_nonneg i pn.ne'
        have := Int.emod_lt_of_pos i pn
        exact ⟨⟨(i%n).toNat,by omega⟩,by change ((i%n).toNat:ℤ) = _; rw [Int.toNat_of_nonneg (Int.emod_nonneg i pn.ne'),Int.emod_def]⟩
      obtain ⟨u,hu⟩ := rem X A p
      obtain ⟨v,hv⟩ := rem y c pc
      refine ⟨(u,v),Eq.symm (Ideal.Quotient.eq.mpr ?_)⟩
      change (x:R)+y*F.w - elem F u.val v.val ∈ I
      convert I.add_mem (I.mul_mem_left (k:R) hb) (I.mul_mem_left ((X/A:ℤ):R) ha) using 1
      unfold elem; rw [hu,hv]; unfold X A k; push_cast; ring
  let e := Equiv.ofBijective f bij
  refine ⟨Finite.of_surjective f bij.2,?_⟩
  rw [← Nat.card_congr e]
  simp [S,Int.toNat_of_nonneg p.le,Int.toNat_of_nonneg pc.le]
  unfold A; ring

abbrev N (I : Ideal R) := Nat.card (R ⧸ I)

omit [IsDomain R] [CharZero R] in
include F in
lemma pull (g t : ℤ) (h : (g:R) ∣ (t:R)) : g ∣ t := by
  obtain ⟨z,e⟩ := h
  obtain ⟨x,y,rfl⟩ := F.coords z
  exact ⟨x,(inj F (x := t) (y := 0) (u := g*x) (v := g*y) (by
    unfold elem; push_cast; rw [e]; ring)).1⟩

lemma product (I : Ideal R) (h : I ≠ ⊥) :
    Finite (R ⧸ I) ∧ I * map F.bar I = span {(N I:R)} := by
  obtain ⟨a,b,c,pa,pc,ha,hb,d⟩ := basis F I h
  obtain ⟨fin,idx⟩ := count F I a b c pa pc ha hb d
  let t := (b:R)+F.w
  let J : Ideal R := span {(a:R),t}
  have eq : I = span {(c:R)} * J := by
    refine le_antisymm ?_ (span_singleton_mul_le_iff.mpr ?_)
    · intro z hz
      obtain ⟨x,y,rfl⟩ := F.coords z
      obtain ⟨⟨k,rfl⟩,⟨l,hl⟩⟩ := d x y hz
      refine mem_span_singleton_mul.mpr ⟨(l:R)*a+k*t,mem_span_pair.mpr ⟨l,k,rfl⟩,?_⟩
      rw [show x = c*a*l+c*k*b by linarith]
      unfold t; push_cast; ring
    · intro z hz
      obtain ⟨u,v,rfl⟩ := mem_span_pair.mp hz
      convert I.add_mem (I.mul_mem_left u ha) (I.mul_mem_left v hb) using 1
      unfold t elem; push_cast; ring
  have atmem : (a:R) ∈ J := subset_span (by simp)
  have tm : t ∈ J := subset_span (by simp)
  have dn : a ∣ F.nm t := by
    have m : elem F (c*F.nm t) 0 ∈ I := by
      rw [eq]; simp only [elem,Int.cast_zero,zero_mul,add_zero,Int.cast_mul,← F.norm]
      exact mem_span_singleton_mul.mpr ⟨_,J.mul_mem_right _ tm,rfl⟩
    have l := (d _ _ m).2
    rw [zero_mul,sub_zero] at l
    exact (mul_dvd_mul_iff_left pc.ne').mp l
  obtain ⟨g,eg,great⟩ := pair F (a:R) t (by exact_mod_cast pa.ne')
  have ag : a ∣ (g:ℤ) := by
    have a' : (a.toNat:ℤ) = a := Int.toNat_of_nonneg pa.le
    have ar : (a.toNat:R) = a := by exact_mod_cast a'
    suffices a.toNat ∣ g by rw [← a']; exact_mod_cast this
    apply great
    · rw [a']; apply pull F; rw [← F.norm]; exact dvd_mul_right _ _
    · rwa [a']
    · rw [map_intCast,ar]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
    · rintro z l u rfl; apply pull F; rw [Int.cast_natCast]; exact l
  have ga : (g:ℤ) ∣ a := by
    have m : t*(a:R) ∈ J * map F.bar J := Ideal.mul_mem_mul tm
      (by have hm := mem_map_of_mem (F.bar : R →+* R) atmem; rw [map_intCast] at hm; exact hm)
    rw [show J * map F.bar J = _ from eg,mem_span_singleton] at m
    obtain ⟨z,hz⟩ := m
    obtain ⟨x,y,rfl⟩ := F.coords z
    exact ⟨y,(inj F (x := b*a) (y := a) (u := g*x) (v := g*y) (by
      unfold elem; push_cast; unfold t at hz; linear_combination hz)).2⟩
  have ge := Int.dvd_antisymm pa.le (Int.natCast_nonneg g) ag ga
  refine ⟨fin,?_⟩
  have eN : (N I:R) = (c:R)*c*g := by
    have : (N I:ℤ) = c*c*g := by rw [← ge,← sq]; exact idx
    exact_mod_cast this
  rw [eN,eq,Ideal.map_mul,map_span,Set.image_singleton,map_intCast,mul_mul_mul_comm,
    show J * map F.bar J = _ from eg,span_singleton_mul_span_singleton,
    span_singleton_mul_span_singleton]

omit [IsDomain R] [CharZero R] in
include F in
lemma equal (m n : ℕ) (e : span {(m:R)} = span {(n:R)}) : m = n := by
  have aux (a b : ℕ) (l : span {(a:R)} ≤ span {(b:R)}) : b ∣ a := by
    rw [span_singleton_le_iff_mem,mem_span_singleton] at l
    exact_mod_cast pull F b a (by simpa using l)
  exact Nat.dvd_antisymm (aux _ _ e.ge) (aux _ _ e.le)

/-- nt.ideals.norm.proof, the index, conjugate product and both norm laws. -/
theorem norm (I J : Ideal R) (i : I ≠ ⊥) (j : J ≠ ⊥) (z : R) (nz : z ≠ 0) :
    Finite (R ⧸ I) ∧ I * map F.bar I = span {(N I:R)} ∧
    N (I*J) = N I*N J ∧ N (span {z}) = (F.nm z).natAbs := by
  obtain ⟨fin,p⟩ := product F I i
  refine ⟨fin,p,equal F _ _ ?_,equal F _ _ ?_⟩
  · rw [← (product F (I*J) (mul_ne_zero i j)).2,Ideal.map_mul,mul_mul_mul_comm,
      p,(product F J j).2,span_singleton_mul_span_singleton,Nat.cast_mul]
  · rw [← (product F (span {z}) (by simp [nz])).2,map_span,Set.image_singleton,
      span_singleton_mul_span_singleton,show z * (F.bar : R →+* R) z = (F.nm z:R) from F.norm z]
    rcases le_total 0 (F.nm z) with h|h
    · have e := Int.natAbs_of_nonneg h
      rw [show ((F.nm z).natAbs:R) = F.nm z by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (Int.cast : ℤ → R) e]
    · have e : ((F.nm z).natAbs:ℤ) = -F.nm z := by omega
      rw [show ((F.nm z).natAbs:R) = -(F.nm z:R) by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (Int.cast : ℤ → R) e]
      simp
end Arche.Lessons.QuadraticIdeals.Norm
