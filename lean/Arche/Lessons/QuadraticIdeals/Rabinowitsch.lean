import Mathlib
namespace Arche.Lessons.QuadraticIdeals.Rabinowitsch
open QuadraticAlgebra Ideal
abbrev R (q : ℕ) := QuadraticAlgebra ℤ (-(q:ℤ)) 1
def F (q : ℕ) (n : ℤ) := n^2+n+q
def Test (q : ℕ) := ∀ n : ℕ, n+2 ≤ q → Nat.Prime (n^2+n+q)
def Free (q : ℕ) := ∀ p : ℕ, p.Prime → (p:ℝ) ≤ 2/Real.pi*Real.sqrt (4*q-1) →
  ∀ n : ℤ, ¬ (p:ℤ) ∣ F q n

lemma lower {q : ℕ} (h : 2 ≤ q) (x y : ℤ) (hy : y ≠ 0) :
    (q:ℤ) ≤ x^2+x*y+q*y^2 := by
  have t : 1 ≤ y^2 := by have := sq_pos_of_ne_zero hy; omega
  nlinarith [sq_nonneg (2*x+y),mul_nonneg (show (0:ℤ) ≤ 4*q-1 by omega)
    (sub_nonneg.mpr t)]

-- The split ideal (p,n+η), described by the kernel of evaluation at -n.
def rootIdeal (q p : ℕ) (n : ℤ) (h : (p:ℤ) ∣ F q n) : Ideal (R q) where
  carrier := {z | (p:ℤ) ∣ z.re-n*z.im}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (p:ℤ) ∣ (x+y).re-n*(x+y).im
    simp only [re_add,im_add]
    rw [show x.re+y.re-n*(x.im+y.im) = (x.re-n*x.im)+(y.re-n*y.im) by ring]
    exact dvd_add hx hy
  smul_mem' := by
    intro x y hy
    change (p:ℤ) ∣ (x*y).re-n*(x*y).im
    convert dvd_sub (dvd_mul_of_dvd_right (show (p:ℤ) ∣ y.re-n*y.im from hy)
      (x.re-n*x.im)) (dvd_mul_of_dvd_left h (x.im*y.im)) using 1
    simp [F]; ring

lemma generator {q p : ℕ} (hq : 2 ≤ q) (hp : p.Prime) (n : ℤ)
    (h : (p:ℤ) ∣ F q n) (pid : IsPrincipalIdealRing (R q)) : q ≤ p := by
  let I := rootIdeal q p n h
  obtain ⟨z,e⟩ := (pid.principal I).principal
  have hz : (p:ℤ) ∣ z.re-n*z.im := show z ∈ I by rw [e]; exact mem_span_singleton_self _
  have div : (p:ℤ) ∣ QuadraticAlgebra.norm z := by
    convert dvd_add (dvd_mul_of_dvd_left hz (z.re+(n+1)*z.im))
      (dvd_mul_of_dvd_left h (z.im^2)) using 1
    simp [norm_def,F]; ring
  have m : (p:R q) ∈ I := by
    change (p:ℤ) ∣ (p:R q).re-n*(p:R q).im
    simp
  have t : (⟨n,1⟩ : R q) ∈ I := by change (p:ℤ) ∣ n-n*1; simp
  rw [e,mem_span_singleton] at m t
  obtain ⟨w,ew⟩ := m
  have r := congrArg QuadraticAlgebra.norm ew
  rw [map_mul] at r
  have np : QuadraticAlgebra.norm (p:R q) = (p:ℤ)*p := by simp [norm_def]
  rw [np] at r
  obtain ⟨k,hk⟩ := div
  rw [hk,mul_assoc] at r
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have f := mul_left_cancel₀ pp.ne_zero r
  have uk : IsUnit k := by
    rcases pp.irreducible.isUnit_or_isUnit f with a|b
    · exact a
    have u := isUnit_iff_norm_isUnit.mpr b
    have v : (p:R q) ∣ z := by rw [ew]; exact (associated_mul_unit_right _ _ u).symm.dvd
    obtain ⟨a,ha⟩ := dvd_trans v t
    have im := congrArg QuadraticAlgebra.im ha
    simp at im
    exact (pp.not_isUnit (isUnit_of_dvd_one ⟨a.im,im⟩)).elim
  have nz : z.im ≠ 0 := by
    intro i
    rw [i,mul_zero,sub_zero] at hz
    obtain ⟨l,hl⟩ := hz
    rw [norm_def,i,hl] at hk
    have : k = (p:ℤ)*(l*l) := by
      apply mul_left_cancel₀ pp.ne_zero
      rw [← hk]; ring
    exact pp.not_isUnit (isUnit_of_dvd_unit ⟨_,this⟩ uk)
  have l := lower hq z.re z.im nz
  rw [norm_def] at hk
  rcases Int.isUnit_iff.mp uk with u|u <;> rw [u] at hk <;> nlinarith

lemma forward {q : ℕ} (hq : 2 ≤ q) (pid : IsPrincipalIdealRing (R q)) : Test q := by
  intro n hn
  let m := n^2+n+q
  have gt : 1 < m := by unfold m; omega
  have lt : m < q^2 := by unfold m; nlinarith
  by_contra h
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < m) h
  have dv : (m.minFac:ℤ) ∣ F q n := by unfold F; exact_mod_cast Nat.minFac_dvd m
  have := generator hq hp n dv pid
  nlinarith

-- Primitive ideals (a,n+η), index a. A norm-a element is a generator.
def Rep (q : ℕ) (a n : ℤ) := ∃ x y : ℤ, (a*x+n*y)^2+(a*x+n*y)*y+q*y^2 = a

-- Inert primes: if p divides z z̄ then the principal prime (p)
-- divides (z). This is the norm test used on a primitive representative.
lemma inert {q p : ℕ} (h : Free q) (hp : p.Prime)
    (b : (p:ℝ) ≤ 2/Real.pi*Real.sqrt (4*q-1)) (z : R q)
    (d : (p:ℤ) ∣ QuadraticAlgebra.norm z) : (p:R q) ∣ z := by
  let : Fact p.Prime := ⟨hp⟩
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
  simp [norm_def] at e
  have y : (z.im : ZMod p) = 0 := by
    by_contra v
    let r := (z.re:ZMod p)/z.im
    apply h p hp b r.val
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [F,Int.cast_add,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
    unfold r
    field_simp
    linear_combination e
  have x : (z.re : ZMod p) = 0 := by simpa [y] using e
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp x
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp y
  exact ⟨⟨u,v⟩,by ext <;> simp [hu,hv]⟩

-- The principal integer factor c in the ideal basis is already removed.
-- Any prime p dividing the remaining index would force (p) to divide
-- the primitive ideal, impossible because n+η has second coordinate 1.
lemma smallPrimitive {q a : ℕ} (free : Free q) (ha : 0 < a) (n : ℤ)
    (dv : (a:ℤ) ∣ F q n) (small : (a:ℝ) ≤ 2/Real.pi*Real.sqrt (4*q-1)) : a = 1 := by
  by_contra v
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd v
  have b := le_trans (show (p:ℝ) ≤ a by exact_mod_cast Nat.le_of_dvd ha d) small
  have t : (p:ℤ) ∣ F q n := dvd_trans (by exact_mod_cast d : (p:ℤ) ∣ a) dv
  have e : QuadraticAlgebra.norm (⟨n,1⟩ : R q) = F q n := by simp [norm_def,F,sq]
  obtain ⟨w,hw⟩ := inert free hp b ⟨n,1⟩ (e.symm ▸ t)
  have i := congrArg im hw
  simp at i
  exact (Int.prime_iff_natAbs_prime.mpr (show (p:ℤ).natAbs.Prime by simpa using hp)).not_isUnit
    (isUnit_of_dvd_one ⟨w.im,i⟩)

lemma reduction {q : ℕ} (hq : 2 ≤ q) (free : Free q) (a : ℕ) (ha : 0 < a)
    (n : ℤ) (dv : (a:ℤ) ∣ F q n) : Rep q a n := by
  induction a using Nat.strong_induction_on generalizing n with
  | ind a ih =>
    by_cases small : (a:ℝ) ≤ 2/Real.pi*Real.sqrt (4*q-1)
    · rw [smallPrimitive free ha n dv small]
      exact ⟨1,0,by simp⟩
    -- Reduce to a smaller representative by centering n and exchanging columns.
    let r := n.bmod a
    let l := n.bdiv a
    have e : r+(a:ℤ)*l = n := Int.bmod_add_bdiv n a
    have dr : (a:ℤ) ∣ F q r := by
      rw [← e] at dv
      convert dvd_sub dv (dvd_mul_right (a:ℤ) (2*r*l+a*l^2+l)) using 1
      unfold F; ring
    obtain ⟨c,hc⟩ := dr
    unfold F at hc
    have pos : 0 < c := by
      have := lower hq r 1 (by decide)
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) h]
    have bound : 4*(q:ℤ)-1 < 3*(a:ℤ)^2 := by
      have g : Real.sqrt (4*q-1) < (1.6:ℝ)*a := by
        have u := (div_mul_eq_mul_div (2:ℝ) Real.pi (Real.sqrt (4*q-1)))
        rw [u] at small
        have t := (div_lt_iff₀ Real.pi_pos).mp (lt_of_not_ge small)
        nlinarith [Real.pi_lt_d2,show (0:ℝ) < a by positivity]
      have h : (0:ℝ) ≤ 4*q-1 := by
        have : (2:ℝ) ≤ q := by exact_mod_cast hq
        linarith
      have b : 4*(q:ℝ)-1 < 3*(a:ℝ)^2 := by
        nlinarith [Real.sq_sqrt h,Real.sqrt_nonneg (4*q-1)]
      exact_mod_cast b
    have lo : -(a:ℤ) ≤ 2*r+1 := by have := Int.le_bmod (x:=n) ha; unfold r; omega
    have hi : 2*r+1 ≤ (a:ℤ) := by have := Int.bmod_le (x:=n) ha; unfold r; omega
    have lt : c < a := by
      by_contra! t
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo),
        mul_le_mul_of_nonneg_left t (Int.natCast_nonneg a)]
    obtain ⟨x,y,h⟩ := ih c.toNat (by omega) (by omega) r
      ⟨a,by rw [Int.toNat_of_nonneg pos.le]; unfold F; rw [hc,mul_comm]⟩
    rw [Int.toNat_of_nonneg pos.le] at h
    refine ⟨y-l*x,x,?_⟩
    rw [← e]
    apply mul_left_cancel₀ pos.ne'
    linear_combination (a:ℤ)*h + (c*x^2-a*y^2)*hc

lemma integralGenerator (I : Ideal ℤ) : ∃ a : ℕ, ∀ x : ℤ, x ∈ I ↔ (a:ℤ) ∣ x := by
  obtain ⟨z,e⟩ := (IsPrincipalIdealRing.principal I).principal
  refine ⟨z.natAbs,fun x => ?_⟩
  rw [e,mem_span_singleton,Int.natCast_natAbs,abs_dvd]

lemma basis {q : ℕ} (hq : 2 ≤ q) (I : Ideal (R q)) (ne : I ≠ ⊥) :
    ∃ (c : ℤ) (a : ℕ) (n : ℤ), 0 < a ∧ (a:ℤ) ∣ F q n ∧
    ∀ z : R q, z ∈ I ↔ ∃ x y : ℤ, z = ⟨c*(a*x+n*y),c*y⟩ := by
  let H : Ideal ℤ := {
    carrier := {y | ∃ x, (⟨x,y⟩ : R q) ∈ I}
    zero_mem' := ⟨0,I.zero_mem⟩
    add_mem' := by
      rintro y z ⟨x,h⟩ ⟨w,g⟩
      exact ⟨x+w,I.add_mem h g⟩
    smul_mem' := by
      rintro r y ⟨x,h⟩
      exact ⟨r*x,I.smul_of_tower_mem r h⟩ }
  obtain ⟨b,hb⟩ := integralGenerator H
  let c : ℤ := b
  have real (z : R q) (h : z ∈ I) : c ∣ z.re := by
    have t := I.mul_mem_left (⟨0,1⟩ : R q) h
    have e := (hb _).mp (show ((⟨0,1⟩ : R q)*z).im ∈ H from ⟨_,t⟩)
    simp at e
    simpa [c] using (dvd_sub e ((hb z.im).mp ⟨z.re,h⟩))
  have cn : c ≠ 0 := by
    intro e
    apply ne
    rw [eq_bot_iff]
    intro z h
    have a := real z h
    have d : c ∣ z.im := (hb _).mp ⟨z.re,h⟩
    rw [e,zero_dvd_iff] at a d
    exact show z = 0 from QuadraticAlgebra.ext a d
  obtain ⟨u,hu⟩ := (show ∃ u, (⟨u,c⟩ : R q) ∈ I from (hb c).mpr (dvd_refl _))
  obtain ⟨n,en⟩ := real _ hu
  change u = c*n at en
  subst u
  let L : Ideal ℤ := {
    carrier := {x | (⟨c*x,0⟩ : R q) ∈ I}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change (⟨c*(x+y),0⟩ : R q) ∈ I
      rw [mul_add]
      simpa using I.add_mem (show (⟨c*x,0⟩ : R q) ∈ I from hx) (show (⟨c*y,0⟩ : R q) ∈ I from hy)
    smul_mem' := by
      intro r x hx
      change (⟨c*(r*x),0⟩ : R q) ∈ I
      rw [mul_left_comm]
      simpa using I.smul_of_tower_mem r (show (⟨c*x,0⟩ : R q) ∈ I from hx) }
  obtain ⟨a,ha⟩ := integralGenerator L
  have d : (a:ℤ) ∣ F q n := by
    apply (ha _).mp
    change (⟨c*F q n,0⟩ : R q) ∈ I
    convert I.mul_mem_left (⟨n+1,-1⟩ : R q) hu using 1
    ext <;> simp [F] <;> ring
  have pos : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega,Nat.cast_zero,zero_dvd_iff] at d
    unfold F at d
    have := lower hq n 1 (by decide)
    nlinarith
  refine ⟨c,a,n,pos,d,fun z => ?_⟩
  constructor
  · intro h
    obtain ⟨y,ey⟩ := (hb z.im).mp ⟨z.re,h⟩
    obtain ⟨w,ew⟩ := real z h
    have l : w-n*y ∈ L := by
      change (⟨c*(w-n*y),0⟩ : R q) ∈ I
      convert I.sub_mem h (I.smul_of_tower_mem y hu) using 1
      ext <;> simp [ew,ey,c] <;> ring
    obtain ⟨x,ex⟩ := (ha _).mp l
    exact ⟨x,y,QuadraticAlgebra.ext (by simp [ew,← ex]) ey⟩
  rintro ⟨x,y,rfl⟩
  have m : (⟨c*(a*x),0⟩ : R q) ∈ I := (ha _).mpr (dvd_mul_right _ _)
  convert I.add_mem m (I.smul_of_tower_mem y hu) using 1
  ext <;> simp <;> ring

lemma principal {q : ℕ} (hq : 2 ≤ q) (free : Free q) : IsPrincipalIdealRing (R q) := by
  constructor
  intro I
  by_cases ne : I = ⊥
  · subst I; infer_instance
  obtain ⟨c,a,n,ha,d,b⟩ := basis hq I ne
  obtain ⟨x,y,h⟩ := reduction hq free a ha n d
  obtain ⟨k,e⟩ := d
  unfold F at e
  let z : R q := ⟨c*(a*x+n*y),c*y⟩
  refine ⟨⟨z,le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((b z).mpr ⟨x,y,rfl⟩)))⟩⟩
  intro w hw
  obtain ⟨u,v,rfl⟩ := (b w).mp hw
  apply mem_span_singleton.mpr
  refine ⟨⟨a*x*u+n*x*v+(n+1)*y*u+k*y*v,x*v-y*u⟩,?_⟩
  have t : (a:ℤ)*x^2+(2*n+1)*x*y+k*y^2 = 1 := by
    apply mul_left_cancel₀ (show (a:ℤ) ≠ 0 by omega)
    linear_combination h - y^2*e
  ext <;> simp [z]
  · linear_combination -c*(a*u+n*v)*t + (c*x*v*y-c*u*y^2)*e
  · linear_combination -c*v*t

lemma residue (q p : ℕ) (n : ℤ) (h : (p:ℤ) ∣ F q n) (hp : 0 < p) :
    ∃ r : ℕ, r < p ∧ p ∣ r^2+r+q := by
  have a := Int.emod_nonneg n (show (p:ℤ) ≠ 0 by omega)
  have b := Int.emod_lt_of_pos n (show (0:ℤ) < p by omega)
  let r := (n % p).toNat
  have m : (r:ℤ) ≡ n [ZMOD (p:ℤ)] := by
    unfold r; rw [Int.toNat_of_nonneg a]; exact Int.emod_emod _ _
  have g : F q r ≡ F q n [ZMOD (p:ℤ)] := ((m.pow 2).add m).add_right _
  refine ⟨r,by unfold r; omega,?_⟩
  have t : (p:ℤ) ∣ F q r := Int.dvd_of_emod_eq_zero (Eq.trans g (Int.emod_eq_zero_of_dvd h))
  unfold F at t
  exact_mod_cast t

lemma bound {q : ℕ} {u : ℝ} (hu : 0 < u) (h : 4*(4*(q:ℝ)-1) < (3.14*u)^2)
    (hq : 2 ≤ q) : 2/Real.pi*Real.sqrt (4*q-1) < u := by
  rw [div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
  have l : (2:ℝ) ≤ q := by exact_mod_cast hq
  have e := Real.sq_sqrt (show 0 ≤ 4*(q:ℝ)-1 by linarith)
  have t : 2*Real.sqrt (4*q-1) < 3.14*u := by
    by_contra! j
    nlinarith
  nlinarith [Real.pi_gt_d2]

lemma exclude {q : ℕ} (hq : 2 ≤ q) (test : Test q) : Free q := by
  intro p hp le n h
  have t : (2:ℝ) ≤ q := by exact_mod_cast hq
  have pq : p < q := by
    have := lt_of_le_of_lt le (bound (u:=q) (by linarith) (by nlinarith) hq)
    exact_mod_cast this
  obtain ⟨r,hr,d⟩ := residue q p n h hp.pos
  rcases (test r (by omega)).eq_one_or_self_of_dvd p d with e|e
  · exact hp.ne_one e
  omega

/-- nt.ideals.rabinowitsch.proof, steps 1–3. The argument also works in nonmaximal orders. -/
theorem criterion {q : ℕ} (hq : 2 ≤ q) : Test q ↔ IsPrincipalIdealRing (R q) :=
  ⟨fun h => principal hq (exclude hq h),forward hq⟩

def six (q : ℕ) := q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 41
def ceiling (q : ℕ) : ℕ :=
  if q = 2 then 2 else if q = 3 ∨ q = 5 then 3 else if q = 11 then 5 else if q = 17 then 6 else 9

/-- nt.ideals.rabinowitsch.proof, step 4. Check only residues at primes below each bound. -/
theorem examples (q : ℕ) (h : six q) : Test q ∧ IsPrincipalIdealRing (R q) := by
  have hq : 2 ≤ q := by unfold six at h; omega
  have u : 2/Real.pi*Real.sqrt (4*q-1) < ceiling q := by
    apply bound _ _ hq <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [ceiling]
  have free : Free q := by
    intro p hp le n d
    obtain ⟨r,hr,dv⟩ := residue q p n d hp.pos
    have t : p < ceiling q := by exact_mod_cast lt_of_le_of_lt le u
    have chk : ∀ i : Fin (ceiling q), i.val.Prime → ∀ j : Fin i.val,
        ¬ i.val ∣ j.val^2+j.val+q := by
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact chk ⟨p,t⟩ hp ⟨r,hr⟩ dv
  exact ⟨forward hq (principal hq free),principal hq free⟩

/-- nt.ideals.rabinowitsch.proof, final polynomial range and first failure. -/
theorem fortyOne : (∀ n : ℕ, n ≤ 39 → Nat.Prime (n^2+n+41)) ∧
    (40:ℕ)^2+40+41 = 41^2 := ⟨fun n h => (examples 41 (by unfold six; omega)).1 n (by omega),by decide⟩
/-- nt.ideals.not-euclidean.proof, opening application at q = 5. -/
theorem nineteen : IsPrincipalIdealRing (R 5) := (examples 5 (by unfold six; omega)).2



/-- nt.ideals.rabinowitsch.proof. Equivalence for fundamental discriminants,
the six simultaneous cases and the final two values of the prime range. -/
theorem rabinowitsch :
    (∀ q : ℕ, 2 ≤ q → Squarefree (4*q-1) → (Test q ↔ IsPrincipalIdealRing (R q))) ∧
    (∀ q, six q → Test q ∧ IsPrincipalIdealRing (R q)) ∧
    (∀ n : ℕ, n ≤ 39 → Nat.Prime (n^2+n+41)) ∧ (40:ℕ)^2+40+41 = 41^2 :=
  ⟨fun _ h _ => criterion h,examples,fortyOne⟩
end Arche.Lessons.QuadraticIdeals.Rabinowitsch
