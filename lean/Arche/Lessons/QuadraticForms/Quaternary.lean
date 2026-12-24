import Mathlib
import Arche.Lessons.QuadraticForms.Shared2

/-! nt.quadratic.hasse-minkowski.proof, steps 1 and 2: forms in at most four variables. -/

namespace Arche.Lessons.QuadraticForms.Quaternary
open Shared Representing Diagonal Local QuadraticMap PadicInt Padic.Squares OddPrimes Shared2 Finset

/-- The form `⟨a₁,…,aₙ⟩` has a zero over `ℚ_v` for every place `v`. -/
def LocalZero {n : ℕ} (a : Fin n → ℚ) : Prop := ∀ v : Place, Isotropic (diag fun i => (a i : v.Completion))

lemma castNe {K : Type*} [Field K] [CharZero K] {a : ℚ} (h : a ≠ 0) : (a : K) ≠ 0 := Rat.cast_ne_zero.mpr h

/-! ### Step 1 -/

/-- A rational number that is a square in `ℝ` and in all `ℚ_p` is a square. -/
lemma globalSquare {c : ℚ} (hc : c ≠ 0) (h : ∀ v : Place, IsSquare (c : v.Completion)) : IsSquare c := by
  obtain ⟨d,s,sf,hs,rfl⟩ := Ternary.rationalPart hc
  have d0 : d ≠ 0 := sf.ne_zero
  -- it is positive
  have pos : 0 < d := by
    have r : IsSquare (((d*s^2 : ℚ)) : ℝ) := h .infinite
    have r' : (0:ℚ) ≤ d*s^2 := by exact_mod_cast r.nonneg
    have : (0:ℚ) ≤ d := by
      by_contra n
      exact absurd r' (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp n) (by positivity)))
    exact lt_of_le_of_ne (by exact_mod_cast this) d0.symm
  -- no prime number has an odd exponent
  have none : d.natAbs = 1 := by
    by_contra n
    obtain ⟨p,hp,k⟩ := Nat.exists_prime_and_dvd n
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m,rfl⟩ := Int.natCast_dvd.mpr k
    have um : IsUnit (m : ℤ_[p]) := by
      rw [unitRed,map_intCast,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
      rintro ⟨e,rfl⟩
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (sf _ ⟨e,by ring⟩)
    have sq : IsSquare (((((p : ℤ)*m : ℤ)*s^2 : ℚ)) : ℚ_[p]) := h (.prime ⟨p,hp⟩)
    have ps : (s : ℚ_[p]) ≠ 0 := castNe hs
    have sq' : IsSquare ((p : ℚ_[p])*((m : ℤ_[p]) : ℚ_[p])) := by
      obtain ⟨t,ht⟩ := sq
      refine ⟨t/s,?_⟩
      push_cast at ht ⊢; field_simp; linear_combination ht
    exact Int.not_even_one ((criterion _ (mul_ne_zero pNe (unitNe um)) (1,(m : ℤ_[p])) ⟨um,by simp⟩).mp sq').1
  have d1 : d = 1 := by omega
  exact ⟨s,by rw [d1]; push_cast; ring⟩

/-- Step 1: at most three variables. -/
theorem atMostThree : (∀ a : Fin 0 → ℚ, ¬ LocalZero a) ∧ (∀ a : Fin 1 → ℚ, (∀ i, a i ≠ 0) → ¬ LocalZero a) ∧
    (∀ a : Fin 2 → ℚ, (∀ i, a i ≠ 0) → LocalZero a → Isotropic (diag a)) ∧
    ∀ a : Fin 3 → ℚ, (∀ i, a i ≠ 0) → LocalZero a → Isotropic (diag a) := by
  refine ⟨fun a h => ?_,fun a ha h => ?_,fun a ha h => ?_,fun a ha h => ?_⟩
  · obtain ⟨x,ne,-⟩ := h .infinite
    exact ne (Subsingleton.elim _ _)
  · obtain ⟨x,ne,e⟩ := h .infinite
    rw [diag_apply,Fin.sum_univ_one] at e
    refine ne (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp e).resolve_left (castNe (ha 0)))
  · rw [twoVariables (ha 0)]
    refine globalSquare (neg_ne_zero.mpr (mul_ne_zero (ha 0) (ha 1))) fun v => ?_
    have := (twoVariables (castNe (ha 0))).mp (h v)
    push_cast; exact this
  · rw [threeVariables (ha 2)]
    refine Ternary.solution (neg_ne_zero.mpr (mul_ne_zero (ha 0) (ha 2))) (neg_ne_zero.mpr (mul_ne_zero (ha 1) (ha 2)))
      fun v => ?_
    have := (threeVariables (castNe (ha 2))).mp (h v)
    unfold symbol
    push_cast; exact hilb_one.mpr this

/-! ### Step 2 -/

/-- Outside a finite set of primes, which contains `2`, all coefficients are units. -/
lemma badPrimes {n : ℕ} (a : Fin n → ℚ) (ha : ∀ i, a i ≠ 0) :
    ∃ S : Finset Nat.Primes, Product.two ∈ S ∧ ∀ p ∉ S, ∀ i, ‖(a i : ℚ_[p])‖ = 1 := by
  classical
  let N := max 2 (univ.sup fun i => max (a i).num.natAbs (a i).den)
  have fin : {p : Nat.Primes | (p : ℕ) ≤ N}.Finite := (Set.finite_Iic N).preimage Subtype.val_injective.injOn
  refine ⟨fin.toFinset,fin.mem_toFinset.mpr (show 2 ≤ N from le_max_left _ _),fun p hp i => ?_⟩
  have big : N < p := by simpa using hp
  have le : max (a i).num.natAbs (a i).den ≤ N :=
    (Finset.le_sup (f := fun i => max (a i).num.natAbs (a i).den) (mem_univ i)).trans (le_max_right _ _)
  have small {m : ℕ} (h0 : m ≠ 0) (hm : m ≤ N) : ‖(m : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff,Nat.Prime.coprime_iff_not_dvd p.2]
    exact fun d => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) d) (by omega)
  have hn : ‖((a i).num : ℚ_[p])‖ = 1 := by
    have := small (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (ha i))) ((le_max_left _ _).trans le)
    rcases Int.natAbs_eq (a i).num with h | h <;> rw [h] <;> simpa using this
  rw [← Rat.num_div_den (a i)]
  push_cast
  rw [norm_div,hn,small (a i).den_ne_zero ((le_max_right _ _).trans le),div_one]

/-- The modulus is `8` for the prime `2`, and `p` for odd `p`. -/
def expo (p : ℕ) : ℕ := if p = 2 then 3 else 1

/-- A unit that is one modulo `8`, or modulo an odd `p`, is a square. -/
lemma nearSquare {p : ℕ} [hp : Fact p.Prime] {y : ℤ_[p]} (hy : IsUnit y) (h : (p : ℤ_[p])^expo p ∣ y-1) : IsSquare y := by
  by_cases h2 : p = 2
  · subst h2
    refine (two y hy).mpr ?_
    rw [show (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2])^expo 2 by simp [expo]; norm_num]; exact h
  · refine (odd h2 y hy).mpr ?_
    rw [show expo p = 1 by simp [expo,h2],pow_one,← Padic.Hensel.residue,map_one] at h
    rw [h]; exact IsSquare.one

/-- The Chinese remainder theorem and Dirichlet's theorem: a prime number outside `S` that is near to given
`p`-adic units for all `p` in `S`. -/
lemma nearPrime (S : Finset Nat.Primes) (w : ∀ p : Nat.Primes, ℤ_[p]) (hw : ∀ p, IsUnit (w p)) :
    ∃ l : Nat.Primes, l ∉ S ∧ ∀ p ∈ S, (((p : ℕ) : ℤ_[p]))^expo p ∣ ((l : ℕ) : ℤ_[p])-w p := by
  classical
  let M (p : Nat.Primes) : ℕ := (p : ℕ)^expo p
  let c (p : Nat.Primes) : ℕ := (toZModPow (expo p) (w p)).val
  have M0 (p) : M p ≠ 0 := pow_ne_zero _ p.2.ne_zero
  have cop : Set.Pairwise (S : Set Nat.Primes) (Function.onFun Nat.Coprime M) := fun p _ q _ ne =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes p.2 q.2).mpr fun e => ne (Subtype.ext e))
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset c M S (fun p _ => M0 p) cop
  have unit : k.Coprime (∏ p ∈ S, M p) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have cc : (c p).Coprime (M p) := by
      obtain ⟨u,hu⟩ := (hw p).map (toZModPow (expo p))
      have := ZMod.val_coe_unit_coprime u
      rw [hu] at this; exact this
    exact (Nat.ModEq.gcd_eq (hk p hp)).trans cc
  obtain ⟨l,big,hl,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (S.sup fun p => (p : ℕ))
    (prod_ne_zero_iff.mpr fun p _ => M0 p) unit
  refine ⟨⟨l,hl⟩,fun h => absurd (Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) h) (not_le.mpr big),fun p hp => ?_⟩
  have m : l ≡ c p [MOD M p] := (hm.of_dvd (dvd_prod_of_mem _ hp)).trans (hk p hp)
  have z : toZModPow (expo p) ((l : ℤ_[p])-w p) = 0 := by
    have : NeZero ((p : ℕ)^expo p) := ⟨M0 p⟩
    rw [map_sub,map_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr m,sub_eq_zero]
    exact ZMod.natCast_zmod_val _
  rwa [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton] at z

/-- The number `t = ℓm` of step 2: it is similar to `t_v` for all `v` in `Σ`, and `m` is a unit at all other places. -/
lemma chooseValue (S : Finset Nat.Primes) (t : ∀ p : Nat.Primes, ℚ_[p]) (ht : ∀ p, t p ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    ∃ (l : Nat.Primes) (m : ℚ), m ≠ 0 ∧ (∀ p ∉ S, ‖(m : ℚ_[p])‖ = 1) ∧
      (∀ p ∈ S, Sim (((l : ℕ)*m : ℚ) : ℚ_[p]) (t p)) ∧ Sim ((((l : ℕ)*m : ℚ)) : ℝ) s := by
  classical
  let P : ℚ := ∏ q ∈ S, ((q : ℕ) : ℚ)^(t q).valuation
  have P0 : 0 < P := prod_pos fun q _ => zpow_pos (by exact_mod_cast q.2.pos) _
  let σ : ℚ := if 0 < s then 1 else -1
  have σ0 : σ ≠ 0 := by unfold σ; split <;> norm_num
  have nσ (p : Nat.Primes) : ‖(σ : ℚ_[p])‖ = 1 := by unfold σ; split <;> simp
  let m := σ*P
  have m0 : m ≠ 0 := mul_ne_zero σ0 P0.ne'
  have norm (p : Nat.Primes) : ‖(m : ℚ_[p])‖ = ∏ q ∈ S, ‖(((q : ℕ) : ℚ) : ℚ_[p])‖^(t q).valuation := by
    simp only [m,P]
    rw [Rat.cast_mul,norm_mul,nσ,one_mul,Rat.cast_prod,norm_prod]
    exact prod_congr rfl fun q _ => by rw [Rat.cast_zpow,norm_zpow]
  have off (p : Nat.Primes) (hp : p ∉ S) : ‖(m : ℚ_[p])‖ = 1 := by
    rw [norm]
    exact prod_eq_one fun q hq => by rw [Product.normOne p q fun e => hp (e ▸ hq),one_zpow]
  have on (p : Nat.Primes) (hp : p ∈ S) : ‖(m : ℚ_[p])‖ = ‖t p‖ := by
    rw [norm,prod_eq_single_of_mem p hp fun q _ ne => by rw [Product.normOne p q ne.symm,one_zpow],
      Padic.norm_eq_zpow_neg_valuation (ht p),Rat.cast_natCast,Padic.norm_p,inv_zpow,zpow_neg]
  -- the units `t_p/m`
  have ex (p : Nat.Primes) : ∃ w : ℤ_[p], IsUnit w ∧ (p ∈ S → (w : ℚ_[p]) = t p/m) := by
    by_cases hp : p ∈ S
    · have n : ‖t p/(m : ℚ_[p])‖ = 1 := by rw [norm_div,on p hp,div_self (norm_ne_zero_iff.mpr (ht p))]
      exact ⟨⟨_,n.le⟩,PadicInt.isUnit_iff.mpr n,fun _ => rfl⟩
    · exact ⟨1,isUnit_one,fun h => absurd h hp⟩
  choose w hw e using ex
  obtain ⟨l,hl,near⟩ := nearPrime S w hw
  refine ⟨l,m,m0,off,fun p hp => ?_,?_⟩
  · -- `ℓm/t_p` is one modulo `p` or modulo `8`
    obtain ⟨i,hi⟩ := (hw p).exists_right_inv
    have ne : (p : ℕ) ≠ l := fun h => hl (Subtype.ext h ▸ hp)
    have ul : IsUnit ((l : ℕ) : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
      exact (Nat.coprime_primes p.2 l.2).mpr ne
    have ui : IsUnit i := IsUnit.of_mul_eq_one (w p) (by rw [mul_comm]; exact hi)
    have sq := nearSquare (y := ((l : ℕ) : ℤ_[p])*i) (ul.mul ui) (by
      obtain ⟨x,hx⟩ := near p hp
      exact ⟨x*i,by linear_combination i*hx+hi⟩)
    have m1 : (m : ℚ_[p]) ≠ 0 := castNe m0
    have hi' : t p/(m : ℚ_[p])*(i : ℚ_[p]) = 1 := by rw [← e p hp]; exact_mod_cast congrArg ((↑) : ℤ_[p] → ℚ_[p]) hi
    have := (integralSquare _ (ul.mul ui)).mpr sq
    unfold Sim
    convert this using 1
    have tp := ht p
    push_cast; field_simp at hi' ⊢; linear_combination -((l : ℕ) : ℚ_[p])*hi'
  · -- the sign is that of `t_∞`
    refine Real.isSquare_iff.mpr ?_
    have lp : (0 : ℝ) < (l : ℕ) := by exact_mod_cast l.2.pos
    have pp : (0 : ℝ) < P := by exact_mod_cast P0
    simp only [m,σ]
    split
    · rename_i h; push_cast; positivity
    · rename_i h
      have : s < 0 := lt_of_le_of_ne (not_lt.mp h) hs
      push_cast; exact (div_pos_of_neg_of_neg (by nlinarith [mul_pos lp pp]) this).le

/-- Step 2 for one of the two pieces: by nt.quadratic.ternary the place `ℓ` can be neglected. -/
lemma pieceValue {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) {S : Finset Nat.Primes} (h2 : Product.two ∈ S)
    (ua : ∀ p ∉ S, ‖(a : ℚ_[p])‖ = 1) (ub : ∀ p ∉ S, ‖(b : ℚ_[p])‖ = 1) {l : Nat.Primes} {m : ℚ} (hm : m ≠ 0)
    (um : ∀ p ∉ S, ‖(m : ℚ_[p])‖ = 1) {t : ∀ p : Nat.Primes, ℚ_[p]} (ht : ∀ p, t p ≠ 0) {s : ℝ} (hs : s ≠ 0)
    (sim : ∀ p ∈ S, Sim (((l : ℕ)*m : ℚ) : ℚ_[p]) (t p)) (simR : Sim ((((l : ℕ)*m : ℚ)) : ℝ) s)
    (val : ∀ p : Nat.Primes, ∃ x, diag ![(a : ℚ_[p]),(b : ℚ_[p])] x = t p)
    (valR : ∃ x, diag ![(a : ℝ),(b : ℝ)] x = s) : ∃ x, diag ![a,b] x = (l : ℕ)*m := by
  have t0 : ((l : ℕ)*m : ℚ) ≠ 0 := mul_ne_zero (by exact_mod_cast l.2.ne_zero) hm
  rw [pairSymbol two_ne_zero ha hb t0,hilb_one]
  refine (Ternary.ternary _ _ (mul_ne_zero ha t0) (mul_ne_zero hb t0)).2 (.prime l) fun v hv => ?_
  cases v with
  | infinite =>
    have := (pairSymbol two_ne_zero (castNe ha) (castNe hb) (castNe t0)).mp (valueSim hs (castNe t0) simR valR)
    rw [symbol_infinite,Rat.cast_mul a,Rat.cast_mul b]; exact this
  | prime p =>
    by_cases hp : p ∈ S
    · have := (pairSymbol two_ne_zero (castNe ha) (castNe hb) (castNe t0)).mp
        (valueSim (ht p) (castNe t0) (sim p hp) (val p))
      rw [symbol_prime,Rat.cast_mul a,Rat.cast_mul b]; exact this
    · have pl : p ≠ l := fun e => hv (by rw [e])
      have ut : ‖(((l : ℕ)*m : ℚ) : ℚ_[p])‖ = 1 := by
        rw [Rat.cast_mul,norm_mul,um p hp,Product.normOne p l pl,one_mul]
      refine Product.unitPlace p (fun e => hp ?_) ?_ ?_
      · rw [show p = Product.two from Subtype.ext e]; exact h2
      · rw [Rat.cast_mul,norm_mul,ua p hp,ut,one_mul]
      · rw [Rat.cast_mul,norm_mul,ub p hp,ut,one_mul]

/-- The two pieces have a common value over `ℚ_v`, by nt.quadratic.representing. -/
lemma localCommon {n : ℕ} {a : Fin (n+3) → ℚ} (ha : ∀ i, a i ≠ 0) (h : LocalZero a) (v : Place) :
    ∃ t : v.Completion, t ≠ 0 ∧ (∃ x, diag ![(a 0 : v.Completion),(a 1 : v.Completion)] x = t) ∧
      ∃ y, diag (fun i : Fin (n+1) => ((-a i.succ.succ : ℚ) : v.Completion)) y = t := by
  have two : (2 : v.Completion) ≠ 0 := two_ne_zero
  have c := common two (nondegenerate two fun i => ?_) (nondegenerate two fun i => ?_) (cut (n := n+1) (h v))
  · obtain ⟨t,ht,hx,y,hy⟩ := c
    refine ⟨t,ht,hx,y,?_⟩
    rw [← hy]; congr 2; funext i; exact Rat.cast_neg _
  · fin_cases i
    · exact castNe (ha 0)
    · exact castNe (ha 1)
  · exact neg_ne_zero.mpr (castNe (ha _))

/-- Step 2: four variables. -/
theorem four (a : Fin 4 → ℚ) (ha : ∀ i, a i ≠ 0) (h : LocalZero a) : Isotropic (diag a) := by
  obtain ⟨S,h2,unit⟩ := badPrimes a ha
  have loc := localCommon ha h
  have locP (p : Nat.Primes) : ∃ t : ℚ_[p], t ≠ 0 ∧ (∃ x, diag ![(a 0 : ℚ_[p]),(a 1 : ℚ_[p])] x = t) ∧
      ∃ y, diag ![((-a 2 : ℚ) : ℚ_[p]),((-a 3 : ℚ) : ℚ_[p])] y = t := by
    obtain ⟨t,ht,hx,y,hy⟩ := loc (.prime p)
    refine ⟨t,ht,hx,y,?_⟩
    rw [← hy]; congr 2; funext i; fin_cases i <;> rfl
  have locR : ∃ t : ℝ, t ≠ 0 ∧ (∃ x, diag ![(a 0 : ℝ),(a 1 : ℝ)] x = t) ∧
      ∃ y, diag ![((-a 2 : ℚ) : ℝ),((-a 3 : ℚ) : ℝ)] y = t := by
    obtain ⟨t,ht,hx,y,hy⟩ := loc .infinite
    refine ⟨t,ht,hx,y,?_⟩
    rw [← hy]; congr 2; funext i; fin_cases i <;> rfl
  choose t ht hh hg using locP
  obtain ⟨s,hs,hhR,hgR⟩ := locR
  obtain ⟨l,m,hm,um,sim,simR⟩ := chooseValue S t ht hs
  have neg (i) (p) (hp : p ∉ S) : ‖((-a i : ℚ) : ℚ_[p])‖ = 1 := by rw [Rat.cast_neg,norm_neg]; exact unit p hp i
  have v1 := pieceValue (ha 0) (ha 1) h2 (fun p hp => unit p hp 0) (fun p hp => unit p hp 1) hm um ht hs sim simR hh hhR
  have v2 := pieceValue (neg_ne_zero.mpr (ha 2)) (neg_ne_zero.mpr (ha 3)) h2 (neg 2) (neg 3) hm um ht hs sim simR hg hgR
  refine join (mul_ne_zero (by exact_mod_cast l.2.ne_zero) hm) v1 ?_
  rwa [show (fun i : Fin 2 => -a i.succ.succ) = ![-a 2,-a 3] by funext i; fin_cases i <;> rfl]

end Arche.Lessons.QuadraticForms.Quaternary
