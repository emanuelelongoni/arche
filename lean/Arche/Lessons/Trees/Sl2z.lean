import Mathlib
import Arche.Lessons.Trees.AmalgamTree
import Arche.Lessons.Trees.FiniteFixes
import Arche.Lessons.Trees.Torsion

namespace Arche.Lessons.Trees.Sl2z

open Matrix ModularGroup Subgroup
abbrev M := Matrix.SpecialLinearGroup (Fin 2) ℤ
def U : M := .mk !![0,-1;1,1] (by simp [det_fin_two_of])

lemma neg : (-1 : M) ≠ 1 := by
  intro e
  exact (show (-1 : M) 0 0 ≠ (1 : M) 0 0 by decide) (congrArg (fun m : M => m 0 0) e)

/-- grp.trees.eg-sl2z, the two matrix orders. -/
theorem orders : S^2 = -1 ∧ U^3 = -1 ∧ orderOf S = 4 ∧ orderOf U = 6 := by
  have sq : S^2 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have cube : U^3 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have u2 : U^2 ≠ 1 := by
    intro e
    exact (show (U^2 : M) 0 0 ≠ (1 : M) 0 0 by decide) (congrArg (fun m : M => m 0 0) e)
  have f : (-1 : M)^2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨sq,cube,?_,?_⟩
  · apply orderOf_eq_of_pow_and_pow_div_prime
    · rw [show 4 = 2*2 by rfl, pow_mul,sq,f]
    · intro p hp hd
      have := hp.two_le
      have := Nat.le_of_dvd (by decide : 0 < 4) hd
      interval_cases p <;> first | contradiction | exact sq ▸ neg
  · apply orderOf_eq_of_pow_and_pow_div_prime
    · rw [show 6 = 3*2 by rfl,pow_mul,cube,f]
    · intro p hp hd
      have := hp.two_le
      have := Nat.le_of_dvd (by decide : 0 < 6) hd
      interval_cases p
      · exact fun h => neg (cube.symm.trans h)
      · exact u2
      all_goals norm_num at hd
      norm_num at hp

variable {P : Type} [Group P] (s u : P)
-- Universal property on cyclic generators, with their involutions identified.
structure Amalgam : Prop where
  gen : closure {s,u} = ⊤
  four : s^4 = 1
  common : s^2 = u^3
  extend : ∀ (Q : Type) [Group Q] (a b : Q), a^4 = 1 → a^2 = b^3 →
    ∃ f : P →* Q, f s = a ∧ f u = b

lemma central (h : Amalgam s u) : (zpowers (s^2)).Normal := by
  apply normal_of_le_center
  rw [zpowers_le,mem_center_iff]
  have sub : closure {s,u} ≤ centralizer {s^2} := by
    rw [closure_le]
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe,mem_centralizer_iff]
      simp [pow_succ,mul_assoc]
    · have e : x = u := hx
      subst x
      rw [SetLike.mem_coe,mem_centralizer_iff,h.common]
      simp [pow_succ,mul_assoc]
  intro x
  exact (mem_centralizer_iff.mp (sub (h.gen.symm ▸ mem_top x)) _ rfl).symm

/-- grp.trees.eg-sl2z, the quotient has the universal property of C₂ ∗ C₃. -/
theorem projective (h : Amalgam s u) (Q : Type) [Group Q] (a b : Q)
    (ha : a^2 = 1) (hb : b^3 = 1) :
    let N := zpowers (s^2)
    letI := central s u h
    ∃! f : P ⧸ N →* Q, f s = a ∧ f u = b := by
  let N := zpowers (s^2)
  let : N.Normal := central s u h
  obtain ⟨f,fs,fu⟩ := h.extend Q a b
    (by rw [show 4 = 2*2 by rfl,pow_mul,ha,one_pow]) (ha.trans hb.symm)
  have ker : N ≤ f.ker := zpowers_le.mpr (by rw [MonoidHom.mem_ker,map_pow,fs,ha])
  refine ⟨QuotientGroup.lift N f ker, ⟨fs,fu⟩, ?_⟩
  rintro g ⟨gs,gu⟩
  have eq : g.comp (QuotientGroup.mk' N) = f := by
    apply MonoidHom.eq_of_eqOn_dense h.gen
    rintro x (rfl | hx)
    · exact gs.trans fs.symm
    · have : x = u := hx
      subst x
      exact gu.trans fu.symm
  ext x
  exact DFunLike.congr_fun eq x

-- The two consequences of the cited free product, expressed before quotienting.
structure ProjectiveFree : Prop where
  extend : ∀ (Q : Type) [Group Q] (a b : Q), a^2 = 1 → b^3 = 1 →
    ∃ f : M →* Q, f S = a ∧ f U = b
  generate : ∀ H : Subgroup M, S ∈ H → U ∈ H → ∀ x : M, x ∈ H ∨ (-1 : M)*x ∈ H

/-- grp.trees.eg-sl2z, the canonical map from the cyclic amalgam. -/
theorem identify (h : Amalgam s u) (psl : ProjectiveFree) :
    ∃ e : P ≃* M, e s = S ∧ e u = U := by
  classical
  obtain ⟨sq,cube,os,_⟩ := orders
  obtain ⟨f,fs,fu⟩ := h.extend M S U (os ▸ pow_orderOf_eq_one S) (sq.trans cube.symm)
  let N := zpowers (s^2)
  let : N.Normal := central s u h
  let q := QuotientGroup.mk' N
  have qs : q s ^ 2 = 1 := by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (mem_zpowers _)
  have qu : q u ^ 3 = 1 := by rw [← map_pow, ← h.common, map_pow, qs]
  obtain ⟨r,rs,ru⟩ := psl.extend (P ⧸ N) (q s) (q u) qs qu
  have desc : r.comp f = q := by
    apply MonoidHom.eq_of_eqOn_dense h.gen
    rintro x (rfl | hx)
    · rw [MonoidHom.comp_apply,fs,rs]
    · have : x = u := hx
      rw [this,MonoidHom.comp_apply,fu,ru]
  have ker : f.ker ≤ N := by
    intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    change q x = 1
    rw [← desc,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]
  have image : f (s^2) = -1 := by rw [map_pow,fs,sq]
  have zorder : orderOf (s^2) = 2 := by
    apply orderOf_eq_of_pow_and_pow_div_prime
    · rw [← pow_mul]; exact h.four
    · intro p hp hd
      have e : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
      rw [e, Nat.div_self (by decide : 0 < 2), pow_one]
      intro he
      exact neg (image.symm.trans (by rw [he,map_one]))
  have inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff,eq_bot_iff]
    intro x hx
    have hz : IsOfFinOrder (s^2) := orderOf_pos_iff.mp (by omega)
    have hx' := hz.mem_zpowers_iff_mem_range_orderOf.mp (ker hx)
    rw [zorder] at hx'
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx'
    have lt := Finset.mem_range.mp hn
    interval_cases n
    · simp
    · rw [pow_one] at hx
      exact (neg (image.symm.trans (MonoidHom.mem_ker.mp hx))).elim
  have onto : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top,Subgroup.eq_top_iff']
    intro x
    rcases psl.generate f.range ⟨s,fs⟩ ⟨u,fu⟩ x with hx|hx
    · exact hx
    · exact (f.range.mul_mem_cancel_left ⟨s^2,image⟩).mp hx
  exact ⟨MulEquiv.ofBijective f ⟨inj,onto⟩,fs,fu⟩

def Allowed (n : ℕ) := n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6

/-- grp.trees.eg-sl2z, finite subgroup classification using the tree theorem. -/
theorem classify (h : Amalgam s u) (psl : ProjectiveFree)
    (trees : ∀ H : Subgroup P, Finite H → ∃ t : P,
      H.map (MulAut.conj t).toMonoidHom ≤ zpowers s ∨
      H.map (MulAut.conj t).toMonoidHom ≤ zpowers u)
    (F : Subgroup M) [Finite F] :
    (∃ x : M, F.map (MulAut.conj x).toMonoidHom ≤ zpowers S ∨
      F.map (MulAut.conj x).toMonoidHom ≤ zpowers U) ∧ IsCyclic F ∧ Allowed (Nat.card F) := by
  obtain ⟨e,es,eu⟩ := identify s u h psl
  let H := F.map e.symm.toMonoidHom
  obtain ⟨t,ht⟩ := trees H (Finite.of_surjective _ (e.symm.subgroupMap F).surjective)
  let a := MulAut.conj (e t)
  let B := F.map a.toMonoidHom
  have transport (p : P) (le : H.map (MulAut.conj t).toMonoidHom ≤ zpowers p) :
      B ≤ zpowers (e p) := by
    change B ≤ zpowers (e.toMonoidHom p)
    rw [← MonoidHom.map_zpowers]
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,le ⟨e.symm x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    simp [a,MulAut.conj_apply]
  have incl : B ≤ zpowers S ∨ B ≤ zpowers U := by
    rw [← es,← eu]
    exact ht.imp (transport s) (transport u)
  have data : IsCyclic B ∧ (Nat.card B ∣ 4 ∨ Nat.card B ∣ 6) := by
    rw [← orders.2.2.1, ← orders.2.2.2, ← Nat.card_zpowers, ← Nat.card_zpowers]
    rcases incl with le|le
    · exact ⟨isCyclic_of_le le, Or.inl (card_dvd_of_le le)⟩
    · exact ⟨isCyclic_of_le le, Or.inr (card_dvd_of_le le)⟩
  refine ⟨⟨e t,incl⟩,(a.subgroupMap F).isCyclic.mpr data.1,?_⟩
  rw [Nat.card_congr (a.subgroupMap F).toEquiv]
  change Allowed (Nat.card B)
  have bound : Nat.card B ≤ 6 := data.2.elim
    (fun h4 => (Nat.le_of_dvd (by decide : 0 < 4) h4).trans (by decide))
    (Nat.le_of_dvd (by decide : 0 < 6))
  have hd := data.2
  generalize Nat.card B = n at *
  interval_cases n <;> norm_num [Allowed] at *

/-- grp.trees.eg-sl2z, all five sizes occur. -/
theorem occur (n : ℕ) (hn : Allowed n) : ∃ F : Subgroup M, Finite F ∧ Nat.card F = n := by
  have make (x : M) (k : ℕ) (h : orderOf x = k) (pos : 0 < k) :
      ∃ F : Subgroup M, Finite F ∧ Nat.card F = k := by
    have eq := (Nat.card_zpowers x).trans h
    exact ⟨_,Nat.finite_of_card_ne_zero (eq.symm ▸ pos.ne'),eq⟩
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · exact make 1 1 orderOf_one (by decide)
  · exact make (S^2) 2 (by rw [orderOf_pow' _ (by decide : 2 ≠ 0),orders.2.2.1]; rfl) (by decide)
  · exact make (U^2) 3 (by rw [orderOf_pow' _ (by decide : 2 ≠ 0),orders.2.2.2]; rfl) (by decide)
  · exact make S 4 orders.2.2.1 (by decide)
  · exact make U 6 orders.2.2.2 (by decide)

-- The cited theorem on PSL₂(ℤ), proved here by the action on slopes.
-- The quotient by ±I acts on itself. The sign of the product of the two
-- entries in the first column does not change under -I.
lemma signs (x : M) : x ∈ zpowers (-1 : M) ↔ x = 1 ∨ x = -1 := by
  constructor
  · rintro ⟨n,rfl⟩
    rcases Int.even_or_odd n with h|h
    · left; exact h.neg_one_zpow
    · right; exact h.neg_one_zpow
  · rintro (rfl|rfl)
    · exact one_mem _
    · exact mem_zpowers _

instance signNormal : (zpowers (-1 : M)).Normal :=
  ⟨fun n hn g => by rcases (signs n).mp hn with rfl|rfl <;> simp⟩

abbrev PSL := M ⧸ zpowers (-1 : M)
def gen (i : Bool) : M := if i then U else S
def slope : PSL → ℤ := Quotient.lift (fun x : M => x 0 0 * x 1 0) (by
  intro x y h
  have h := (signs _).mp (QuotientGroup.leftRel_apply.mp h)
  have e : y = x ∨ y = -x := h.imp (fun h => (inv_mul_eq_one.mp h).symm)
    (fun h => by rw [inv_mul_eq_iff_eq_mul.mp h,mul_neg,mul_one])
  rcases e with rfl|rfl <;> simp)

lemma slopeS (x : M) : slope ↑(S*x) = -slope ↑x := by
  change (S*x) 0 0 * (S*x) 1 0 = -(x 0 0 * x 1 0)
  simp [S,vecMul,dotProduct,Fin.sum_univ_two]
  ring

lemma slopeU (x : M) : slope ↑(U*x) = -(slope ↑x + x 1 0 ^ 2) ∧
    slope ↑(U^2*x) = -(slope ↑x + x 0 0 ^ 2) := by
  have a (y : M) : (U*y) 0 0 = -y 1 0 ∧ (U*y) 1 0 = y 0 0 + y 1 0 := by
    constructor <;> simp [U,vecMul,dotProduct,Fin.sum_univ_two]
  constructor
  · change (U*x) 0 0 * (U*x) 1 0 = -(x 0 0 * x 1 0 + _)
    rw [(a x).1,(a x).2]; ring
  · change (U^2*x) 0 0 * (U^2*x) 1 0 = -(x 0 0 * x 1 0 + _)
    rw [pow_two,mul_assoc,(a (U*x)).1,(a (U*x)).2,(a x).1,(a x).2]; ring

lemma smallPower {G : Type*} [Group G] (g : G) (n : ℕ) (hn : 0 < n) (h : g^n = 1)
    (x : zpowers g) (hx : x ≠ 1) : ∃ k, 0 < k ∧ k < n ∧ x.val = g^k := by
  have fin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,h⟩
  obtain ⟨m,hm⟩ := fin.mem_powers_iff_mem_zpowers.mpr x.property
  have e : g^(m % n) = x.val := by
    rw [← hm]
    change g^(m % n) = g^m
    conv_rhs => rw [← Nat.mod_add_div m n,pow_add,pow_mul,h,one_pow,mul_one]
  refine ⟨m % n,Nat.pos_of_ne_zero fun z => hx (Subtype.ext ?_),Nat.mod_lt _ hn,e.symm⟩
  rw [← e,z,pow_zero]; rfl

lemma projPowers : ((gen false : M) : PSL)^2 = 1 ∧ ((gen true : M) : PSL)^3 = 1 := by
  constructor
  · exact (QuotientGroup.eq_one_iff _).mpr (orders.1 ▸ mem_zpowers _)
  · exact (QuotientGroup.eq_one_iff _).mpr (orders.2.1 ▸ mem_zpowers _)

def right : M := .mk !![1,0;1,1] (by simp [det_fin_two_of])
def left : M := .mk !![1,0;-1,1] (by simp [det_fin_two_of])

lemma projOrder (i : Bool) : orderOf ((gen i : M) : PSL) = if i then 3 else 2 := by
  have ne (x : M) (h : x 1 0 ≠ 0) : (x : PSL) ≠ 1 := by
    intro e
    rcases (signs x).mp ((QuotientGroup.eq_one_iff x).mp e) with rfl|rfl <;> simp at h
  cases i
  · exact orderOf_eq_prime (p := 2) projPowers.1 (ne S (by decide))
  · exact orderOf_eq_prime (p := 3) projPowers.2 (ne U (by decide))

abbrev Factor (i : Bool) := zpowers ((gen i : M) : PSL)

/-- The cited theorem: PSL₂(ℤ) is the free product of the two cyclic groups. -/
theorem freeProduct :
    Function.Bijective (Monoid.CoprodI.lift fun i => (Factor i).subtype) := by
  constructor
  · apply Monoid.CoprodI.lift_injective_of_ping_pong _ _
      (fun i : Bool => {x : PSL | if i then slope x < 0 else 0 < slope x})
    · intro i
      cases i
      · exact ⟨(right : PSL),by change (0:ℤ) < 1*1; decide⟩
      · exact ⟨(left : PSL),by change (1:ℤ)*(-1) < 0; decide⟩
    · intro i j ij
      apply Set.disjoint_left.mpr
      intro x
      cases i <;> cases j <;> simp at ij ⊢ <;> omega
    · intro i j ij h hh
      rintro _ ⟨x,hx,rfl⟩
      induction x using QuotientGroup.induction_on with | _ x =>
      cases i <;> cases j <;> simp at ij
      · obtain ⟨k,k0,k2,e⟩ := smallPower _ 2 (by decide) projPowers.1 h hh
        obtain rfl : k = 1 := by omega
        rw [pow_one] at e
        change 0 < slope (h.val * ↑x)
        change slope ↑x < 0 at hx
        rw [e]
        change 0 < slope ↑(S*x)
        rw [slopeS]; omega
      · obtain ⟨k,k0,k3,e⟩ := smallPower _ 3 (by decide) projPowers.2 h hh
        change slope (h.val * ↑x) < 0
        change 0 < slope ↑x at hx
        rw [e]
        obtain rfl|rfl : k = 1 ∨ k = 2 := by omega
        · rw [pow_one]
          change slope ↑(U*x) < 0
          rw [(slopeU x).1]; nlinarith [sq_nonneg (x 1 0)]
        · change slope ↑(U^2*x) < 0
          rw [(slopeU x).2]; nlinarith [sq_nonneg (x 0 0)]
    · right
      have c : Nat.card (Factor true) = 3 := (Nat.card_zpowers _).trans (projOrder true)
      have := Nat.finite_of_card_ne_zero (c.symm ▸ three_ne_zero)
      refine ⟨true,?_⟩
      rw [← Nat.cast_card,c]
      norm_num
  · rw [← MonoidHom.range_eq_top,eq_top_iff]
    let R := (Monoid.CoprodI.lift fun i => (Factor i).subtype).range
    have mem (i : Bool) : gen i ∈ R.comap (QuotientGroup.mk' _) :=
      ⟨Monoid.CoprodI.of (i := i) ⟨_,mem_zpowers _⟩,by rw [Monoid.CoprodI.lift_of]; rfl⟩
    have all : R.comap (QuotientGroup.mk' _) = ⊤ := by
      rw [eq_top_iff,← SpecialLinearGroup.SL2Z_generators,closure_le]
      rintro x (rfl|hx)
      · exact mem false
      · have e : x = (gen false)⁻¹ * gen true := by
          rw [show x = T from hx,eq_inv_mul_iff_mul_eq]
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        exact e ▸ mul_mem (inv_mem (mem false)) (mem true)
    intro x _
    induction x using QuotientGroup.induction_on with | _ x =>
    exact (all.symm ▸ mem_top x : x ∈ R.comap (QuotientGroup.mk' _))

/-- The free product in the form used by the comparison with the amalgam. -/
theorem free : ProjectiveFree := by
  let E := MulEquiv.ofBijective _ freeProduct
  have genE (i : Bool) : E (Monoid.CoprodI.of (i := i) ⟨_,mem_zpowers _⟩) = gen i :=
    Monoid.CoprodI.lift_of ..
  constructor
  · intro Q _ a b ha hb
    let h (i : Bool) : Factor i →* Q :=
      monoidHomOfForallMemZpowers (g := ⟨_,mem_zpowers _⟩) (g' := if i then b else a)
        (fun x => by
          obtain ⟨n,hn⟩ := x.property
          exact ⟨n,Subtype.ext hn⟩)
        (by
          rw [orderOf_mk,projOrder]
          cases i
          · exact orderOf_dvd_of_pow_eq_one ha
          · exact orderOf_dvd_of_pow_eq_one hb)
    let f := ((Monoid.CoprodI.lift h).comp E.symm.toMonoidHom).comp
      (QuotientGroup.mk' (zpowers (-1 : M)))
    have hf (i : Bool) : f (gen i) = if i then b else a := by
      change Monoid.CoprodI.lift h (E.symm ↑(gen i)) = _
      rw [← genE,E.symm_apply_apply,Monoid.CoprodI.lift_of]
      exact monoidHomOfForallMemZpowers_apply_gen ..
    exact ⟨f,hf false,hf true⟩
  · intro H hS hU x
    let q := QuotientGroup.mk' (zpowers (-1 : M))
    have onto (w) : E w ∈ H.map q := by
      induction w using Monoid.CoprodI.induction_on with
      | one => rw [map_one]; exact one_mem _
      | of i g =>
        have e : E (Monoid.CoprodI.of g) = g.val := Monoid.CoprodI.lift_of ..
        rw [e]
        obtain ⟨n,hn⟩ := g.property
        rw [← hn]
        apply zpow_mem
        cases i
        · exact ⟨S,hS,rfl⟩
        · exact ⟨U,hU,rfl⟩
      | mul v w hv hw => rw [map_mul]; exact mul_mem hv hw
    have hx := onto (E.symm x)
    rw [E.apply_symm_apply] at hx
    obtain ⟨y,hy,e⟩ := hx
    rcases (signs _).mp (QuotientGroup.eq.mp e) with h|h
    · left; rwa [← inv_mul_eq_one.mp h]
    · right
      rw [inv_mul_eq_iff_eq_mul.mp h]
      simpa using hy

-- The amalgam of ⟨S⟩ and ⟨U⟩ along {I,-I}, with the inclusions as its maps.
abbrev C := zpowers (-1 : M)
abbrev Z (i : Bool) := zpowers (gen i)
lemma scalar (i : Bool) : C ≤ Z i := by
  rw [zpowers_le]
  cases i
  · exact orders.1 ▸ pow_mem (mem_zpowers S) 2
  · exact orders.2.1 ▸ pow_mem (mem_zpowers U) 3
def φ (i : Bool) : C →* Z i := inclusion (scalar i)
abbrev Am := Monoid.PushoutI φ
def letter (i : Bool) : Am := Monoid.PushoutI.of (φ := φ) i ⟨gen i,mem_zpowers _⟩

lemma ofRange (i : Bool) : (Monoid.PushoutI.of (φ := φ) i).range = zpowers (letter i) := by
  apply le_antisymm
  · rintro _ ⟨⟨_,n,rfl⟩,rfl⟩
    refine ⟨n,?_⟩
    change letter i ^ n = _
    rw [letter,← map_zpow]
    rfl
  · exact zpowers_le.mpr ⟨_,rfl⟩

lemma letterPower (i : Bool) (n : ℕ) (h : gen i ^ n = -1) :
    letter i ^ n = Monoid.PushoutI.base φ ⟨-1,mem_zpowers _⟩ := by
  rw [← Monoid.PushoutI.of_apply_eq_base φ i,letter,← map_pow]
  exact congrArg _ (Subtype.ext h)

/-- The concrete amalgam satisfies the universal property used above. -/
theorem amalgam : Amalgam (letter false) (letter true) := by
  have common : letter false ^ 2 = letter true ^ 3 :=
    (letterPower false 2 orders.1).trans (letterPower true 3 orders.2.1).symm
  refine ⟨?_,?_,common,?_⟩
  · rw [eq_top_iff]
    intro x _
    have factor (i : Bool) (g : Z i) :
        Monoid.PushoutI.of (φ := φ) i g ∈ closure {letter false,letter true} := by
      have h : Monoid.PushoutI.of (φ := φ) i g ∈ zpowers (letter i) := ofRange i ▸ ⟨g,rfl⟩
      exact (zpowers_le.mpr (subset_closure (by cases i <;> simp))) h
    induction x using Monoid.PushoutI.induction_on with
    | of i g => exact factor i g
    | base a => rw [← Monoid.PushoutI.of_apply_eq_base φ true]; exact factor true _
    | mul x y hx hy => exact mul_mem (hx trivial) (hy trivial)
  · rw [letter,← map_pow]
    have e : (⟨gen false,mem_zpowers _⟩ : Z false)^4 = 1 :=
      Subtype.ext (orders.2.2.1 ▸ pow_orderOf_eq_one S)
    rw [e,map_one]
  · intro Q _ a b ha hb
    let h (i : Bool) : Z i →* Q :=
      monoidHomOfForallMemZpowers (g := ⟨_,mem_zpowers _⟩) (g' := if i then b else a)
        (fun x => by
          obtain ⟨n,hn⟩ := x.property
          exact ⟨n,Subtype.ext hn⟩)
        (by
          rw [orderOf_mk]
          cases i
          · exact orders.2.2.1 ▸ orderOf_dvd_of_pow_eq_one ha
          · refine orders.2.2.2 ▸ orderOf_dvd_of_pow_eq_one ?_
            change b^(3*2) = 1
            rw [pow_mul,← hb,← pow_mul]; exact ha)
    have hg (i : Bool) : h i ⟨gen i,mem_zpowers _⟩ = if i then b else a :=
      monoidHomOfForallMemZpowers_apply_gen ..
    have value (i : Bool) (n : ℕ) (e : gen i ^ n = -1) :
        h i (φ i ⟨-1,mem_zpowers _⟩) = (if i then b else a)^n := by
      rw [← hg,← map_pow]
      exact congrArg _ (Subtype.ext e.symm)
    have agree (i : Bool) : (h i).comp (φ i) = (h false).comp (φ false) := by
      ext ⟨x,n,rfl⟩
      have e : (⟨(-1 : M)^n,n,rfl⟩ : C) = ⟨-1,mem_zpowers _⟩^n := rfl
      change (h i).comp (φ i) (⟨(-1 : M)^n,n,rfl⟩ : C) =
        (h false).comp (φ false) (⟨(-1 : M)^n,n,rfl⟩ : C)
      rw [e,map_zpow,map_zpow]
      congr 1
      cases i
      · rfl
      · exact (value true 3 orders.2.1).trans (hb.symm.trans (value false 2 orders.1).symm)
    refine ⟨Monoid.PushoutI.lift h _ agree,?_,?_⟩
    · exact (Monoid.PushoutI.lift_of ..).trans (hg false)
    · exact (Monoid.PushoutI.lift_of ..).trans (hg true)

/-- The first step of grp.trees.torsion.proof-by-the-tree for this amalgam. -/
theorem vertexGroups (H : Subgroup Am) (fin : Finite H) : ∃ t : Am,
    H.map (MulAut.conj t).toMonoidHom ≤ zpowers (letter false) ∨
    H.map (MulAut.conj t).toMonoidHom ≤ zpowers (letter true) := by
  have inj (i : Bool) : Function.Injective (φ i) := inclusion_injective _
  obtain ⟨i,x,h⟩ := (Torsion.byTree (AmalgamTree.K φ) (AmalgamTree.graph φ)
    (AmalgamTree.v φ) (AmalgamTree.tree φ inj)
    (fun g a b e => ((AmalgamTree.translations φ g).1 a b e).1)
    (fun g a b e h => by
      intro _
      exact ((AmalgamTree.translations φ g).1 a b e).2 h)
    (fun ⟨i,x⟩ => by
      induction x using QuotientGroup.induction_on with | _ x => exact ⟨i,x,rfl⟩)
    (fun i x y => (AmalgamTree.translations φ y).2 i x)
    (fun F _ tree adj rev => FiniteFixes.fixed tree adj rev)).1 H fin
  have le : H.map (MulAut.conj x⁻¹).toMonoidHom ≤ zpowers (letter i) := by
    rw [← ofRange]
    rintro _ ⟨y,hy,rfl⟩
    simpa [MulAut.conj_apply] using h y hy
  exact ⟨x⁻¹,by cases i; exacts [.inl le,.inr le]⟩

/-- grp.trees.eg-sl2z. The matrix relations and orders. The inclusions of ⟨S⟩ and ⟨U⟩
induce an isomorphism from their amalgam along {I,-I}. The common subgroup is normal
there, the quotient is free on an element of order dividing two and one of order dividing
three, and it is carried onto SL₂(ℤ)/{±I}. Finite subgroups lie in conjugates of ⟨S⟩ or
⟨U⟩, are cyclic, and have order 1, 2, 3, 4 or 6, all taken by the named subgroups. -/
theorem integerMatrices :
    (S^2 = -1 ∧ U^3 = -1 ∧ orderOf S = 4 ∧ orderOf U = 6) ∧
    (∃ e : Am ≃* M, (∀ i (x : Z i), e (Monoid.PushoutI.of i x) = x) ∧
      ∃ _ : (Monoid.PushoutI.base φ).range.Normal,
        (∀ (Q : Type) [Group Q] (a b : Q), a^2 = 1 → b^3 = 1 →
          ∃! f : Am ⧸ (Monoid.PushoutI.base φ).range →* Q,
            f (letter false) = a ∧ f (letter true) = b) ∧
        ∃ E : Am ⧸ (Monoid.PushoutI.base φ).range ≃* PSL, ∀ x : Am, E x = (e x : PSL)) ∧
    (∀ F : Subgroup M, Finite F →
      (∃ x : M, F.map (MulAut.conj x).toMonoidHom ≤ zpowers S ∨
        F.map (MulAut.conj x).toMonoidHom ≤ zpowers U) ∧
      IsCyclic F ∧ (Nat.card F ∣ 4 ∨ Nat.card F ∣ 6) ∧
      (Nat.card F = 1 ∨ Nat.card F = 2 ∨ Nat.card F = 3 ∨ Nat.card F = 4 ∨ Nat.card F = 6)) ∧
    Nat.card (zpowers (1 : M)) = 1 ∧ Nat.card (zpowers (-1 : M)) = 2 ∧
    Nat.card (zpowers (U^2)) = 3 ∧ Nat.card (zpowers S) = 4 ∧ Nat.card (zpowers U) = 6 := by
  refine ⟨orders,?_,?_,?_⟩
  · have com : zpowers (letter false ^ 2) = (Monoid.PushoutI.base φ).range := by
      rw [letterPower false 2 orders.1,← MonoidHom.map_zpowers,MonoidHom.range_eq_map]
      congr 1
      rw [eq_top_iff]
      rintro ⟨_,n,rfl⟩ _
      exact ⟨n,rfl⟩
    obtain ⟨e,es,eu⟩ := identify _ _ amalgam free
    have onGen (i : Bool) : e (letter i) = gen i := by cases i; exacts [es,eu]
    have incl (i) (x : Z i) : e (Monoid.PushoutI.of i x) = x := by
      obtain ⟨_,n,rfl⟩ := x
      have h : Monoid.PushoutI.of (φ := φ) i ⟨gen i ^ n,n,rfl⟩ = letter i ^ n := by
        rw [letter,← map_zpow]; rfl
      exact (congrArg e h).trans (by rw [map_zpow,onGen])
    have nor := central _ _ amalgam
    refine ⟨e,incl,com ▸ nor,?_,?_⟩
    · intro Q _ a b ha hb
      have go (N : Subgroup Am) (_ : N.Normal) (e : zpowers (letter false ^ 2) = N) :
          ∃! f : Am ⧸ N →* Q, f (letter false) = a ∧ f (letter true) = b := by
        subst N
        exact projective _ _ amalgam Q a b ha hb
      exact go _ _ com
    · have : (Monoid.PushoutI.base φ).range.Normal := com ▸ nor
      refine ⟨QuotientGroup.congr _ _ e ?_,fun x => rfl⟩
      rw [← com,MonoidHom.map_zpowers]
      congr 1
      change e (letter false ^ 2) = -1
      rw [map_pow,es,orders.1]
  · intro F fin
    have h := classify _ _ amalgam free vertexGroups F
    refine ⟨h.1,h.2.1,?_,h.2.2⟩
    rcases h.2.2 with h|h|h|h|h <;> rw [h] <;> decide
  · simp only [Nat.card_zpowers]
    refine ⟨orderOf_one,?_,?_,orders.2.2.1,orders.2.2.2⟩
    · rw [← orders.1,orderOf_pow' _ two_ne_zero,orders.2.2.1]; rfl
    · rw [orderOf_pow' _ two_ne_zero,orders.2.2.2]; rfl

end Arche.Lessons.Trees.Sl2z
