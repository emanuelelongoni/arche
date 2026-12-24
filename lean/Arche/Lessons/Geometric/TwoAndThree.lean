import Mathlib
namespace Arche.Lessons.Geometric.TwoAndThree
-- Standalone copies of the cited Trees certificates, locally namespaced.
namespace BaumslagSolitar
open PresentedGroup
noncomputable section
def rel {G : Type*} [Group G] (x y : G) := y * x^2 * y⁻¹ * (x^3)⁻¹
def R := ({rel (FreeGroup.of false) (FreeGroup.of true)} : Set (FreeGroup Bool))
abbrev BS := PresentedGroup R
def a : BS := of false
def t : BS := of true

lemma relation : t * a^2 * t⁻¹ = a^3 := by
  have h := one_of_mem (rels := R) (Set.mem_singleton (rel (FreeGroup.of false) (FreeGroup.of true)))
  simpa [rel, a, t, PresentedGroup.of, mul_inv_eq_one] using h

lemma extend {G : Type*} [Group G] (x y : G) (h : y * x^2 * y⁻¹ = x^3) :
    ∃ f : BS →* G, f a = x ∧ f t = y := by
  let v : Bool → G := fun b => if b then y else x
  have hr : ∀ r ∈ R, FreeGroup.lift v r = 1 := by
    rintro r (rfl : r = _)
    simp [rel, v, h]
  exact ⟨toGroup hr, toGroup.of hr, toGroup.of hr⟩

lemma onto : ∃ f : BS →* BS, f t = t ∧ f a = a^2 ∧ Function.Surjective f := by
  have h : t * (a^2)^2 * t⁻¹ = (a^2)^3 := by
    calc
      _ = (t * a^2 * t⁻¹)^2 := by simp only [pow_two]; group
      _ = _ := by rw [relation]; group
  obtain ⟨f,ha,ht⟩ := extend _ _ h
  refine ⟨f, ht, ha, MonoidHom.range_eq_top.mp ?_⟩
  have h₂ : a^2 ∈ f.range := ⟨a, ha⟩
  have ht' : t ∈ f.range := ⟨t, ht⟩
  have h₃ : a^3 ∈ f.range := relation ▸ f.range.mul_mem
    (f.range.mul_mem ht' h₂) (f.range.inv_mem ht')
  have h₁ : a ∈ f.range := by
    convert f.range.mul_mem h₃ (f.range.inv_mem h₂) using 1
    group
  apply top_unique
  rw [← closure_range_of R, Subgroup.closure_le]
  rintro _ ⟨b,rfl⟩
  cases b
  · exact h₁
  · exact ht'

abbrev Z := Multiplicative ℤ
def z : Z := Multiplicative.ofAdd 1
def scale (k : ℤ) : Z →* Z where
  toFun n := Multiplicative.ofAdd (k * n.toAdd)
  map_one' := show k * (0 : ℤ) = 0 by simp
  map_mul' x y := show k * (x.toAdd + y.toAdd) = _ by exact mul_add _ _ _

lemma inj (k : ℤ) (hk : k ≠ 0) : Function.Injective (scale k) :=
  fun _ _ h => Multiplicative.toAdd.injective (mul_left_cancel₀ hk (congrArg Multiplicative.toAdd h))

def iso := (MonoidHom.ofInjective (inj 2 (by decide))).symm.trans
  (MonoidHom.ofInjective (inj 3 (by decide)))
abbrev E := HNNExtension Z (scale 2).range (scale 3).range iso
def x : E := HNNExtension.of z
def y : E := HNNExtension.t
lemma hnnRel : y * x^2 * y⁻¹ = x^3 := by
  have h := HNNExtension.equiv_eq_conj (φ := iso) (MonoidHom.ofInjective (inj 2 (by decide)) z)
  simp only [iso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MonoidHom.ofInjective_apply] at h
  unfold x y
  rw [← map_pow, ← map_pow]
  exact h.symm

def word {G : Type*} [Group G] (u v : G) := v*u*v⁻¹*u*v*u⁻¹*v⁻¹*u⁻¹
lemma reduced : word x y ≠ 1 := by
  have out (k : ℤ) (hk : k = 2 ∨ k = 3) (u : Z) (hu : u = z ∨ u = z⁻¹) :
      u ∉ (scale k).range := by
    rintro ⟨n,h⟩
    have e : k * n.toAdd = u.toAdd := congrArg Multiplicative.toAdd h
    rcases hk with rfl|rfl <;> rcases hu with rfl|rfl <;> norm_num [z] at e <;> omega
  let w : HNNExtension.NormalWord.ReducedWord Z (scale 2).range (scale 3).range :=
    ⟨1, [(1,z),(-1,z),(1,z⁻¹),(-1,z⁻¹)], by
      simp [List.isChain_cons_cons, out 2 (Or.inl rfl) z (Or.inl rfl),
        out 3 (Or.inr rfl) z (Or.inl rfl), out 2 (Or.inl rfl) z⁻¹ (Or.inr rfl)]⟩
  intro h
  have e : w.prod iso = 1 := by
    simpa [w, HNNExtension.NormalWord.ReducedWord.prod, word, x, y, mul_assoc] using h
  have := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range iso w
    (e.symm ▸ HNNExtension.of.range.one_mem)
  contradiction

/-- grp.trees.baumslag-solitar.proof. The surjection kills a reduced commutator. -/
theorem nonHopfian : ∃ f : BS →* BS, f t = t ∧ f a = a^2 ∧
    Function.Surjective f ∧ ¬ Function.Injective f := by
  obtain ⟨f,ht,ha,hs⟩ := onto
  refine ⟨f,ht,ha,hs,fun hi => ?_⟩
  obtain ⟨p,hx,hy⟩ := extend x y hnnRel
  have hw : f (word a t) = f 1 := by
    simp only [word,map_mul,map_inv,map_one,ht,ha]
    calc
      _ = (t*a^2*t⁻¹)*a^2*(t*a^2*t⁻¹)⁻¹*(a^2)⁻¹ := by group
      _ = 1 := by rw [relation]; group
  exact reduced (by simpa [word,hx,hy] using congrArg p (hi hw))
end
end BaumslagSolitar
namespace Higman
open Monoid PushoutI Function
noncomputable section
abbrev Z := Multiplicative ℤ
def oneZ := Multiplicative.ofAdd (1 : ℤ)
def R {G : Type*} [Group G] (a b : G) := a*b*a⁻¹ = b^2
lemma R.map {G H : Type*} [Group G] [Group H] {a b : G} (h : R a b) (f : G →* H) :
    R (f a) (f b) := by simpa [R] using congrArg f (show a*b*a⁻¹ = b^2 from h)

-- Present a group by a family of squaring relations.
variable {I J : Type} (s t : I → J)
def rels := Set.range fun i => FreeGroup.of (s i) * FreeGroup.of (t i) *
  (FreeGroup.of (s i))⁻¹ * (FreeGroup.of (t i)^2)⁻¹
abbrev Pres := PresentedGroup (rels s t)
def gen : J → Pres s t := PresentedGroup.of
lemma rule (i : I) : R (gen s t (s i)) (gen s t (t i)) := by
  have h := PresentedGroup.one_of_mem (rels := rels s t) (Set.mem_range_self i)
  simpa [R,gen,PresentedGroup.of,mul_inv_eq_one] using h
lemma realize {G : Type*} [Group G] (v : J → G) (h : ∀ i, R (v (s i)) (v (t i))) :
    ∃ f : Pres s t →* G, ∀ j, f (gen s t j) = v j := by
  have hr : ∀ r ∈ rels s t, FreeGroup.lift v r = 1 := by
    rintro _ ⟨i,rfl⟩
    simp [show v (s i)*v (t i)*(v (s i))⁻¹ = _ from h i]
  exact ⟨PresentedGroup.toGroup hr,fun _ => PresentedGroup.toGroup.of hr⟩

abbrev K := Pres (fun _ : Unit => false) (fun _ => true)
def k : Bool → K := gen _ _
def powers (b : Bool) := zpowersHom K (k b)
def affine (b : Bool) : Z →* Equiv.Perm ℝ where
  toFun n := if b then Equiv.addRight (n.toAdd : ℝ)
    else Equiv.mulLeft₀ ((2:ℝ)^n.toAdd) (by positivity)
  map_one' := by ext x; cases b <;> simp
  map_mul' m n := by ext x; cases b <;> simp [zpow_add₀, mul_assoc]; ring

lemma separate (m n : Z) (h : powers false m = powers true n) : m = 1 ∧ n = 1 := by
  obtain ⟨f,hf⟩ := realize (fun _ : Unit => false) (fun _ => true)
    (fun b => affine b oneZ) (by
      intro i
      unfold R
      rw [mul_inv_eq_iff_eq_mul]
      ext x
      simp [affine,oneZ,pow_two]
      ring)
  have he (b : Bool) (z : Z) : f (powers b z) = affine b z := by
    simp only [powers,zpowersHom_apply,map_zpow,k,hf]
    rw [← map_zpow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [oneZ]
  have e := congrArg f h
  rw [he,he] at e
  have hn : n = 1 := by
    apply Multiplicative.toAdd.injective
    have h0 := DFunLike.congr_fun e (0:ℝ)
    simp [affine] at h0
    exact_mod_cast h0.symm
  subst n
  refine ⟨Multiplicative.toAdd.injective ((zpow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).injective ?_),rfl⟩
  simpa [affine] using DFunLike.congr_fun e (1:ℝ)

lemma faithful (b : Bool) : Injective (powers b) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  cases b
  · exact (separate z 1 (by rw [hz,map_one])).1
  · exact (separate 1 z (by rw [hz,map_one])).2

-- The two middle copies of the cyclic group are identified.
def mid (i : Bool) := powers (!i)
abbrev H := PushoutI (G := fun _ => K) mid
def side (i : Bool) : K →* H := PushoutI.of (φ := mid) (G := fun _ => K) i
def tip (i : Bool) := side i (k i)
abbrev W := CoprodI (fun _ : Bool => Z)
def ends : W →* H := CoprodI.lift (fun i => (side i).comp (powers i))

lemma freeEnds : Injective ends := by
  classical
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  let w := CoprodI.Word.equiv z
  have hw : w.prod = z := CoprodI.Word.equiv.symm_apply_apply z
  have convertWord (u : CoprodI.Word (fun _ : Bool => Z)) :
      ∃ v : CoprodI.Word (fun _ : Bool => K), Reduced mid v ∧
        ofCoprodI v.prod = ends u.prod ∧
        v.toList.map Sigma.fst = u.toList.map Sigma.fst := by
    induction u using CoprodI.Word.consRecOn with
    | empty => exact ⟨.empty,by simp [Reduced],by simp,rfl⟩
    | cons i g u hi hg ih =>
      obtain ⟨v,hv,he,hl⟩ := ih
      have out : powers i g ∉ (mid i).range := by
        rintro ⟨n,hn⟩
        cases i
        · exact hg (separate g n hn.symm).1
        · exact hg (separate n g hn).2
      have idx : v.fstIdx ≠ some i := by
        rwa [CoprodI.Word.fstIdx,← List.head?_map,hl,List.head?_map]
      refine ⟨CoprodI.Word.cons (powers i g) v idx (fun e => out (e.symm ▸ (mid i).range.one_mem)),?_,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact out
        · exact hv _ ha
      · simp [he,ends,side]
      · simp [hl]
  obtain ⟨v,hv,he,hl⟩ := convertWord w
  rw [hw,hz] at he
  have ve := Reduced.eq_empty_of_mem_range (φ := mid) (fun i => faithful (!i)) hv
    (he.symm ▸ (base mid).range.one_mem)
  have we : w = .empty := by
    apply CoprodI.Word.ext
    rw [ve] at hl
    simpa using hl.symm
  rw [← hw,we,CoprodI.Word.prod_empty]
def swap : W →* W := CoprodI.lift fun i =>
  CoprodI.of (M := fun _ : Bool => Z) (i := !i)
def glue (i : Bool) : W →* H := if i then ends.comp swap else ends
lemma glueInj (i : Bool) : Injective (glue i) := by
  have inv : LeftInverse swap swap := by
    intro w
    induction w using CoprodI.induction_on with
    | one => simp
    | mul _ _ h k => simp [h,k]
    | of i x => cases i <;> simp [swap]
  cases i
  · exact freeEnds
  · exact freeEnds.comp inv.injective

abbrev U := PushoutI (G := fun _ => H) glue
def half (i : Bool) : H →* U := PushoutI.of (G := fun _ => H) (φ := glue) i
def middle : H := base (G := fun _ => K) mid oneZ
lemma edge (i : Bool) : half false (tip i) = half true (tip (!i)) := by
  let w := CoprodI.of (M := fun _ : Bool => Z) (i := i) oneZ
  have e : half false (glue false w) = half true (glue true w) :=
    (of_apply_eq_base _ _ _).trans (of_apply_eq_base _ _ _).symm
  simpa [glue,w,swap,ends,powers,oneZ,tip] using e

lemma relations : R (tip false) middle ∧ R middle (tip true) := by
  have e (i : Bool) : side i (k (!i)) = middle := by
    simpa [mid,powers,oneZ,side,middle] using
      of_apply_eq_base (G := fun _ => K) mid i oneZ
  have h : R (k false) (k true) := rule (fun _ : Unit => false) (fun _ => true) ()
  constructor
  · rw [← e false]; exact h.map _
  · rw [← e true]; exact h.map _

abbrev Hig := Pres (id : Fin 4 → Fin 4) (· + 1)
def v : Fin 4 → U := ![half false (tip false),half false middle,
  half true (tip false),half true middle]
lemma infiniteHig : Infinite Hig := by
  have ok : ∀ i : Fin 4, R (v i) (v (i+1)) := by
    intro i
    fin_cases i
    · exact relations.1.map (H := U) (half false)
    · change R (half false middle) (half true (tip false))
      rw [← show half false (tip true) = half true (tip false) from edge true]
      exact relations.2.map _
    · exact relations.1.map (H := U) (half true)
    · change R (half true middle) (half false (tip false))
      rw [edge]; exact relations.2.map _
  obtain ⟨f,h⟩ := realize id (fun i : Fin 4 => i+1) v ok
  let a : Hig := gen id (· + 1) 0
  apply Infinite.of_injective (zpowersHom Hig a)
  have hi : Injective (half false) := of_injective (G := fun _ => H) glueInj false
  have hj : Injective (side false) :=
    of_injective (G := fun _ => K) (φ := mid) (fun i => faithful (!i)) false
  intro m n e
  apply faithful false
  apply hj
  apply hi
  simpa [a,h,v,tip,powers,zpowersHom_apply] using congrArg f e
-- Step 4. A prime in the order of the second element forces a smaller
-- prime in the order of the first.
lemma descend {Q : Type*} [Group Q] [Finite Q] {a b : Q} (h : R a b)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ orderOf b) :
    ∃ q, Nat.Prime q ∧ q ∣ orderOf a ∧ q < p := by
  have iter (n : ℕ) : a^n*b*(a^n)⁻¹ = b^(2^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_inv_rev,show a*a^n*b*((a^n)⁻¹*a⁻¹) = a*(a^n*b*(a^n)⁻¹)*a⁻¹ by group,
        ih,← conj_pow ,show a*b*a⁻¹ = b^2 from h,← pow_mul,pow_succ']
  have hb : b^(2^orderOf a) = b := by rw [← iter,pow_orderOf_eq_one]; simp
  have le : 1 ≤ 2^orderOf a := Nat.one_le_pow _ _ (by decide)
  have dv : p ∣ 2^orderOf a - 1 := hd.trans (orderOf_dvd_of_pow_eq_one (by
    apply mul_right_cancel (b := b)
    rw [← pow_succ,Nat.sub_add_cancel le,hb,one_mul]))
  let _ : Fact p.Prime := ⟨hp⟩
  have modp : (2 : ZMod p)^orderOf a = 1 := by
    have e := (ZMod.natCast_eq_natCast_iff 1 (2^orderOf a) p).mpr ((Nat.modEq_iff_dvd' le).mpr dv)
    simpa using e.symm
  have nz : (2 : ZMod p) ≠ 0 := by
    intro e
    rw [e,zero_pow (orderOf_pos a).ne'] at modp
    exact zero_ne_one modp
  have ne : orderOf (2 : ZMod p) ≠ 1 := by
    rw [Ne,orderOf_eq_one_iff]
    rw [show (2 : ZMod p) = 1+1 by norm_num]
    simp
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd ne
  exact ⟨q,hq,hq'.trans (orderOf_dvd_of_pow_eq_one modp),
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
      (hq'.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)))) (Nat.sub_lt hp.pos Nat.one_pos)⟩

lemma trivialImage {Q : Type*} [Group Q] [Finite Q] (f : Hig →* Q) : f = 1 := by
  classical
  let a := fun i : Fin 4 => f (gen id (· + 1) i)
  have h (i : Fin 4) : R (a i) (a (i+1)) := (rule id (· + 1) i).map f
  apply PresentedGroup.ext
  intro i
  change a i = 1
  by_contra hn
  have allNe (j : Fin 4) : a j ≠ 1 := by
    intro e
    have next (l : Fin 4) (hl : a l = 1) : a (l+1) = 1 := by
      have hh := h l
      simpa [R,hl,pow_two,eq_comm] using hh
    have e1 := next j e
    have e2 := next _ e1
    have e3 := next _ e2
    apply hn
    have choices : i = j ∨ i = j+1 ∨ i = j+1+1 ∨ i = j+1+1+1 := by
      exact (by decide : ∀ i j : Fin 4, i = j ∨ i = j+1 ∨ i = j+1+1 ∨ i = j+1+1+1) i j
    rcases choices with h0|h0|h0|h0 <;> rw [h0] <;> assumption
  let P := fun p : ℕ => Nat.Prime p ∧ ∃ j, p ∣ orderOf (a j)
  have ex : ∃ p, P p := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp (allNe i))
    exact ⟨p,hp,i,hd⟩
  obtain ⟨hp,j,hd⟩ := Nat.find_spec ex
  have hj : R (a (j-1)) (a j) := by simpa using h (j-1)
  obtain ⟨q,hq,hq',hlt⟩ := descend hj hp hd
  exact Nat.find_min ex hlt ⟨hq,j-1,hq'⟩

/-- grp.trees.higman.proof. Both claims for the four-relator presentation. -/
theorem higman : Infinite Hig ∧ ∀ (Q : Type*) [Group Q] [Finite Q] (f : Hig →* Q), f = 1 :=
  ⟨infiniteHig,fun _ _ _ f => trivialImage f⟩
end
end Higman

def RF (G : Type) [Group G] := ∀ g : G, g ≠ 1 →
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (p : G →* Q), p g ≠ 1

-- The finite-generator Hopfian argument specialised to the presentation.
lemma hopf {I : Type} [Finite I] {r : Set (FreeGroup I)}
    (h : RF (PresentedGroup r)) (f : PresentedGroup r →* PresentedGroup r)
    (hf : Function.Surjective f) : Function.Injective f := by
  intro x y he
  by_contra hn
  obtain ⟨Q, gQ, hQ, p, hp⟩ := h (x*y⁻¹) (mt mul_inv_eq_one.mp hn)
  let T := PresentedGroup r →* Q
  have : Finite T := Finite.of_injective (fun q : T => fun i : I => q (PresentedGroup.of i))
    (fun _ _ e => PresentedGroup.ext (congrFun e))
  have hi : Function.Injective (fun q : T => q.comp f) := by
    intro a b hab
    apply DFunLike.ext
    intro z
    obtain ⟨w,rfl⟩ := hf z
    exact DFunLike.congr_fun hab w
  obtain ⟨q,rfl⟩ := Finite.injective_iff_surjective.mp hi p
  apply hp
  simp [he]

open BaumslagSolitar
/-- grp.geometric.false-residually-finite.witness, both finite presentations. -/
theorem witnesses : R.Finite ∧ ¬ RF BS ∧
    (Higman.rels (id : Fin 4 → Fin 4) (· + 1)).Finite ∧ ¬ RF Higman.Hig := by
  obtain ⟨f,_,_,hs,hn⟩ := nonHopfian
  refine ⟨Set.finite_singleton _, fun h => hn (hopf h f hs), Set.finite_range _, ?_⟩
  intro h
  have := Higman.infiniteHig
  obtain ⟨u,hu⟩ := exists_ne (1 : Higman.Hig)
  obtain ⟨Q,gQ,hQ,p,hp⟩ := h u hu
  exact hp (by rw [Higman.trivialImage p]; rfl)
end Arche.Lessons.Geometric.TwoAndThree
