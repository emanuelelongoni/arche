import Mathlib
import Arche.Lessons.Designs.Parameters

namespace Arche.Lessons.Designs.FalseParameters

-- Local portions of ProjectivePlanes.Completion and ProjectivePlanes.BruckRyser
-- needed for a standalone incidence-matrix obstruction.
section
variable {P L : Type*} (I : P → L → Prop)
def Join := ∀ p q, p ≠ q → ∃! l, I p l ∧ I q l
def Dis (l m : L) := ∀ p, I p l → ¬ I p m
def Par (l m : L) := l = m ∨ Dis I l m
def Play := ∀ l p, ¬ I p l → ∃! m, I p m ∧ Dis I m l
def Tri (a b c : P) := ∀ l, I a l → I b l → ¬ I c l

lemma sym {l m : L} : Par I l m → Par I m l := by
  rintro (e|d)
  · exact Or.inl e.symm
  exact Or.inr fun p b a => d p a b

variable {I} (h : Play I)
include h in
lemma trans {l m k : L} (a : Par I l m) (b : Par I m k) : Par I l k := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact Or.inr a
  by_cases e : l = k
  · exact Or.inl e
  exact Or.inr fun p x y => e ((h m p (a p x)).unique ⟨x,a⟩ ⟨y,fun q z w => b q w z⟩)

def dirs (h : Play I) : Setoid L where
  r := Par I
  iseqv := ⟨fun _ => Or.inl rfl,sym I,trans h⟩

abbrev D (h : Play I) := Quotient (dirs h)
def dir (h : Play I) (l : L) : D h := Quotient.mk _ l
def inc (h : Play I) : P ⊕ D h → Option L → Prop
  | .inl p, some l => I p l
  | .inr d, some l => dir h l = d
  | .inl _, none => False
  | .inr _, none => True

lemma through (p : P) (d : D h) : ∃! l, I p l ∧ dir h l = d := by
  induction d using Quotient.inductionOn with
  | _ m =>
    by_cases pm : I p m
    · refine ⟨m,⟨pm,rfl⟩,fun l hl => ?_⟩
      exact (show Par I l m from Quotient.exact hl.2).resolve_right (fun u => u p hl.1 pm)
    obtain ⟨l,⟨pl,dl⟩,u⟩ := h m p pm
    refine ⟨l,⟨pl,Quotient.sound (show Par I l m from Or.inr dl)⟩,fun k hk =>
      u k ⟨hk.1,?_⟩⟩
    exact (show Par I k m from Quotient.exact hk.2).resolve_left (by rintro rfl; exact pm hk.1)
variable (j : Join I)
include j in
lemma meets : Join (fun l p => inc h p l) := by
  intro l m ne
  cases l <;> cases m
  case none.none => contradiction
  case none.some m =>
    refine ⟨.inr (dir h m),⟨trivial,rfl⟩,?_⟩
    rintro (p|d) w <;> simp [inc] at *; grind
  case some.none l =>
    refine ⟨.inr (dir h l),⟨rfl,trivial⟩,?_⟩
    rintro (p|d) w <;> simp [inc] at *; grind
  case some.some l m =>
    have lm : l ≠ m := by grind
    by_cases e : dir h l = dir h m
    · have dis := (show Par I l m from Quotient.exact e).resolve_left lm
      refine ⟨.inr (dir h m),⟨e,rfl⟩,?_⟩
      rintro (p|d) w
      · exact False.elim (dis p w.1 w.2)
      exact congrArg Sum.inr (Eq.symm w.2)
    have nd : ¬ Dis I l m := fun a => e (Quotient.sound (show Par I l m from Or.inr a))
    unfold Dis at nd
    push Not at nd
    obtain ⟨p,x,y⟩ := nd
    refine ⟨.inl p,⟨x,y⟩,?_⟩
    rintro (q|d) w
    · apply congrArg Sum.inl
      by_contra nq
      exact lm ((j q p nq).unique ⟨w.1,x⟩ ⟨w.2,y⟩)
    exact False.elim (e (Eq.trans w.1 (Eq.symm w.2)))

end
open Finset Configuration Configuration.ProjectivePlane
noncomputable section
variable {P : Type*} [Fintype P]
abbrev V (P : Type*) := Option P → ℚ
open scoped Classical

def lines (I : P → P → ℚ) (i : P) : V P →ₗ[ℚ] ℚ where
  toFun x := ∑ j, I i j * x (some j)
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_left_comm]

lemma incidence (I : P → P → ℚ) (n : ℕ)
    (h : ∀ j k, ∑ i, I i j * I i k = (if j = k then (n:ℚ) else 0) + 1)
    (x : V P) :
    ∑ i, (lines I i x)^2 = n * (∑ j, x (some j)^2) + (∑ j, x (some j))^2 := by
  let z (j : P) := x (some j)
  calc
    _ = ∑ i, ∑ j, ∑ k, I i j * I i k * (z j * z k) := by
      simp only [lines,LinearMap.coe_mk,AddHom.coe_mk,sq,sum_mul,mul_sum,z]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro k _
      ring
    _ = ∑ j, ∑ k, ((if j = k then (n:ℚ) else 0) + 1) * (z j * z k) := by
      rw [sum_comm]
      apply sum_congr rfl; intro j _
      rw [sum_comm]
      simp_rw [← sum_mul,h]
    _ = _ := by simp [add_mul,sum_add_distrib,ite_mul,z,sq,sum_mul,mul_sum]; exact sum_comm

def block (a b c d : ℚ) (x : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![a*x 0-b*x 1-c*x 2-d*x 3,a*x 1+b*x 0+c*x 3-d*x 2,
    a*x 2-b*x 3+c*x 0+d*x 1,a*x 3+b*x 2-c*x 1+d*x 0]

lemma four (n : ℕ) (hn : 0 < n) (div : 4 ∣ Fintype.card (Option P)) :
    ∃ H : V P ≃ₗ[ℚ] V P, ∀ x, ∑ i, (H x i)^2 = n * ∑ i, x i ^ 2 := by
  obtain ⟨k,hk⟩ := div
  let e := Fintype.equivOfCardEq (α := Option P) (β := Fin k × Fin 4) (by simp [hk,mul_comm])
  obtain ⟨a,b,c,d,eq⟩ := Nat.sum_four_squares n
  let f (x : V P) (i : Fin k) := block a b c d (fun j => x (e.symm (i,j)))
  let H : V P →ₗ[ℚ] V P := {
    toFun := fun x i => f x (e i).1 (e i).2
    map_add' := by
      intro x y; ext i
      simp only [Pi.add_apply,f]
      generalize (e i).2 = j
      fin_cases j <;> simp [block] <;> ring
    map_smul' := by
      intro r x; ext i
      simp only [Pi.smul_apply,f,RingHom.id_apply]
      generalize (e i).2 = j
      fin_cases j <;> simp [block] <;> ring }
  have norm (x : V P) : ∑ i, (H x i)^2 = n * ∑ i, x i ^ 2 := by
    rw [← e.symm.sum_comp (fun i => (H x i)^2),← e.symm.sum_comp (fun i => x i ^ 2),
      Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl; intro i _
    simp [H,f,block,Fin.sum_univ_succ,← eq]
    ring
  have inj : Function.Injective H := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have t := norm x
    rw [hx] at t
    simp [hn.ne'] at t
    funext i
    have u := single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    simp only [Pi.zero_apply]
    rw [Fintype.sum_option] at u
    nlinarith
  exact ⟨LinearEquiv.ofBijective H ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,norm⟩

-- U records all substitutions made up to this point.
omit [Fintype P] in
lemma cancel (L : P → V P →ₗ[ℚ] ℚ) (s : Finset P) :
    ∃ y : V P, y none = 1 ∧ ∀ i ∈ s, (L i y)^2 = (y (some i))^2 := by
  induction s using Finset.induction_on generalizing L with
  | empty => exact ⟨fun _ => 1,rfl,by simp⟩
  | @insert i s hi ih =>
    let v : V P := Pi.single (some i) 1
    let c := L i v
    let r : ℚ := if c = 1 then -1 else 1
    have nz : c-r ≠ 0 := by unfold r; split <;> grind
    have rr : r^2 = 1 := by unfold r; split <;> norm_num
    let D : V P →ₗ[ℚ] ℚ := L i - r • LinearMap.proj (some i)
    let U : V P →ₗ[ℚ] V P := LinearMap.id - ((c-r)⁻¹ • D).smulRight v
    have changeVar (x : V P) : U x = x - ((c-r)⁻¹ * D x) • v := rfl
    have fixed (x : V P) (j : Option P) (ne : j ≠ some i) : U x j = x j := by
      simp [changeVar,v,Pi.single_eq_of_ne ne]
    obtain ⟨x,hx,t⟩ := ih (fun j => (L j).comp U)
    refine ⟨U x,(fixed x none (by simp)).trans hx,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hs
    · have dv : D v = c-r := by simp [D,c,v]
      have zero : D (U x) = 0 := by
        rw [changeVar,map_sub,map_smul,dv,smul_eq_mul]
        field_simp
        ring
      change L j (U x) - r * U x (some j) = 0 at zero
      rw [sub_eq_zero.mp zero,mul_pow,rr,one_mul]
    · rw [fixed x (some j) (by grind)]
      exact t j hs

lemma integral (n : ℕ) (x w : ℚ) (eq : n*x^2 = 1+w^2) :
    ∃ a b : ℕ, n = a^2+b^2 := by
  have xn : x ≠ 0 := by intro e; rw [e] at eq; nlinarith [sq_nonneg w]
  let r := x.num.natAbs * w.den
  have rn : r ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr xn)) w.den_pos.ne'
  have scaled : n*r^2 = (x.den*w.den)^2 + (w.num.natAbs*x.den)^2 := by
    have e : (n:ℤ)*(x.num*w.den)^2 = ((x.den:ℤ)*w.den)^2 + (w.num*x.den)^2 := by
      have q : (n:ℚ)*((x.num:ℚ)*w.den)^2 = ((x.den:ℚ)*w.den)^2 + ((w.num:ℚ)*x.den)^2 := by
        rw [← x.mul_den_eq_num,← w.mul_den_eq_num]
        linear_combination ((x.den:ℚ)*w.den)^2 * eq
      exact_mod_cast q
    unfold r
    zify
    simp only [mul_pow,sq_abs] at *
    exact e
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp rem
  obtain ⟨prime,dvd,nz⟩ := Nat.mem_primeFactors.mp hp
  let _ : Fact p.Prime := ⟨prime⟩
  have H := (Nat.eq_sq_add_sq_iff (n := n*r^2)).mp ⟨_,_,scaled⟩ p
    (Nat.mem_primeFactors.mpr ⟨prime,dvd_mul_of_dvd_left dvd _,mul_ne_zero nz (pow_ne_zero _ rn)⟩) rem
  rw [Nat.padicValNat_def,Nat.multiplicity_mul nz (pow_ne_zero _ rn),Nat.multiplicity_pow,
    Nat.even_add] at H
  rw [Nat.padicValNat_def]
  exact H.mpr (even_two.mul_right _)
lemma obstruction (N : Fintype.card P = 43) (I : P → P → ℚ)
    (gram : ∀ j k, ∑ i, I i j * I i k = (if j = k then (6:ℚ) else 0) + 1) : False := by
  let n : ℕ := 6
  have div : 4 ∣ Fintype.card (Option P) := by rw [Fintype.card_option,N]; decide
  have pos : 1 < n := by decide
  have sums : ∃ a b : ℕ, 6 = a^2+b^2 := by
    obtain ⟨H,norm⟩ := four n (by omega) div
    obtain ⟨y,one,cancelled⟩ := cancel (fun i => (lines I i).comp H.symm.toLinearMap) univ
    let x := H.symm y
    have c (i : P) : (lines I i x)^2 = (y (some i))^2 := cancelled i (mem_univ i)
    have a := incidence I n gram x
    simp_rw [c] at a
    have b := norm x
    rw [show H x = y from H.apply_symm_apply _,Fintype.sum_option,Fintype.sum_option,one] at b
    apply integral n (x none) (∑ j, x (some j))
    linarith
  obtain ⟨a,b,h⟩ := sums
  have small (x : ℕ) (hx : x^2 ≤ 6) : x ≤ 2 := by nlinarith
  have ha := small a (by omega)
  have hb := small b (by omega)
  interval_cases a <;> interval_cases b <;> norm_num at h

open Design Parameters
variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]

/-- comb.designs.false-parameters.witness, the admissible pair (36,6). -/
theorem witness (v : Fintype.card X = 36) :
    5 ∣ (35 : ℕ) ∧ 30 ∣ (36*35 : ℕ) ∧ IsEmpty (Family X J 2 6 1) := by
  refine ⟨by decide,by decide,⟨fun B => ?_⟩⟩
  let R (p : X) (l : J) := p ∈ B.block l
  have join : Join R := by
    intro p q ne
    have h := B.cover {p,q} (by simp [ne])
    obtain ⟨l,hl⟩ := card_eq_one.mp h
    have eq (m : J) : R p m ∧ R q m ↔ m = l := by
      simpa [R,insert_subset_iff] using (show m ∈ univ.filter (fun i => ({p,q} : Finset X) ⊆ B.block i)
        ↔ m = l by rw [hl]; simp)
    exact ⟨l,(eq l).mpr rfl,fun m hm => (eq m).mp hm⟩
  have count (p : X) : #{l | R p l} = 7 := by
    simpa [Design.through,rep,v,R] using point B p
  have play : Play R := by
    intro l p hp
    let U := univ.filter (R p)
    have chooseLine (x : ↥(B.block l)) := join p x.val
      (by rintro e; exact hp (e.symm ▸ x.property))
    let f (x : ↥(B.block l)) := (chooseLine x).choose
    have spec (x) : R p (f x) ∧ R x.val (f x) := (chooseLine x).choose_spec.1
    have inject : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      by_contra ne
      have eq := (join _ _ ne).unique (show R x.val (f x) ∧ R y.val (f x) from
        ⟨(spec x).2,he.symm ▸ (spec y).2⟩) (show R x.val l ∧ R y.val l from
        ⟨x.property,y.property⟩)
      exact hp (eq ▸ (spec x).1)
    have sub : univ.image f ⊆ U := by
      intro m hm
      obtain ⟨x,_,rfl⟩ := mem_image.mp hm
      exact mem_filter.mpr ⟨mem_univ _,(spec x).1⟩
    obtain ⟨m,hm⟩ := card_eq_one.mp (show (U \ univ.image f).card = 1 by
      rw [card_sdiff_of_subset sub,card_image_of_injective _ inject,card_univ,
        Fintype.card_coe,B.size,show U.card = 7 from count p])
    have eq (k : J) : R p k ∧ Dis R k l ↔ k = m := by
      rw [← mem_singleton,← hm,mem_sdiff,mem_image]
      constructor
      · rintro ⟨a,b⟩
        refine ⟨mem_filter.mpr ⟨mem_univ _,a⟩,?_⟩
        rintro ⟨x,_,rfl⟩
        exact b _ (spec x).2 x.property
      · rintro ⟨a,b⟩
        have pk := (mem_filter.mp a).2
        exact ⟨pk,fun x hx xl => b ⟨⟨x,xl⟩,mem_univ _,
          (chooseLine ⟨x,xl⟩).unique (spec _) ⟨pk,hx⟩⟩⟩
    exact ⟨m,(eq m).mpr rfl,fun k hk => (eq k).mp hk⟩
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by omega)
  let : Fintype (D play) := Fintype.ofFinite _
  let g : {l // R p l} → D play := fun l => dir play l.val
  have bij : Function.Bijective g := by
    constructor
    · intro l m e
      exact Subtype.ext ((through play p (g m)).unique ⟨l.property,e⟩ ⟨m.property,rfl⟩)
    · intro d
      obtain ⟨l,⟨a,b⟩,_⟩ := through play p d
      exact ⟨⟨l,a⟩,b⟩
  have nd : Fintype.card (D play) = 7 := by
    rw [← Fintype.card_congr (Equiv.ofBijective g bij),Fintype.card_subtype,count]
  have nj : Fintype.card (Option J) = 43 := by
    have t := (relations B).1
    simp [rep,v] at t
    rw [Fintype.card_option]
    omega
  let e : Option J ≃ X ⊕ D play := Fintype.equivOfCardEq (by rw [nj,Fintype.card_sum,v,nd])
  let M (x : X ⊕ D play) (l : Option J) : ℚ := if inc play x l then 1 else 0
  apply obstruction nj (fun i => M (e i))
  intro l m
  rw [e.sum_comp (fun x => M x l * M x m)]
  by_cases ne : l = m
  · subst m
    have idem (x) : M x l * M x l = M x l := by unfold M; split <;> simp
    simp only [idem,ite_true,Fintype.sum_sum_type]
    cases l with
    | none => norm_num [M,inc,nd]
    | some l =>
      have s : ∑ x : X, M (.inl x) (some l) = 6 := by
        have eq (x : X) : M (.inl x) (some l) = if x ∈ B.block l then 1 else 0 := by
          by_cases h : x ∈ B.block l <;> simp [M,inc,R,h]
        simp [eq,B.size]
      rw [s]
      rw [sum_eq_single (dir play l)]
      · norm_num [M,inc]
      · intro d _ h; simp [M,inc,Ne.symm h]
      · simp
  obtain ⟨x,⟨a,b⟩,u⟩ := meets play join l m ne
  rw [sum_eq_single x]
  · simp [M,a,b,ne]
  · intro y _ h
    by_cases c : inc play y l
    · simp [M,show ¬ inc play y m from fun d => h (u y ⟨c,d⟩)]
    simp [M,c]
  · simp

end
end Arche.Lessons.Designs.FalseParameters
