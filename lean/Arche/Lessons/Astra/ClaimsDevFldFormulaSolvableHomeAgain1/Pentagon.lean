import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Cosine
import Arche.Lessons.Next.N3Radicals.SolvableNeighbour
import Arche.Lessons.MissingAlgebra.Parameters.NoFormula

/-! The two critical fibres and the full monodromy of the cosine quintic. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Pentagon

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Cosine (laurent lift)
open Arche.Lessons.Next.N3Radicals.SolvableNeighbour (ζ prim)
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (root_path)
open Complex Polynomial Set

local notation "J" => unitInterval
noncomputable section

def P : ℂ[X] := -(X^5 - 5 * X^3 + 5 * X)

lemma evalP (x : ℂ) : P.eval x = -(x^5 - 5*x^3 + 5*x) := by simp [P]

lemma slope (x : ℂ) : P.derivative.eval x = -5*(x^4 - 3*x^2 + 1) := by
  norm_num [P, derivative_mul, derivative_X_pow]
  ring

def Safe (t : ℂ) := t ≠ 2 ∧ t ≠ -2

lemma safe_iff (t : ℂ) : Safe t ↔ t^2 ≠ 4 := by
  rw [show (4:ℂ) = 2^2 by norm_num, Ne, sq_eq_sq_iff_eq_or_eq_neg, not_or]
  rfl

/-- Two distinct double roots and a third distinct simple root. -/
def Profile (t : ℂ) :=
  ∃ a b c : ℂ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (∀ x : ℂ, x^5 - 5*x^3 + 5*x + t = (x-a)^2 * (x-b)^2 * (x-c)) ∧
    P.eval a = t ∧ P.derivative.eval a = 0

lemma plus : Profile 2 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (5:ℂ) (by decide : 0 < 2)
  let a := (1+d)/2
  let b := (1-d)/2
  have E (x : ℂ) : x^5 - 5*x^3 + 5*x + 2 = (x-a)^2 * (x-b)^2 * (x- -2) := by
    have e : (x-a)*(x-b) = x^2-x-1 := by unfold a b; linear_combination -hd / 4
    rw [← mul_pow, e]; ring
  refine ⟨a, b, -2, ?_, ?_, ?_, E, ?_, ?_⟩
  · intro h
    have e : d = 0 := by unfold a b at h; linear_combination h
    norm_num [e] at hd
  · intro h
    have e : d = -5 := by unfold a at h; linear_combination 2*h
    norm_num [e] at hd
  · intro h
    have e : d = 5 := by unfold b at h; linear_combination -2*h
    norm_num [e] at hd
  · rw [evalP]
    have h := E a
    rw [sub_self, zero_pow (by decide), zero_mul, zero_mul] at h
    linear_combination -h
  · rw [slope]
    have h : a^2-a-1 = 0 := by unfold a; linear_combination hd/4
    linear_combination -5 * (a^2 + a - 1) * h

lemma minus : Profile (-2) := by
  obtain ⟨a, b, c, h1, h2, h3, e, ha, da⟩ := plus
  refine ⟨-a, -b, -c, mt neg_inj.mp h1, mt neg_inj.mp h2, mt neg_inj.mp h3,
    fun x => ?_, ?_, ?_⟩
  · linear_combination -(e (-x))
  · rw [evalP] at ha ⊢
    linear_combination -ha
  · rw [slope] at da ⊢
    linear_combination da

lemma critical (t : ℂ) : (∃ x, P.eval x = t ∧ P.derivative.eval x = 0) ↔
    t = 2 ∨ t = -2 := by
  constructor
  · rintro ⟨x, rfl, h⟩
    rw [slope] at h
    have e : P.eval x ^ 2 = 4 := by
      rw [evalP]
      linear_combination -(x^2-4)*(x^4 - 3*x^2 + 1)*h/5
    rw [show (4:ℂ) = 2^2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg] at e
    exact e
  · intro h
    have H : Profile t := by rcases h with rfl | rfl; exact plus; exact minus
    obtain ⟨a, _, _, _, _, _, _, ha, da⟩ := H
    exact ⟨a, ha, da⟩

/-! Label the fibre by the five choices of a fifth root. -/

def Xof (y : ℂ) := y + 1/y
def T (y : ℂ) := -(y^5 + 1/y^5)
def unit (i : Fin 5) : ℂ := ζ ^ i.val
def vertex (y : ℂ) (i : Fin 5) := Xof (unit i * y)

lemma unit0 : unit 0 = 1 := by simp [unit]

lemma unit_add (i j : Fin 5) : unit (i+j) = unit i * unit j := by
  unfold unit
  rw [Fin.val_add, ← pow_add]
  simpa only [← prim.eq_orderOf] using pow_mod_orderOf ζ (i.val+j.val)

lemma unit_neg (i : Fin 5) : unit (-i) = (unit i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← unit_add, neg_add_cancel, unit0]

lemma unit_pow (i : Fin 5) : unit i ^ 5 = 1 := by
  rw [unit, ← pow_mul, mul_comm, pow_mul, prim.pow_eq_one, one_pow]

lemma unit_ne (i : Fin 5) : unit i ≠ 0 :=
  fun h => by have := unit_pow i; norm_num [h] at this

lemma unit_inj : Function.Injective unit := fun i j h =>
  Fin.ext (prim.pow_inj i.isLt j.isLt h)

lemma isRoot {y : ℂ} (hy : y ≠ 0) (i : Fin 5) :
    P.eval (vertex y i) = T y := by
  rw [vertex, Xof, evalP, laurent (mul_ne_zero (unit_ne i) hy), mul_pow, unit_pow, one_mul, T]

lemma trace_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Xof x = Xof y ↔ x = y ∨ x*y = 1 := by
  rw [← sub_eq_zero, ← mul_left_inj' (mul_ne_zero hx hy), zero_mul,
    show (Xof x - Xof y) * (x*y) = (x-y)*(x*y-1) by unfold Xof; field_simp; ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

lemma same {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    T x = T y ↔ x^5 = y^5 ∨ x^5*y^5 = 1 := by
  rw [T, T, neg_inj]
  exact trace_eq (pow_ne_zero _ hx) (pow_ne_zero _ hy)

lemma reg {y : ℂ} (hy : y ≠ 0) : Safe (T y) ↔ y^10 ≠ 1 := by
  have h : (T y)^2 - 4 = (y^10-1)^2/y^10 := by unfold T; field_simp; ring
  rw [safe_iff, ← sub_ne_zero, h, div_ne_zero_iff, pow_ne_zero_iff (by decide),
    sub_ne_zero, and_iff_left (pow_ne_zero _ hy)]

lemma distinct {y : ℂ} (hy : y ≠ 0) (ht : Safe (T y)) : Function.Injective (vertex y) := by
  intro i j h
  rcases (trace_eq (mul_ne_zero (unit_ne i) hy) (mul_ne_zero (unit_ne j) hy)).mp h with e|e
  · exact unit_inj (mul_right_cancel₀ hy e)
  · have H := congrArg (· ^ 5) e
    rw [mul_pow, mul_pow, mul_pow, unit_pow, unit_pow, one_mul, one_pow,
        ← pow_add] at H
    exact ((reg hy).mp ht H).elim

lemma rotate {x y : ℂ} (hy : y ≠ 0) (h : x^5 = y^5) :
    ∃ i : Fin 5, x = unit i * y := by
  obtain ⟨i, hi, he⟩ := prim.eq_pow_of_pow_eq_one (ξ := x/y)
    (by rw [div_pow, h, div_self (pow_ne_zero _ hy)])
  exact ⟨⟨i,hi⟩, (div_eq_iff hy).mp he.symm⟩

lemma fibres {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : T x = T y) :
    (∃ i : Fin 5, x = unit i * y) ∨ ∃ i : Fin 5, x = unit i * y⁻¹ := by
  rcases (same hx hy).mp h with e | e
  · exact Or.inl (rotate hy e)
  · exact Or.inr (rotate (inv_ne_zero hy) (by rw [inv_pow]; exact eq_inv_of_mul_eq_one_left e))

lemma trace_inv (x : ℂ) : Xof x⁻¹ = Xof x := by simp [Xof, add_comm]

lemma all {y : ℂ} (hy : y ≠ 0) : {x | P.eval x = T y} = range (vertex y) := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := lift x
    have h : T z = T y := by
      change P.eval (z+1/z) = T y at hx
      rwa [evalP, laurent hz] at hx
    rcases fibres hz hy h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, rfl⟩
    · refine ⟨-i, ?_⟩
      change Xof (unit (-i) * y) = Xof (unit i * y⁻¹)
      rw [← trace_inv (unit i * y⁻¹), unit_neg, mul_inv, inv_inv]
  · rintro ⟨i, rfl⟩
    exact isRoot hy _

/-! The ten permutations of the labels. -/

abbrev Sym := Equiv.Perm (Fin 5)

def rot (a : Fin 5) : Sym :=
  ⟨fun i => i+a, fun i => i-a, fun _ => add_sub_cancel_right _ _, fun _ => sub_add_cancel _ _⟩

def mir (a : Fin 5) : Sym :=
  ⟨fun i => a-i, fun i => a-i, fun _ => sub_sub_cancel _ _, fun _ => sub_sub_cancel _ _⟩

def action : Bool × Fin 5 → Sym
  | (false, a) => rot a
  | (true, a) => mir a

lemma different (a b : Fin 5) : rot a ≠ mir b := by
  intro h
  have e : (0 : Fin 5) + a = b - 0 := DFunLike.congr_fun h 0
  rw [zero_add, sub_zero] at e
  have h1 : (1 : Fin 5) + a = b - 1 := DFunLike.congr_fun h 1
  rw [e, add_comm, sub_eq_add_neg] at h1
  exact (by decide : (1 : Fin 5) ≠ -1) (add_left_cancel h1)

lemma ten : (range action).ncard = 10 := by
  have r : Function.Injective rot :=
    fun _ _ h => add_left_cancel (show (0:Fin 5) + _ = 0 + _ from DFunLike.congr_fun h 0)
  have s : Function.Injective mir :=
    fun a b h => sub_left_injective (show a-0 = b-0 from DFunLike.congr_fun h 0)
  have hi : Function.Injective action := by
    rintro ⟨_ | _, a⟩ ⟨_ | _, b⟩ h
    · exact congrArg (Prod.mk false) (r h)
    · exact (different a b h).elim
    · exact (different b a h.symm).elim
    · exact congrArg (Prod.mk true) (s h)
  rw [Set.ncard_range_of_injective hi, Nat.card_eq_fintype_card]
  decide

lemma commute (a b : Fin 5) : rot a * rot b = rot b * rot a := by
  apply Equiv.ext; intro i
  change i+b+a = i+a+b
  abel

lemma commutators (p q : Sym) (hp : p ∈ range action) (hq : q ∈ range action) :
    ∃ a, q⁻¹ * p⁻¹ * q * p = rot a := by
  obtain ⟨⟨_ | _, a⟩, rfl⟩ := hp <;> obtain ⟨⟨_ | _, b⟩, rfl⟩ := hq
  · refine ⟨0, ?_⟩; apply Equiv.ext; intro i; change i+a+b-a-b = i+0; abel
  · refine ⟨a+a, ?_⟩; apply Equiv.ext; intro i; change b-(b-(i+a)-a) = i+(a+a); abel
  · refine ⟨-b-b, ?_⟩; apply Equiv.ext; intro i; change a-(a-i+b)-b = i+(-b-b); abel
  · refine ⟨b-a+(b-a), ?_⟩; apply Equiv.ext; intro i; change b-(a-(b-(a-i))) = i+(b-a+(b-a)); abel

lemma rotEnd (y : ℂ) (a i : Fin 5) :
    vertex (unit a * y) i = vertex y (rot a i) := by
  change Xof (unit i * (unit a * y)) = Xof (unit (i+a) * y)
  rw [unit_add, mul_assoc]

lemma mirEnd (y : ℂ) (a i : Fin 5) :
    vertex (unit a * y⁻¹) i = vertex y (mir (-a) i) := by
  change Xof (unit i * (unit a * y⁻¹)) = Xof (unit (-a-i) * y)
  rw [← trace_inv (unit i * (unit a * y⁻¹)), sub_eq_add_neg, unit_add, unit_neg, unit_neg,
    mul_inv, mul_inv, inv_inv]
  ring_nf

/-! An arbitrary parameter loop lifts first through the quadratic and then through
the fifth power. Conversely a path in the y-plane gives all five continuations. -/

def groupAt (t : ℂ) (L : Fin 5 → ℂ) : Set Sym :=
  {p | ∃ γ : Path t t, (∀ s, Safe (γ s)) ∧ ∀ i, ∃ l : Path (L i) (L (p i)),
    ∀ s, P.eval (l s) = γ s}

lemma follow {t y : ℂ} (γ : Path t t)
    (hy : y ≠ 0) (e : T y = t) :
    ∃ u : C(J, ℂ), u 0 = y ∧ ∀ s, u s ≠ 0 ∧ T (u s) = γ s := by
  have a : y^10 + t*y^5 + 1 = 0 := by rw [← e, T]; field_simp; ring
  let d : C(J, ℂ) := ⟨fun s => γ s ^ 2 - 4, by fun_prop⟩
  have h : (2*y^5+t)^2 = d 0 := by
    change _ = γ 0 ^ 2 - 4
    rw [γ.source]; linear_combination 4*a
  obtain ⟨p, hp, hp'⟩ := root_path (by decide : 1 ≤ 2) d h
  let w : C(J, ℂ) := ⟨fun s => (p s - γ s)/2, by fun_prop⟩
  have w0 : y^5 = w 0 := by change _ = (p 0 - γ 0)/2; rw [hp, γ.source]; ring
  obtain ⟨u, h0, hu⟩ := root_path (by decide : 1 ≤ 5) w w0
  refine ⟨u, h0, fun s => ?_⟩
  have eq : (u s ^ 5)^2 + γ s * u s ^ 5 + 1 = 0 := by
    rw [hu]
    have e' : p s ^ 2 = γ s ^ 2 - 4 := hp' s
    change ((p s-γ s)/2)^2 + γ s*((p s-γ s)/2) + 1 = 0
    linear_combination e'/4
  have hn : u s ≠ 0 := by intro hz; norm_num [hz] at eq
  refine ⟨hn, ?_⟩
  rw [T, neg_eq_iff_eq_neg, ← mul_left_inj' (pow_ne_zero 5 hn), add_mul,
    one_div, inv_mul_cancel₀ (pow_ne_zero _ hn)]
  linear_combination eq

lemma unique {t : ℂ} (γ : Path t t) (ht : ∀ s, Safe (γ s))
    (p q : C(J, ℂ)) (hp : ∀ s, P.eval (p s) = γ s) (hq : ∀ s, P.eval (q s) = γ s)
    (e : p 0 = q 0) : p = q := by
  let : ContractibleSpace J := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let : LocallyPathConnectedSpace J := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have h : ∀ s, γ s ∈ (P.eval '' {x | P.derivative.eval x = 0})ᶜ := by
    rintro s ⟨x, hx, ex⟩
    exact (not_or.mpr (ht s)) ((critical _).mp ⟨x, ex, hx⟩)
  have m := P.isCoveringMapOn_eval.existsUnique_continuousMap_lifts γ.toContinuousMap
    (a₀ := 0) (e₀ := p 0) (hp 0) h
  exact m.unique ⟨rfl, funext hp⟩ ⟨e.symm, funext hq⟩

lemma continuousV (u : C(J, ℂ)) (hn : ∀ s, u s ≠ 0) (i : Fin 5) :
    Continuous (fun s => vertex (u s) i) := by
  unfold vertex Xof
  have hc : Continuous (fun s => unit i * u s) := continuous_const.mul u.continuous
  simp only [one_div]
  exact hc.add (hc.inv₀ (fun s => mul_ne_zero (unit_ne i) (hn s)))

lemma upper {y : ℂ} (hy : y ≠ 0) (ht : Safe (T y)) :
    groupAt (T y) (vertex y) ⊆ range action := by
  rintro p ⟨γ, hγ, hp⟩
  obtain ⟨u, h0, hu⟩ := follow γ hy rfl
  have e (i) : vertex (u 1) i = vertex y (p i) := by
    obtain ⟨l, hl⟩ := hp i
    let r : C(J, ℂ) := ⟨_, continuousV u (fun s => (hu s).1) i⟩
    have hr (s) : P.eval (r s) = γ s := (isRoot (hu s).1 i).trans (hu s).2
    have he := unique γ hγ r l.toContinuousMap hr hl (by simp [r, h0])
    exact (DFunLike.congr_fun he 1).trans l.target
  rcases fibres (hu 1).1 hy ((hu 1).2.trans γ.target) with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨(false, a), ?_⟩
    apply Equiv.ext; intro i
    apply distinct hy ht
    rw [← e, ha, rotEnd]; rfl
  · refine ⟨(true, -a), ?_⟩
    apply Equiv.ext; intro i
    apply distinct hy ht
    rw [← e, ha, mirEnd]; rfl

lemma pathBetween {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0)
    (ht : Safe (T y)) (he : T z = T y) :
    ∃ p : Path y z, ∀ s, p s ≠ 0 ∧ Safe (T (p s)) := by
  let E := insert (0 : ℂ) {u : ℂ | u^10 = 1}
  have fin : {u : ℂ | u^10 = 1}.Finite :=
    (nthRootsFinset 10 (1 : ℂ)).finite_toSet.subset fun u hu =>
      (mem_nthRootsFinset (by decide : 0 < 10) _).2 hu
  have hc : IsPathConnected Eᶜ := (fin.insert 0).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [rank_real_complex]; norm_num)
  have good (x : ℂ) : x ∈ Eᶜ ↔ x ≠ 0 ∧ Safe (T x) := by
    simp only [E, Set.mem_compl_iff, mem_insert_iff, mem_ofPred_eq, not_or]
    exact and_congr_right fun h => (reg h).symm
  obtain ⟨p, hp⟩ := hc.joinedIn y ((good y).2 ⟨hy, ht⟩) z
    ((good z).2 ⟨hz, by rwa [he]⟩)
  exact ⟨p, fun s => (good _).1 (hp s)⟩

lemma realize {y z : ℂ} (hy : y ≠ 0) (hz : z ≠ 0) (ht : Safe (T y))
    (he : T z = T y) (p : Sym) (h : ∀ i, vertex z i = vertex y (p i)) :
    p ∈ groupAt (T y) (vertex y) := by
  obtain ⟨u, hu⟩ := pathBetween hy hz ht he
  have hc : Continuous (T ∘ u) := by
    have H := (u.continuous.pow 5)
    simp only [Function.comp_def, T, one_div]
    exact (H.add (H.inv₀ (fun s => pow_ne_zero _ (hu s).1))).neg
  let γ : Path (T y) (T y) := ⟨⟨_, hc⟩, by simp, by simp [he]⟩
  refine ⟨γ, fun s => (hu s).2, fun i => ?_⟩
  exact ⟨⟨⟨_, continuousV u.toContinuousMap (fun s => (hu s).1) i⟩,
    by simp, by simp [h]⟩, fun s => isRoot (hu s).1 i⟩

lemma lower {y : ℂ} (hy : y ≠ 0) (ht : Safe (T y)) :
    range action ⊆ groupAt (T y) (vertex y) := by
  rintro _ ⟨⟨_ | _, a⟩, rfl⟩
  · have hn := mul_ne_zero (unit_ne a) hy
    exact realize hy hn ht ((same hn hy).2 (Or.inl (by rw [mul_pow, unit_pow, one_mul])))
      (rot a) (rotEnd _ _)
  · have hn := mul_ne_zero (unit_ne (-a)) (inv_ne_zero hy)
    refine realize hy hn ht ((same hn hy).2 (.inr ?_)) (mir a) (fun i => ?_)
    · rw [mul_pow, unit_pow, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hy)]
    · simpa only [neg_neg] using mirEnd y (-a) i

def angles (θ : ℂ) (i : Fin 5) : ℂ := 2*cos (θ + 2*Real.pi*i.val/5)

lemma asCos (z : ℂ) : Xof (exp (z*I)) = 2*cos z := by
  rw [Xof, two_cos, neg_mul, exp_neg, one_div]

lemma labels (θ : ℂ) : angles θ = vertex (exp (θ*I)) := by
  funext i
  rw [angles, ← asCos, vertex, unit, ζ, ← exp_natCast_mul, ← exp_add]
  congr 2
  ring

lemma parameter (θ : ℂ) : T (exp (θ*I)) = -(2*cos (5*θ)) := by
  change -Xof (exp (θ*I)^5) = _
  rw [← exp_ofNat_mul, ← mul_assoc, asCos]

/-- Every regular fibre, in *any* of the angle labellings. Profile is an exact
factorisation into two squared linear factors and one more linear factor, all distinct.
groupAt is defined by the actual continuous motions of the five roots. -/
theorem pentagon :
    (∀ t, (∃ x, P.eval x = t ∧ P.derivative.eval x = 0) ↔ t = 2 ∨ t = -2) ∧
    Profile 2 ∧ Profile (-2) ∧
    (∀ t, Safe t →
      (∃ θ, cos (5*θ) = -t/2) ∧
      ∀ θ, cos (5*θ) = -t/2 →
        Function.Injective (angles θ) ∧
        {x : ℂ | x^5 - 5*x^3 + 5*x + t = 0} = range (angles θ) ∧
        groupAt t (angles θ) = range action ∧ (groupAt t (angles θ)).ncard = 10 ∧
        ∀ p ∈ groupAt t (angles θ), ∀ q ∈ groupAt t (angles θ),
          ∃ a, q⁻¹ * p⁻¹ * q * p = rot a) ∧
    ∀ a b, rot a * rot b = rot b * rot a := by
  refine ⟨critical, plus, minus, fun t ht => ⟨?_, fun θ hθ => ?_⟩, commute⟩
  · obtain ⟨z, hz⟩ := cos_surjective (-t/2)
    exact ⟨z/5, by rwa [mul_div_cancel₀ _ (by norm_num : (5:ℂ) ≠ 0)]⟩
  · have e : T (exp (θ*I)) = t := by rw [parameter, hθ]; ring
    rw [labels, ← e]
    rw [← e] at ht
    have hy := exp_ne_zero (θ*I)
    have E := Set.Subset.antisymm (upper hy ht) (lower hy ht)
    refine ⟨distinct hy ht, ?_, E, E ▸ ten, ?_⟩
    · rw [← all hy]
      ext x
      simp only [mem_ofPred_eq, evalP]
      constructor <;> intro h <;> linear_combination -h
    · rw [E]
      exact fun p hp q hq => commutators p q hp hq

end
end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Pentagon
