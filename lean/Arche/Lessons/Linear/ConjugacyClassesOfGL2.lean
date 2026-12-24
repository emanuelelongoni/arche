import Mathlib
import Arche.Lessons.Linear.CentraliserOrdersInGL2
import Arche.Lessons.Linear.TwoByTwoNormalForm

namespace Arche.Lessons.Linear.ConjugacyClassesOfGL2

open Matrix Subgroup ConjClasses CentraliserOrdersInGL2
noncomputable section

variable {F : Type*} [Field F]
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "G" => (Matrix (Fin 2) (Fin 2) F)ˣ
local notation "P" => F × Fˣ
local notation "q" => Nat.card F

def rep (C : ConjClasses G) : G := C.exists_rep.choose
theorem mkRep (C : ConjClasses G) : ConjClasses.mk (rep C) = C := C.exists_rep.choose_spec

def NS (g : G) := ∀ a : F, g.val ≠ a • (1 : M)
abbrev Other (F : Type*) [Field F] := {C : ConjClasses (Matrix (Fin 2) (Fin 2) F)ˣ // NS (rep C)}

-- scalar: direct centrality (grp.linear.centre-of-gl); the order uses
-- CentraliserOrdersInGL2.groupOrder via its scalar lemma (grp.linear.order-of-gl).
def sc (a : Fˣ) : G := GeneralLinearGroup.mkOfDetNeZero (a.val • (1 : M))
  (by simp [a.ne_zero])

theorem central (g : G) (a : F) (e : g.val = a • (1 : M)) (x : G) : x*g*x⁻¹ = g := by
  have comm : x*g = g*x := by
    apply Units.ext
    simp [e]
  rw [comm,mul_inv_cancel_right]

theorem invariant {g h : G} (e : ConjClasses.mk g = ConjClasses.mk h) (n : NS g) : NS h := by
  intro a ha
  obtain ⟨x,hx⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp e.symm)
  exact n a (by rw [← hx,central h a ha x,ha])

theorem scalarCount [Fintype F] :
    Nat.card {C : ConjClasses G // ¬NS (rep C)} = q-1 := by
  have fixed (a : Fˣ) : rep (ConjClasses.mk (sc a)) = sc a := by
    obtain ⟨x,hx⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp (mkRep (ConjClasses.mk (sc a))).symm)
    exact hx.symm.trans (central _ a.val rfl _)
  let f : Fˣ → {C : ConjClasses G // ¬NS (rep C)} :=
    fun a => ⟨ConjClasses.mk (sc a),fun n => n a.val (by rw [fixed]; rfl)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      have e : rep (ConjClasses.mk (sc a)) = rep (ConjClasses.mk (sc b)) :=
        congrArg rep (congrArg Subtype.val h)
      rw [fixed,fixed] at e
      apply Units.ext
      have v : a.val • (1 : M) = b.val • (1 : M) := congrArg Units.val e
      simpa using congrArg (fun A : M => A 0 0) v
    · rintro ⟨C,h⟩
      unfold NS at h
      push Not at h
      obtain ⟨a,ha⟩ := h
      have z : a ≠ 0 := by
        intro e
        have d := GeneralLinearGroup.det_ne_zero (rep C)
        simp [ha,e] at d
      have eq : sc (Units.mk0 a z) = rep C := Units.ext ha.symm
      exact ⟨Units.mk0 a z,Subtype.ext ((congrArg ConjClasses.mk eq).trans (mkRep C))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_units]

-- same-polynomial (core). Coefficients of X² - sX + δ, in that order.
def poly (g : G) : P := (g.val.trace,GeneralLinearGroup.det g)

theorem samePolynomial (g h : G) (ng : NS g) (nh : NS h) :
    ConjClasses.mk g = ConjClasses.mk h ↔ poly g = poly h := by
  rw [mk_eq_mk_iff_isConj,isConj_iff]
  constructor
  · rintro ⟨x,rfl⟩
    apply Prod.ext
    · change g.val.trace = (x.val * g.val * (x⁻¹).val).trace
      rw [trace_mul_comm,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
    · change GeneralLinearGroup.det g = GeneralLinearGroup.det (x*g*x⁻¹)
      rw [map_mul,map_mul,map_inv,mul_comm (GeneralLinearGroup.det x),mul_inv_cancel_right]
  · intro e
    -- grp.zoo.two-by-two-normal-form: compose the two companion changes Q P⁻¹.
    exact TwoByTwoNormalForm.conjugate g h ng nh (congrArg Prod.fst e)
      (congrArg Units.val (congrArg Prod.snd e))

-- every-polynomial: GeneralLinearGroup.mkOfDetNeZero implements grp.linear.general-linear-group.
def companion (p : P) : G :=
  GeneralLinearGroup.mkOfDetNeZero !![0,-p.2.val;1,p.1] (by simp [det_fin_two,p.2.ne_zero])

theorem everyPolynomial (p : P) : NS (companion p) ∧ poly (companion p) = p := by
  constructor
  · intro a e
    change (!![0,-p.2.val;1,p.1] : M) = _ at e
    simpa using congrArg (fun A : M => A 1 0) e
  · apply Prod.ext
    · change trace (!![0,-p.2.val;1,p.1] : M) = _
      simp [trace_fin_two]
    · apply Units.ext
      change det (!![0,-p.2.val;1,p.1] : M) = _
      simp [det_fin_two]

def labels : Other F ≃ P where
  toFun C := poly (rep C.val)
  invFun p := ⟨ConjClasses.mk (companion p),invariant (mkRep _).symm (everyPolynomial p).1⟩
  left_inv C := Subtype.ext (((samePolynomial _ _ (everyPolynomial _).1 C.property).mpr
    (everyPolynomial _).2).trans (mkRep C.val))
  right_inv p := ((samePolynomial _ _ (invariant (mkRep _).symm (everyPolynomial p).1)
    (everyPolynomial p).1).mp (mkRep _)).trans (everyPolynomial p).2

theorem otherCount [Fintype F] : Nat.card (Other F) = q*(q-1) := by
  rw [Nat.card_congr labels,Nat.card_prod,Nat.card_units]

-- sort-polynomials. The nonzero elements are represented by univ.erase 0.
open scoped Classical
variable [Fintype F]

def roots (p : P) := Finset.univ.filter fun a : F => a^2 - p.1*a + p.2.val = 0

theorem memRoots (p : P) (a : F) : a ∈ roots p ↔ a^2 - p.1*a + p.2.val = 0 := by
  simp [roots]

theorem rootNe (p : P) {a : F} (h : a ∈ roots p) : a ≠ 0 := by
  rintro rfl
  simp [memRoots,p.2.ne_zero] at h

theorem pairRoots (p : P) (a b : F) (s : p.1 = a+b) (d : p.2.val = a*b) :
    roots p = {a,b} := by
  ext x
  rw [memRoots,s,d,show x^2-(a+b)*x+a*b = (x-a)*(x-b) by ring]
  simp [mul_eq_zero,sub_eq_zero]

theorem splitRoot (p : P) {a : F} (h : a ∈ roots p) :
    p.2.val = a*(p.1-a) ∧ roots p = {a,p.1-a} := by
  have d : p.2.val = a*(p.1-a) := by linear_combination (memRoots p a).mp h
  exact ⟨d,pairRoots _ _ _ (by ring) d⟩

theorem rootInj (p t : P) (ne : (roots p).Nonempty) (eq : roots p = roots t) : p = t := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨d,e⟩ := splitRoot p ha
  obtain ⟨d',e'⟩ := splitRoot t (eq ▸ ha : a ∈ roots t)
  have f : p.1-a = t.1-a := by
    have u : p.1-a ∈ roots t := by rw [← eq,e]; simp
    have v : t.1-a ∈ roots p := by rw [eq,e']; simp
    rw [e'] at u
    rw [e] at v
    simp only [Finset.mem_insert,Finset.mem_singleton] at u v
    grind
  exact Prod.ext (sub_left_inj.mp f) (Units.ext (by rw [d,d',f]))

def splitPair (a b : Fˣ) : P := (a.val+b.val,a*b)

theorem splitRoots (a b : Fˣ) : roots (splitPair a b) = {a.val,b.val} :=
  pairRoots _ _ _ rfl rfl

theorem subsets (k : ℕ) (hk : k = 1 ∨ k = 2) :
    Nat.card {p : P // (roots p).card = k} = (q-1).choose k := by
  let U := Finset.univ.erase (0 : F)
  have size : U.card = q-1 := by simp [U,Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← size,← Finset.card_powersetCard]
  refine Finset.card_bij (fun p _ => roots p) ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_powersetCard.mpr ⟨fun a ha =>
      Finset.mem_erase.mpr ⟨rootNe p ha,Finset.mem_univ _⟩,(Finset.mem_filter.mp hp).2⟩
  · intro p hp t _ e
    have h := (Finset.mem_filter.mp hp).2
    exact rootInj p t (Finset.card_pos.mp (by omega)) e
  · intro S h
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp h
    have nz (x) (hx : x ∈ S) : x ≠ 0 := (Finset.mem_erase.mp (sub hx)).1
    have pair : ∃ a b : F, S = {a,b} := by
      rcases hk with rfl|rfl
      · obtain ⟨a,e⟩ := Finset.card_eq_one.mp card
        exact ⟨a,a,by simp [e]⟩
      · obtain ⟨a,b,_,e⟩ := Finset.card_eq_two.mp card
        exact ⟨a,b,e⟩
    obtain ⟨a,b,e⟩ := pair
    let x := Units.mk0 a (nz a (by simp [e]))
    let y := Units.mk0 b (nz b (by simp [e]))
    have eq : roots (splitPair x y) = S := (splitRoots x y).trans e.symm
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ card⟩,eq⟩

theorem rPoly (g : G) : r g = (roots (poly g)).card := by
  unfold r Roots
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

def row (F : Type*) [Field F] [Fintype F] (k : ℕ) :=
  Nat.card {C : Other F // r (rep C.val) = k}

theorem rowCount (k : ℕ) : row F k = Nat.card {p : P // (roots p).card = k} :=
  Nat.card_congr (Equiv.subtypeEquiv labels fun C => by rw [rPoly]; rfl)

theorem sortPolynomials :
    2*row F 2 = (q-1)*(q-2) ∧ row F 1 = q-1 ∧ 2*row F 0 = q*(q-1) := by
  have two : 2*row F 2 = (q-1)*(q-2) := by
    rw [rowCount,subsets 2 (.inr rfl),Nat.choose_two_right,mul_comm 2,
      Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self _)]
    rfl
  have one : row F 1 = q-1 := by rw [rowCount,subsets 1 (.inl rfl),Nat.choose_one_right]
  refine ⟨two,one,?_⟩
  have sum : row F 0 + row F 1 + row F 2 = q*(q-1) := by
    let _ := Fintype.ofFinite (Other F)
    let f := fun C : Other F => r (rep C.val)
    have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := Finset.range 3) (f := f) (fun C _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (rootBound (rep C.val))))
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,otherCount,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_one] at h
    unfold row
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simpa only [f,r,Roots,Nat.card_eq_fintype_card,Fintype.card_subtype] using h.symm
  have q2 : 1 < q := Finite.one_lt_card
  have eq : q*(q-1) = (q-1)*(q-2)+2*(q-1) := by
    rw [mul_comm q, mul_comm 2, ← mul_add,Nat.sub_add_cancel q2]
  omega

-- representatives
def upper (a b : Fˣ) (z : F) : G :=
  GeneralLinearGroup.mkOfDetNeZero !![a.val,z;0,b.val]
    (by simp [det_fin_two,a.ne_zero,b.ne_zero])

omit [Fintype F] in
theorem upperPoly (a b : Fˣ) (z : F) : poly (upper a b z) = splitPair a b := by
  apply Prod.ext
  · change trace (!![a.val,z;0,b.val] : M) = a.val + b.val
    simp [trace_fin_two]
  · apply Units.ext
    change det (!![a.val,z;0,b.val] : M) = a.val * b.val
    simp [det_fin_two]

omit [Fintype F] in
theorem diagonalNS (a b : Fˣ) (h : a ≠ b) : NS (upper a b 0) := by
  intro t e
  change (!![a.val,0;0,b.val] : M) = _ at e
  have x := congrArg (fun A : M => A 0 0) e
  have y := congrArg (fun A : M => A 1 1) e
  simp at x y
  exact h (Units.ext (x.trans y.symm))

omit [Fintype F] in
theorem jordanNS (a : Fˣ) : NS (upper a a 1) := by
  intro t e
  change (!![a.val,1;0,a.val] : M) = _ at e
  simpa using congrArg (fun A : M => A 0 1) e

theorem scalarRoots (g : G) (h : ¬NS g) : r g = 1 := by
  unfold NS at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  have s : (poly g).1 = a+a := by
    change g.val.trace = _
    rw [ha,trace_fin_two]; simp
  have d : (poly g).2.val = a*a := by
    change g.val.det = _
    rw [ha,det_fin_two]; simp
  rw [rPoly,pairRoots _ a a s d]
  simp

theorem notDiagonal (g : G) (n : NS g) (one : r g = 1) (D : G) (u v : F)
    (d : D.val = !![u,0;0,v]) : ConjClasses.mk g ≠ ConjClasses.mk D := by
  intro e
  have nd := invariant e n
  have same := (samePolynomial g D n nd).mp e
  have s : (poly D).1 = u+v := by
    change D.val.trace = _
    rw [d]; simp [trace_fin_two]
  have k : (poly D).2.val = u*v := by
    change D.val.det = _
    rw [d]; simp [det_fin_two]
  rw [rPoly,same,pairRoots _ u v s k] at one
  by_cases eq : u = v
  · apply nd v
    rw [d,eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [Finset.card_pair eq] at one
    contradiction

def Representatives (g : G) : Prop :=
  (r g = 2 → ∃ a b : Fˣ, a ≠ b ∧ poly g = splitPair a b ∧
    ConjClasses.mk g = ConjClasses.mk (upper a b 0)) ∧
  (r g = 1 → (∃ a : Fˣ, poly g = splitPair a a ∧
    ConjClasses.mk g = ConjClasses.mk (upper a a 1)) ∧
    ∀ D : G, ∀ u v : F, D.val = !![u,0;0,v] → ConjClasses.mk g ≠ ConjClasses.mk D) ∧
  (r g = 0 → ConjClasses.mk g = ConjClasses.mk (companion (poly g)))

theorem representatives (g : G) (n : NS g) : Representatives g := by
  refine ⟨fun h => ?_,fun h => ⟨?_,notDiagonal g n h⟩,fun _ =>
    (samePolynomial _ _ n (everyPolynomial _).1).mpr (everyPolynomial _).2.symm⟩
  · rw [rPoly] at h
    obtain ⟨x,y,ne,e⟩ := Finset.card_eq_two.mp h
    let a := Units.mk0 x (rootNe (poly g) (by simp [e]))
    let b := Units.mk0 y (rootNe (poly g) (by simp [e]))
    have ab : a ≠ b := fun eq => ne (congrArg Units.val eq)
    have same : poly g = splitPair a b :=
      rootInj _ _ (by rw [e]; simp) (e.trans (splitRoots a b).symm)
    exact ⟨a,b,ab,same,(samePolynomial _ _ n (diagonalNS a b ab)).mpr
      (same.trans (upperPoly a b 0).symm)⟩
  · rw [rPoly] at h
    obtain ⟨x,e⟩ := Finset.card_eq_one.mp h
    let a := Units.mk0 x (rootNe (poly g) (by simp [e]))
    have same : poly g = splitPair a a :=
      rootInj _ _ (by rw [e]; simp) (by rw [splitRoots,e]; simp [a])
    exact ⟨a,same,(samePolynomial _ _ n (jordanNS a)).mpr (same.trans (upperPoly a a 1).symm)⟩

-- sizes: grp.linear.centraliser-orders-in-gl2
def Sizes (g : G) : Prop :=
  (r g = 2 → Nat.card (Cl g) = q*(q+1) ∧ Nat.card (centralizer {g}) = (q-1)^2) ∧
  (r g = 1 → Nat.card (Cl g) = q^2-1 ∧ Nat.card (centralizer {g}) = q*(q-1)) ∧
  (r g = 0 → Nat.card (Cl g) = q*(q-1) ∧ Nat.card (centralizer {g}) = q^2-1)

theorem sizes (g : G) (n : NS g) : Sizes g := by
  obtain ⟨_,_,_,_,a,b,c,_,d,e,f,_⟩ := centraliserOrders g n
  exact ⟨fun h => ⟨f h,c h⟩,fun h => ⟨e h,b h⟩,fun h => ⟨d h,a h⟩⟩

-- total
theorem total : Nat.card (ConjClasses G) = q^2-1 := by
  have h := Nat.card_congr (Equiv.sumCompl (fun C : ConjClasses G => NS (rep C)))
  rw [Nat.card_sum,scalarCount,otherCount] at h
  rw [← h,(factors (F := F)).1]
  ring

theorem conjugacyClasses :
    (∀ a : F, a ≠ 0 → ∃ z : G, z.val = a • (1 : M) ∧ centralizer {z} = ⊤ ∧
      Nat.card (centralizer {z}) = q*(q-1)*(q^2-1) ∧ Cl z = {z}) ∧
    Nat.card {C : ConjClasses G // ¬NS (rep C)} = q-1 ∧
    (∀ g h : G, NS g → NS h → (ConjClasses.mk g = ConjClasses.mk h ↔ poly g = poly h)) ∧
    (∀ p : P, NS (companion p) ∧ poly (companion p) = p) ∧
    Nat.card (Other F) = q*(q-1) ∧
    (2*row F 2 = (q-1)*(q-2) ∧ row F 1 = q-1 ∧ 2*row F 0 = q*(q-1)) ∧
    (∀ g : G, ¬NS g → r g = 1) ∧
    (∀ g : G, NS g → Representatives g ∧ Sizes g) ∧
    Nat.card (ConjClasses G) = q^2-1 :=
  ⟨CentraliserOrdersInGL2.scalar,scalarCount,samePolynomial,everyPolynomial,otherCount,
   sortPolynomials,scalarRoots,fun g n => ⟨representatives g n,sizes g n⟩,total⟩

end
end Arche.Lessons.Linear.ConjugacyClassesOfGL2
