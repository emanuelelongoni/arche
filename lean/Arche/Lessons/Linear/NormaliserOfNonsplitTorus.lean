import Mathlib
import Arche.Lessons.Linear.ElementOrdersInGL2

namespace Arche.Lessons.Linear.NormaliserOfNonsplitTorus
open Matrix Subgroup NonsplitTorus ElementOrdersInGL2
noncomputable section
variable {F : Type*} [Field F] [Fintype F]
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "G" => (Matrix (Fin 2) (Fin 2) F)ˣ
local notation "q" => Nat.card F
local notation "T" g:arg => Subgroup.centralizer ({g} : Set G)

-- frobenius: Mathlib add_pow_char_pow iterates the characteristic-p binomial identity.
-- scalarOrders uses orderOf_dvd_natCard. exhaust uses Polynomial.card_roots'.
open Polynomial in
theorem frobenius {L : Type*} [Field L] (i : F →+* L) :
    ∃ φ : L →+* L, (∀ x, φ x = x^q) ∧ Function.Injective φ ∧
      (∀ a, φ (i a) = i a) ∧ (∀ x, φ x = x → ∃ a, i a = x) := by
  obtain ⟨p,hp,e,pr,he⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨pr⟩
  have : CharP L p := charP_of_injective_ringHom i.injective p
  have hq := size (F := F)
  let φ : L →+* L :=
    { toFun := fun x => x^q
      map_one' := one_pow _
      map_zero' := zero_pow (by omega)
      map_mul' := fun x y => mul_pow x y _
      map_add' := fun x y => by
        rw [Nat.card_eq_fintype_card,he]
        exact add_pow_char_pow x y p e }
  have inj : Function.Injective φ := by
    intro x y h
    have hz : (x-y)^q = 0 := show φ (x-y) = 0 by rw [map_sub,h,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have fix (a : F) : φ (i a) = i a := by
    change i a ^ q = i a
    rw [← map_pow]
    by_cases ha : a = 0
    · rw [ha,zero_pow (by omega)]
    have u : a^(q-1) = 1 := congrArg Units.val
      (orderOf_dvd_iff_pow_eq_one.mp (scalarOrders (Units.mk0 a ha)))
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ q),pow_succ,u,one_mul]
  refine ⟨φ,fun _ => rfl,inj,fix,?_⟩
  intro x hx
  let P : L[X] := X^q-X
  have deg : P.natDegree = q := natDegree_X_pow_sub_X hq
  apply exhaust P (by rw [deg]; omega) i i.injective deg
  · intro a
    simp only [P,eval_sub,eval_pow,eval_X]
    exact sub_eq_zero.mpr (fix a)
  · simp only [P,eval_sub,eval_pow,eval_X]
    exact sub_eq_zero.mpr hx

omit [Fintype F] in
theorem memT (g x : G) : x ∈ T g ↔ x*g*x⁻¹ = g := by
  rw [mem_centralizer_singleton_iff,mul_inv_eq_iff_eq_mul]
  rfl

omit [Fintype F] in
theorem membership (g : G) (h : NoRoot g.val) (x : G) :
    x ∈ T g ↔ x.val ∈ K g.val := by
  have e : asGL g.val h = g := Units.ext rfl
  simpa only [NonsplitTorus.C,e] using centraliser _ h x

omit [Fintype F] in
theorem inField (g : G) (x : K g.val) (s d : F) :
    x*x = algebraMap F (K g.val) s * x - algebraMap F (K g.val) d ↔
    x.val*x.val = s • x.val - d • (1 : M) := by
  rw [Subtype.ext_iff]
  change x.val*x.val = algebraMap F M s * x.val - algebraMap F M d ↔ _
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul,Matrix.one_mul]

-- second-root: subtract the two trace-determinant equations at y.
omit [Fintype F] in
theorem coefficients (y : M) (ns : ∀ a : F, y ≠ a • (1 : M)) (s d : F)
    (hy : y*y = s • y - d • (1 : M)) : y.trace = s ∧ y.det = d := by
  have sub : (y.trace-s) • y = (y.det-d) • (1 : M) := by
    rw [sub_smul,sub_smul]
    have h := traceDet y
    rw [hy] at h
    apply sub_eq_zero.mp
    calc
      _ = (y.trace • y - y.det • (1 : M)) - (s • y - d • (1 : M)) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  have ht : y.trace = s := by
    by_contra ne
    apply ns ((y.trace-s)⁻¹ * (y.det-d))
    rw [← smul_smul,← sub,inv_smul_smul₀ (sub_ne_zero.mpr ne)]
  rw [ht,sub_self,zero_smul] at sub
  exact ⟨ht,sub_eq_zero.mp ((smul_eq_zero.mp sub.symm).resolve_right one_ne_zero)⟩

omit [Fintype F] in
theorem secondRoot (g : G) (h : NoRoot g.val)
    (φ : K g.val →+* K g.val) (pow : ∀ x, φ x = x^q) (inj : Function.Injective φ)
    (fix : ∀ a, φ (algebraMap F (K g.val) a) = algebraMap F (K g.val) a)
    (onlyScalars : ∀ x, φ x = x → ∃ a, algebraMap F (K g.val) a = x) :
    g^q ≠ g ∧ (∀ a : F, (g^q).val ≠ a • (1 : M)) ∧ g^q ∈ T g ∧
    (g^q).val*(g^q).val = g.val.trace • (g^q).val - g.val.det • (1 : M) ∧
    (g^q).val.trace = g.val.trace ∧ (g^q).val.det = g.val.det ∧
    ∃ n : G, n*g*n⁻¹ = g^q := by
  have ns := (invertibleNotScalar _ h).2
  have notScalar (a : F) (e : algebraMap F (K g.val) a = inside g) : False := by
    apply ns a
    rw [← Algebra.algebraMap_eq_smul_one]
    exact congrArg Subtype.val e.symm
  have ne : g^q ≠ g := by
    intro e
    obtain ⟨a,ha⟩ := onlyScalars (inside g) (by rw [pow]; exact Subtype.ext (congrArg Units.val e))
    exact notScalar a ha
  have ns' : ∀ a : F, (g^q).val ≠ a • (1 : M) := by
    intro a e
    apply notScalar a
    apply inj
    rw [fix,pow]
    rw [← Algebra.algebraMap_eq_smul_one] at e
    exact Subtype.ext e.symm
  have hm := (T g).pow_mem ((membership g h g).mpr (inside g).property) q
  have eq := congrArg φ ((inField g (inside g) _ _).mpr (traceDet g.val))
  rw [map_mul,map_sub,map_mul,fix,fix,pow] at eq
  have eq' : (g^q).val*(g^q).val = g.val.trace • (g^q).val - g.val.det • (1 : M) :=
    (inField g _ _ _).mp eq
  obtain ⟨ht,hd⟩ := coefficients _ ns' _ _ eq'
  exact ⟨ne,ns',hm,eq',ht,hd,TwoByTwoNormalForm.conjugate g _ ns ns' ht.symm hd.symm⟩

-- normalises: conjugation on matrices, including the zero matrix.
def conjugation (n : G) (x : M) := n.val*x*(n⁻¹).val

omit [Fintype F] in
theorem onPair (g n : G) (hn : n*g*n⁻¹ = g^q) (a b : F) :
    conjugation n (pair g.val (a,b)) = pair (g^q).val (a,b) := by
  unfold conjugation
  simp only [pair,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    ← Units.val_mul,hn,mul_inv_cancel,Units.val_one]

theorem normalises (g n : G) (h : NoRoot g.val) (hn : n*g*n⁻¹ = g^q)
    (ne : g^q ≠ g) (hm : g^q ∈ T g) :
    conjugation n '' (K g.val : Set M) = K g.val ∧
    n ∈ normalizer (T g : Set G) ∧ n ∉ T g := by
  have inj : Function.Injective (conjugation n) := by
    have left (x : M) : conjugation n⁻¹ (conjugation n x) = x := by
      unfold conjugation
      rw [inv_inv,← mul_assoc,← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,
        one_mul,mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,mul_one]
    exact Function.LeftInverse.injective (g := conjugation n⁻¹) left
  have sub : Set.MapsTo (conjugation n) (K g.val) (K g.val) := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    rw [onPair g n hn]
    exact (K g.val).add_mem ((K g.val).smul_mem (K g.val).one_mem a)
      ((K g.val).smul_mem ((membership g h _).mp hm) b)
  have eq : conjugation n '' (K g.val : Set M) = K g.val := by
    let f : K g.val → K g.val := fun x => ⟨_,sub x.property⟩
    have fi : Function.Injective f := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
    apply Set.Subset.antisymm sub.image_subset
    intro x hx
    obtain ⟨y,hy⟩ := Finite.surjective_of_injective fi ⟨x,hx⟩
    exact ⟨y.val,y.property,congrArg Subtype.val hy⟩
  refine ⟨eq,mem_normalizer_iff.mpr ?_,fun e => ne (hn.symm.trans ((memT g n).mp e))⟩
  intro x
  rw [membership g h,membership g h]
  change x.val ∈ K g.val ↔ conjugation n x.val ∈ K g.val
  refine ⟨fun hx => sub hx,fun hx => ?_⟩
  have hy : conjugation n x.val ∈ conjugation n '' (K g.val : Set M) := eq.symm ▸ hx
  obtain ⟨y,hy,he⟩ := hy
  exact inj he ▸ hy

-- two-roots: apply the same degree bound in one field, now to a quadratic.
open Polynomial in
theorem quadratic {L : Type*} [Field L] (s d x y z : L) (ne : y ≠ x)
    (hx : x*x = s*x-d) (hy : y*y = s*y-d) (hz : z*z = s*z-d) :
    z = x ∨ z = y := by
  let P : L[X] := Polynomial.C 1 * X^2 + Polynomial.C (-s)*X + Polynomial.C d
  have deg : P.natDegree = 2 := natDegree_quadratic one_ne_zero
  have root (t : L) (e : t*t = s*t-d) : P.eval t = 0 := by
    simp [P,pow_two,e]
    ring
  let f : Bool → L := fun b => if b then y else x
  have inj : Function.Injective f := by
    intro b c
    cases b <;> cases c <;> simp [f,ne,Ne.symm ne]
  obtain ⟨b,hb⟩ := exhaust P (by omega) f inj (by simpa using deg)
    (by rintro (_|_); exact root x hx; exact root y hy) z (root z hz)
  cases b
  · exact Or.inl hb.symm
  · exact Or.inr hb.symm

omit [Fintype F] in
theorem twoRoots (g : G) (h : NoRoot g.val) (ne : g^q ≠ g)
    (hm : g^q ∈ T g)
    (eq : (g^q).val*(g^q).val = g.val.trace • (g^q).val - g.val.det • (1 : M))
    (m : G) (mn : m ∈ normalizer (T g : Set G)) :
    m*g*m⁻¹ = g ∨ m*g*m⁻¹ = g^q := by
  have mg := (mem_normalizer_iff.mp mn g).mp ((membership g h g).mpr (inside g).property)
  let : Field (K g.val) := (fieldK _ h).toField
  let y : K g.val := ⟨_,(membership g h _).mp hm⟩
  let z : K g.val := ⟨_,(membership g h _).mp mg⟩
  -- Mathlib Matrix.trace_units_conj and Matrix.det_units_conj.
  have hz : z.val*z.val = g.val.trace • z.val - g.val.det • (1 : M) := by
    have ht : z.val.trace = g.val.trace := trace_units_conj m g.val
    have hd : z.val.det = g.val.det := det_units_conj m g.val
    rw [traceDet,ht,hd]
  rcases quadratic (algebraMap F (K g.val) g.val.trace) (algebraMap F (K g.val) g.val.det)
      (inside g) y z (fun e => ne (Units.ext (congrArg Subtype.val e)))
      ((inField g _ _ _).mpr (traceDet g.val)) ((inField g _ _ _).mpr eq)
      ((inField g _ _ _).mpr hz) with e|e
  · exact Or.inl (Units.ext (congrArg Subtype.val e))
  · exact Or.inr (Units.ext (congrArg Subtype.val e))

omit [Fintype F] in
theorem cosets (g n : G) (hn : n*g*n⁻¹ = g^q) (nn : n ∈ normalizer (T g : Set G))
    (nt : n ∉ T g) (roots : ∀ m ∈ normalizer (T g : Set G), m*g*m⁻¹ = g ∨ m*g*m⁻¹ = g^q) :
    (↑(normalizer (T g : Set G)) : Set G) = (T g : Set G) ∪ (fun t => n*t) '' (T g : Set G) ∧
    (T g).relIndex (normalizer (T g : Set G)) = 2 := by
  have cover (m : G) (hm : m ∈ normalizer (T g : Set G)) : m ∈ T g ∨ n⁻¹*m ∈ T g := by
    rcases roots m hm with e|e
    · exact Or.inl ((memT g m).mpr e)
    right
    rw [memT]
    calc
      _ = n⁻¹*(m*g*m⁻¹)*n := by group
      _ = g := by rw [e,← hn]; group
  constructor
  · ext m
    constructor
    · intro hm
      rcases cover m hm with h|h
      · exact Or.inl h
      · exact Or.inr ⟨_,h,mul_inv_cancel_left n m⟩
    · rintro (h|⟨t,ht,rfl⟩)
      · exact le_normalizer h
      exact (normalizer (T g : Set G)).mul_mem nn (le_normalizer ht)
  · refine relIndex_eq_two_iff'.mpr ⟨n⁻¹,(normalizer (T g : Set G)).inv_mem nn,?_⟩
    intro m hm
    rw [xor_iff_or_and_not_and]
    refine ⟨(cover m hm).symm,?_⟩
    rintro ⟨a,b⟩
    apply nt
    have bad := (T g).mul_mem b ((T g).inv_mem a)
    simpa using bad

-- action: use the same coordinates as in onPair, now applying φ.
omit [Fintype F] in
theorem action (g n : G) (h : NoRoot g.val) (hn : n*g*n⁻¹ = g^q)
    (φ : K g.val →+* K g.val) (pow : ∀ x, φ x = x^q)
    (fix : ∀ a, φ (algebraMap F (K g.val) a) = algebraMap F (K g.val) a)
    (k : G) (hk : k ∈ T g) : n*k*n⁻¹ = k^q := by
  obtain ⟨⟨a,b⟩,he⟩ := (membership g h k).mp hk
  let i := algebraMap F (K g.val)
  have coords (x : K g.val) : (i a + i b * x).val = pair x.val (a,b) := by
    change algebraMap F M a + algebraMap F M b * x.val = _
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul,Matrix.one_mul]
    rfl
  have base : (i a + i b * inside g).val = k.val := (coords _).trans he
  apply Units.ext
  change conjugation n k.val = k.val^q
  calc
    _ = pair (g^q).val (a,b) := by rw [← he,onPair g n hn]
    _ = (φ (i a + i b * inside g)).val := by
      rw [map_add,map_mul,fix,fix,pow]
      exact (coords (inside g ^ q)).symm
    _ = k.val^q := by rw [pow,Subalgebra.coe_pow,base]

theorem normaliserOfNonsplitTorus (g : G) (h : NoRoot g.val) :
    Nat.card (K g.val) = q^2 ∧ Nat.card (T g) = q^2-1 ∧ IsCyclic (T g) ∧
    g^q ∈ T g ∧ g^q ≠ g ∧ (g^q).val.trace = g.val.trace ∧ (g^q).val.det = g.val.det ∧
    (∃ n : G, n*g*n⁻¹ = g^q) ∧
    ∀ n : G, n*g*n⁻¹ = g^q →
      n ∈ normalizer (T g : Set G) ∧ n ∉ T g ∧
      (↑(normalizer (T g : Set G)) : Set G) = (T g : Set G) ∪ (fun t => n*t) '' (T g : Set G) ∧
      (T g).relIndex (normalizer (T g : Set G)) = 2 ∧
      Nat.card (normalizer (T g : Set G)) = 2*(q^2-1) ∧
      (∀ k ∈ T g, n*k*n⁻¹ = k^q) ∧
      (q = 2 → Nat.card (T g) = 3 ∧ normalizer (T g : Set G) = ⊤) := by
  have data := cyclic _ h
  have eg : asGL g.val h = g := Units.ext rfl
  unfold NonsplitTorus.C at data
  rw [eg] at data
  let : Field (K g.val) := (fieldK _ h).toField
  -- frobenius
  obtain ⟨φ,pow,inj,fix,onlyScalars⟩ := frobenius (algebraMap F (K g.val))
  -- second-root
  obtain ⟨ne,_,hm,eq,ht,hd,ex⟩ := secondRoot g h φ pow inj fix onlyScalars
  refine ⟨data.1,data.2.1,data.2.2,hm,ne,ht,hd,ex,?_⟩
  intro n hn
  -- normalises
  obtain ⟨_,nn,nt⟩ := normalises g n h hn ne hm
  -- two-roots
  obtain ⟨union,index⟩ := cosets g n hn nn nt (twoRoots g h ne hm eq)
  have count : Nat.card (normalizer (T g : Set G)) = 2*(q^2-1) := by
    rw [← relIndex_mul_card (T g) (normalizer (T g : Set G)),index,inf_eq_left.mpr le_normalizer,data.2.1]
  -- action
  refine ⟨nn,nt,union,index,count,action g n h hn φ pow fix,?_⟩
  intro hq
  constructor
  · rw [data.2.1,hq]
    norm_num
  · apply Subgroup.eq_top_of_card_eq
    rw [count,CentraliserOrdersInGL2.groupOrder,hq]

end
end Arche.Lessons.Linear.NormaliserOfNonsplitTorus
