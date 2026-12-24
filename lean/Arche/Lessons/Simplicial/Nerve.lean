import Mathlib
import Arche.Lessons.Simplicial.Chains
import Arche.Lessons.Simplicial.Cone

noncomputable section
namespace Arche.Lessons.Simplicial.Nerve
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Boundary
open scoped Classical
variable {R A U : Type} [CommRing R] [Fintype A] [Fintype U] [LinearOrder A] [LinearOrder U]
abbrev Vec (R A : Type) := Finset A → R
abbrev Mat (R A U : Type) := Finset A → Vec R U
abbrev Family (A U : Type) := Finset A → Finset U → Prop

def coord (R A : Type) [CommRing R] [LinearOrder A] [Fintype A] :
    E R A ≃ₗ[R] Vec R A := (basis R).equivFun
def D (R A : Type) [CommRing R] [LinearOrder A] [Fintype A] : Vec R A →ₗ[R] Vec R A :=
  (coord R A).toLinearMap.comp ((d R).comp (coord R A).symm.toLinearMap)

lemma dc (x : E R A) : D R A (coord R A x) = coord R A (d R x) := by simp [D]
lemma dd (x : Vec R A) : D R A (D R A x) = 0 := by
  obtain ⟨y,rfl⟩ := (coord R A).surjective x
  rw [dc,dc,show d R (d R y) = 0 from CliffordAlgebra.contractLeft_contractLeft _ _,map_zero]

def tr {I J X : Type} (x : I → J → X) : J → I → X := fun j i => x i j
def hor (x : Mat R A U) : Mat R A U := fun s => D R U (x s)
def ver (x : Mat R A U) : Mat R A U := tr (hor (tr x))

lemma comm (x : Mat R A U) : hor (ver x) = ver (hor x) := by
  have expand {I : Type} [Fintype I] (L : (I → R) →ₗ[R] I → R) (u : I → R) (i : I) :
      L u i = ∑ j, u j * L (Pi.basisFun R I j) i := by
    conv => lhs; arg 2; rw [← (Pi.basisFun R I).sum_repr u]
    simp [map_sum,Finset.sum_apply]
  funext s t
  change D R U (fun b => D R A (fun a => x a b) s) t =
    D R A (fun a => D R U (x a) t) s
  rw [expand,expand (D R A) (fun a => D R U (x a) t)]
  conv => lhs; arg 2; ext b; lhs; rw [expand]
  conv => rhs; arg 2; ext a; lhs; rw [expand]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def At (P : Family A U) (p q : ℕ) (x : Mat R A U) :=
  ∀ s t, x s t ≠ 0 → s.card = p ∧ t.card = q ∧ P s t

-- Each nonzero row is the augmented complex of a nonempty acyclic fibre.
def Rows (R : Type) [CommRing R] (P : Family A U) :=
  ∀ s : Finset A, s.Nonempty → (∃ t, P s t) →
    ∃ K : Chains.Complex U, (∀ t, P s t ↔ t ∈ K.faces) ∧
      ∀ j, Subsingleton (H R K true j)

lemma support (K : Chains.Complex A) (j : ℕ) (x : E R A) :
    x ∈ C R K j ↔ ∀ s, coord R A x s ≠ 0 → s.card = j ∧ s ∈ K.faces := by
  rw [supports]
  simp only [Finsupp.mem_support_iff,coord,Module.Basis.equivFun_apply,and_comm]

variable {P : Family A U} {x y : Mat R A U} {p q : ℕ}
omit [Fintype A] [Fintype U] [LinearOrder A] [LinearOrder U] in
lemma swapAt (h : At P p q x) : At (tr P) q p (tr x) :=
  fun s t e => ⟨(h t s e).2.1,(h t s e).1,(h t s e).2.2⟩

omit [Fintype A] [LinearOrder A] in
lemma lower (r : Rows R P) (h : At P (p+1) q x) : At P (p+1) (q-1) (hor x) := by
  intro s t e
  have m : ∃ u, x s u ≠ 0 := by
    by_contra! no
    exact e (by simp [hor,show x s = 0 from funext no])
  obtain ⟨u,hu⟩ := m
  have a := h s u hu
  obtain ⟨K,hK,_⟩ := r s (Finset.card_pos.mp (by rw [a.1]; omega)) ⟨u,a.2.2⟩
  obtain ⟨v,hv⟩ := (coord R U).surjective (x s)
  have c := (support K q v).mpr fun i hi =>
    let g := h s i (by rwa [← hv])
    ⟨g.2.1,(hK _).mp g.2.2⟩
  have z := (support _ _ _).mp (d_mem R c) t (by rwa [← dc,hv])
  exact ⟨a.1,z.1,(hK _).mpr z.2⟩

omit [Fintype A] [LinearOrder A] in
lemma fill (r : Rows R P) (h : At P (p+1) q x) (e : hor x = 0) :
    ∃ y, At P (p+1) (q+1) y ∧ hor y = x := by
  have each (s : Finset A) : ∃ v : Vec R U, (∀ t, v t ≠ 0 →
      s.card = p+1 ∧ t.card = q+1 ∧ P s t) ∧ D R U v = x s := by
    by_cases z : x s = 0
    · exact ⟨0,by simp,by rw [map_zero,z]⟩
    obtain ⟨u,hu⟩ := Function.ne_iff.mp z
    have a := h s u hu
    obtain ⟨K,hK,ac⟩ := r s (Finset.card_pos.mp (by rw [a.1]; omega)) ⟨u,a.2.2⟩
    obtain ⟨v,hv⟩ := (coord R U).surjective (x s)
    have c := (support K q v).mpr fun i hi =>
      let g := h s i (by rwa [← hv])
      ⟨g.2.1,(hK _).mp g.2.2⟩
    have dv : d R v = 0 := (coord R U).injective (by rw [← dc,hv,map_zero]; exact congrFun e s)
    let w : Z R K true q := ⟨v,c,LinearMap.mem_ker.mpr (by simp [diff,dv])⟩
    have b : v ∈ B R K true q :=
      (Submodule.Quotient.mk_eq_zero ((B R K true q).comap (Z R K true q).subtype) (x := w)).mp
        ((ac q).elim _ _)
    obtain ⟨l,hl,g⟩ := b
    have gl : d R l = v := by simpa [diff] using g
    refine ⟨coord R U l,fun t ht => ?_,by rw [dc,gl,hv]⟩
    have j := (support _ _ _).mp hl t ht
    exact ⟨a.1,j.1,(hK _).mpr j.2⟩
  choose v hv he using each
  exact ⟨v,hv,funext he⟩


-- Read a total cycle from one edge of the augmented table to the other.
-- Absorb the alternating signs in successive components, so that each
-- vertical boundary equals the next horizontal boundary.
def Link (P : Family A U) (p q : ℕ) : ℕ → Mat R A U → Mat R A U → Prop
  | 0,x,y => ∃ z, At P (p+1) (q+1) z ∧ hor z = x ∧ ver z = y
  | n+1,x,y => ∃ z, At P (p+n+2) (q+1) z ∧ hor z = x ∧ Link P p (q+1) n (ver z) y

variable {n : ℕ}

lemma snoc {z : Mat R A U} (h : Link P (p+1) q n x (hor z))
    (a : At P (p+1) (q+n+2) z) : Link P p q (n+1) x (ver z) := by
  induction n generalizing q x with
  | zero =>
    simp only [Link] at h ⊢
    obtain ⟨t,ht,et,g⟩ := h
    exact ⟨t,ht,et,z,a,g.symm,rfl⟩
  | succ n ih =>
    rw [Link] at h ⊢
    obtain ⟨t,ht,et,g⟩ := h
    refine ⟨t,?_,et,ih g ?_⟩
    · convert ht using 1; omega
    · convert a using 1; omega

lemma reverseLink (h : Link P p q n x y) : Link (tr P) q p n (tr y) (tr x) := by
  induction n generalizing q x with
  | zero =>
    rw [Link] at h ⊢
    obtain ⟨z,hz,rfl,rfl⟩ := h
    exact ⟨tr z,swapAt hz,rfl,rfl⟩
  | succ n ih =>
    rw [Link] at h
    obtain ⟨z,hz,rfl,g⟩ := h
    exact snoc (z := tr z) (ih g) (swapAt hz)

omit [Fintype U] [LinearOrder U] in
lemma downV (c : Rows R (tr P)) (h : At P p (q+1) x) : At P (p-1) (q+1) (ver x) :=
  swapAt (lower c (swapAt h))

omit [Fintype U] [LinearOrder U] in
lemma vv (z : Mat R A U) : ver (ver z) = 0 := by
  funext s t
  exact congrFun (dd (tr z t)) s

lemma extend (r : Rows R P) (c : Rows R (tr P)) (h : At P (p+n+1) q x)
    (hx : hor x = 0) (e : n ≠ 0 → ver x = 0) : ∃ y, Link P p q n x y := by
  induction n generalizing x q with
  | zero =>
    obtain ⟨z,hz,g⟩ := fill r h hx
    exact ⟨ver z,by rw [Link]; exact ⟨z,hz,g,rfl⟩⟩
  | succ n ih =>
    obtain ⟨z,hz,g⟩ := fill r h hx
    obtain ⟨y,hy⟩ := ih (x := ver z) (q := q+1) (downV c hz)
      (by rw [comm,g,e (Nat.succ_ne_zero _)]) (fun _ => vv z)
    exact ⟨y,by rw [Link]; exact ⟨z,hz,g,hy⟩⟩

lemma startAt (r : Rows R P) (h : Link P p q n x y) :
    At P (p+n+1) q x ∧ (n ≠ 0 → hor x = 0) := by
  cases n <;> rw [Link] at h <;> obtain ⟨z,hz,rfl,_⟩ := h <;>
    exact ⟨lower r hz,fun _ => funext (fun s => dd (z s))⟩

lemma shift (r : Rows R P) (c : Rows R (tr P)) (h : Link P p q n x y)
    {a : Mat R A U} (ha : At P (p+n+1) (q+1) a) (ea : hor a = x) (va : ver a = 0) :
    ∃ b, At P p (q+n+2) b ∧ hor b = y := by
  have move {i j : ℕ} {u v : Mat R A U} (hu : At P (i+1) (j+1) u)
      (hv : At P (i+1) (j+1) v) (g : hor v = hor u) (f : ver v = 0) :
      ∃ b, At P i (j+2) b ∧ hor b = ver u ∧ ver b = 0 := by
    have sub : At P (i+1) (j+1) (u-v) := by
      intro s t e
      by_cases m : u s t = 0
      · exact hv s t (fun w => e (by simp [m,w]))
      · exact hu s t m
    obtain ⟨b,hb,eb⟩ := fill r sub (by
      funext s
      exact (map_sub (D R U) (u s) (v s)).trans (sub_eq_zero.mpr (congrFun g.symm s)))
    refine ⟨ver b,downV c hb,?_,vv b⟩
    rw [comm,eb]
    have eq : ver (u-v) = ver u - ver v := by
      funext s t
      exact congrFun (map_sub (D R A) (tr u t) (tr v t)) s
    rw [eq,f,sub_zero]
  induction n generalizing x q a with
  | zero =>
    rw [Link] at h
    obtain ⟨z,hz,rfl,rfl⟩ := h
    obtain ⟨b,hb,g,_⟩ := move hz ha ea va
    exact ⟨b,hb,g⟩
  | succ n ih =>
    rw [Link] at h
    obtain ⟨z,hz,rfl,h⟩ := h
    obtain ⟨b,hb,g,f⟩ := move hz ha ea va
    rw [show q+(n+1)+2 = q+1+n+2 by omega]
    exact ih h hb g f


lemma linear {x' y' : Mat R A U} (h : Link P p q n x y) (g : Link P p q n x' y')
    (a b : R) : Link P p q n (a • x + b • x') (a • y + b • y') := by
  have add {i j : ℕ} {u v : Mat R A U} (m : At P i j u) (l : At P i j v) :
      At P i j (a • u + b • v) := by
    intro s t e
    by_cases w : u s t = 0
    · exact l s t (fun z => e (by simp [w,z]))
    exact m s t w
  have hh (u v : Mat R A U) : hor (a • u + b • v) = a • hor u + b • hor v := by
    funext s
    exact (map_add (D R U) (a • u s) (b • v s)).trans (by rw [map_smul,map_smul]; rfl)
  have vh (u v : Mat R A U) : ver (a • u + b • v) = a • ver u + b • ver v := by
    funext s t
    exact congrFun ((map_add (D R A) (a • tr u t) (b • tr v t)).trans
      (by rw [map_smul,map_smul])) s
  induction n generalizing q x x' with
  | zero =>
    rw [Link] at h g ⊢
    obtain ⟨u,m,rfl,rfl⟩ := h
    obtain ⟨v,l,rfl,rfl⟩ := g
    exact ⟨_,add m l,hh u v,vh u v⟩
  | succ n ih =>
    rw [Link] at h g ⊢
    obtain ⟨u,m,rfl,h⟩ := h
    obtain ⟨v,l,rfl,g⟩ := g
    exact ⟨_,add m l,hh u v,by rw [vh]; exact ih h g⟩

lemma startsClosed (h : Link P p q n x y) (hn : n ≠ 0) : ver x = 0 := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Link] at h
    obtain ⟨z,_,rfl,h⟩ := h
    rw [← comm]
    cases n <;> rw [Link] at h <;> obtain ⟨w,_,e,_⟩ := h <;>
      rw [← e] <;> exact funext fun s => dd (w s)

def axis (U : Type) : E R A →ₗ[R] Mat R A U where
  toFun x s t := if t = ∅ then coord R A x s else 0
  map_add' x y := by funext s t; split <;> simp_all
  map_smul' a x := by funext s t; split <;> simp_all

omit [Fintype U] [LinearOrder U] in
lemma injectAxis : Function.Injective (axis (R := R) (A := A) U) := by
  intro x y e
  apply (coord R A).injective
  funext s
  simpa [axis] using congrFun (congrFun e s) ∅

omit [Fintype U] [LinearOrder U] in
lemma vertical (a : E R A) : ver (axis U a) = axis U (d R a) := by
  funext s t
  unfold ver hor tr
  by_cases h : t = ∅
  · simp [h,axis,dc]
  · simp [h,axis,show (fun _ : Finset A => (0:R)) = 0 from rfl]

lemma horizontal (a : E R A) : hor (axis U a) = 0 := by
  funext s
  have e : axis U a s = coord R U ((coord R A a s) • (basis R (∅ : Finset U))) := by
    funext t
    simp [axis,coord,Finsupp.single_apply,eq_comm]
  have z : basis R (∅ : Finset U) = (1 : E R U) := by
    rw [canonical,show ordered (∅ : Finset U) = [] from List.length_eq_zero_iff.mp
      (by simp [ordered]),word]
  change D R U (axis U a s) = 0
  rw [e,dc,z,map_smul,d_one,smul_zero,map_zero]

variable {K : Chains.Complex A} {N : Chains.Complex U}
def EdgeOf (P : Family A U) (K : Chains.Complex A) :=
  ∀ s, P s ∅ ↔ s ∈ K.faces

omit [Fintype U] in
lemma pack (k : EdgeOf P K) {a : E R A} (h : a ∈ C R K p) : At P p 0 (axis U a) := by
  intro s t e
  by_cases ht : t = ∅
  · subst t
    have m := (support _ _ _).mp h s (by simpa [axis] using e)
    exact ⟨m.1,rfl,(k s).mpr m.2⟩
  · exact (e (by simp [axis,ht])).elim

omit [Fintype U] in
lemma unpack (k : EdgeOf P K) (h : At P p 0 x) : ∃ a ∈ C R K p, axis U a = x := by
  obtain ⟨a,ha⟩ := (coord R A).surjective (fun s => x s ∅)
  refine ⟨a,(support _ _ _).mpr ?_,?_⟩
  · intro s e
    rw [ha] at e
    exact ⟨(h s ∅ e).1,(k s).mp (h s ∅ e).2.2⟩
  · funext s t
    by_cases ht : t = ∅
    · simp [axis,ht,ha]
    · have m : x s t = 0 := by
        by_contra g
        exact ht (Finset.card_eq_zero.mp (h s t g).2.1)
      simp [axis,ht,m]

lemma liftAxis (r : Rows R P) (c : Rows R (tr P)) (k : EdgeOf P K) (l : EdgeOf (tr P) N)
    (a : Z R K false (n+1)) :
    ∃ b : Z R N false (n+1), Link P 0 0 n (axis U a.val) (tr (axis A b.val)) := by
  obtain ⟨y,h⟩ := extend (p := 0) (n := n) r c (by simpa using pack k a.property.1)
    (horizontal a.val) (fun hn => by
      have g : diff R false (n+1) a.val = 0 := a.property.2
      have e : d R a.val = 0 := by simpa [diff,show 1 < n+1 by omega] using g
      rw [vertical,e,map_zero])
  have g := reverseLink h
  obtain ⟨b,hb,eb⟩ := unpack l (show At (tr P) (n+1) 0 (tr y) by simpa using (startAt c g).1)
  have db : diff R false (n+1) b = 0 := by
    by_cases hn : n = 0
    · simp [diff,hn]
    simp only [diff,show 1 < n+1 by omega,or_true,ite_true]
    apply injectAxis (U := A)
    rw [← vertical,eb,startsClosed g hn,map_zero]
  exact ⟨⟨b,hb,LinearMap.mem_ker.mpr db⟩,by change Link _ _ _ _ _ (tr (axis A b)); rw [eb]; exact h⟩


-- An incoming boundary lifts across the augmented row. Successive
-- subtraction in shift gives an outgoing boundary on the other edge.
lemma transfer (r : Rows R P) (c : Rows R (tr P)) (k : EdgeOf P K) (l : EdgeOf (tr P) N)
    {a : E R A} {b : E R U} (h : Link P 0 0 n (axis U a) (tr (axis A b)))
    (ha : a ∈ B R K false (n+1)) : b ∈ B R N false (n+1) := by
  obtain ⟨w,hw,e⟩ := ha
  have ew : d R w = a := by simpa [diff] using e
  obtain ⟨z,hz,g⟩ := fill r (pack k hw) (horizontal w)
  have f : hor (ver z) = axis U a := by rw [comm,g,vertical,ew]
  obtain ⟨t,ht,m⟩ := shift r c h (a := ver z) (by simpa using downV c hz) f (vv z)
  obtain ⟨u,hu,eu⟩ := unpack l (swapAt ht)
  refine ⟨u,by simpa using hu,?_⟩
  have eq : d R u = b := by
    apply injectAxis (U := A)
    rw [← vertical,eu]
    exact congrArg tr m
  simpa [diff] using eq

abbrev Related (P : Family A U) (a : Z R K false (n+1)) (b : Z R N false (n+1)) :=
  Link P 0 0 n (axis U a.val) (tr (axis A b.val))

lemma unique (r : Rows R P) (c : Rows R (tr P)) (k : EdgeOf P K) (l : EdgeOf (tr P) N)
    {a a' : Z R K false (n+1)} {b b' : Z R N false (n+1)}
    (h : Related P a b) (g : Related P a' b') (e : cls a = cls a') : cls b = cls b' := by
  apply (same b b').mpr
  apply transfer r c k l _ ((same _ _).mp e)
  rw [map_sub,map_sub]
  have z := linear h g 1 (-1)
  simp only [one_smul,neg_smul,← sub_eq_add_neg] at z
  exact z

lemma representatives (x : H R K false (n+1)) :
    ∃ a : Z R K false (n+1), cls a = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x => exact ⟨x,rfl⟩

lemma compare (r : Rows R P) (c : Rows R (tr P)) (k : EdgeOf P K) (l : EdgeOf (tr P) N)
    (n : ℕ) : Nonempty (H R K false (n+1) ≃ₗ[R] H R N false (n+1)) := by
  choose a ha using (representatives (R := R) (K := K) (n := n))
  choose b hb using fun x => liftAxis r c k l (a x)
  let f : H R K false (n+1) →ₗ[R] H R N false (n+1) :=
    { toFun := fun x => cls (b x)
      map_add' := by
        intro x y
        change cls _ = cls (b x + b y)
        apply unique r c k l (hb _) (a' := a x + a y)
        · have g := linear (hb x) (hb y) 1 1
          simp only [one_smul] at g
          unfold Related
          simp only [Submodule.coe_add,map_add]
          exact g
        · rw [ha]
          exact congrArg₂ (· + ·) (ha x).symm (ha y).symm
      map_smul' := by
        intro t x
        change cls _ = cls (t • b x)
        apply unique r c k l (hb _) (a' := t • a x)
        · have g := linear (hb x) (hb x) t 0
          simp only [zero_smul,add_zero] at g
          unfold Related
          simp only [Submodule.coe_smul_of_tower,map_smul]
          exact g
        · rw [ha]
          exact congrArg (t • ·) (ha x).symm }
  refine ⟨LinearEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y e
    have m := unique c r l k (a := b x) (a' := b y) (b := a x) (b' := a y)
      (reverseLink (hb x)) (reverseLink (hb y)) e
    rwa [ha,ha] at m
  · intro y
    obtain ⟨v,rfl⟩ := representatives y
    obtain ⟨u,g⟩ := liftAxis c r l k v
    exact ⟨cls u,unique r c k l (hb _) (reverseLink g) (ha _)⟩


def intersection (F : U → Chains.Complex A) (t : Finset U) : Chains.Complex A :=
  ⟨{s | ∀ i ∈ t, s ∈ (F i).faces},fun i _ => (F i).empty,
    fun h g i hi => (F i).down (h i hi) g⟩

def nerve (F : U → Chains.Complex A) : Chains.Complex U where
  faces := {t | t = ∅ ∨ ∃ s ∈ (intersection F t).faces, s.Nonempty}
  empty := .inl rfl
  down := by
    intro t u h sub
    rcases h with e|⟨s,m,g⟩
    · exact .inl (Finset.Subset.antisymm (by rwa [e] at sub) (Finset.empty_subset _))
    · exact .inr ⟨s,fun i hi => m i (sub hi),g⟩

/-- top.simplicial.nerve.proof. Augment the incidence table in both directions.
The diagonal elimination computes the two connecting maps directly. -/
theorem homology (R : Type) [CommRing R] (K : Chains.Complex A)
    (F : U → Chains.Complex A)
    (sub : ∀ i, (F i).faces ⊆ K.faces)
    (cover : ∀ s ∈ K.faces, s.Nonempty → ∃ i, s ∈ (F i).faces)
    (ac : ∀ t : Finset U, t.Nonempty → (∃ s ∈ (intersection F t).faces, s.Nonempty) →
      ∀ j, Subsingleton (H R (intersection F t) true j)) (n : ℕ) :
    Nonempty (H R K false (n+1) ≃ₗ[R] H R (nerve F) false (n+1)) := by
  let T : Family A U := fun s t =>
    s ∈ K.faces ∧ t ∈ (nerve F).faces ∧ s ∈ (intersection F t).faces
  have columns : Rows R (tr T) := by
    rintro t ht ⟨s,_,htN,_⟩
    have nonempty : ∃ w ∈ (intersection F t).faces, w.Nonempty :=
      Or.resolve_left htN ht.ne_empty
    refine ⟨intersection F t,fun w => ⟨fun h => h.2.2,fun e => ?_⟩,ac t ht nonempty⟩
    obtain ⟨i,hi⟩ := ht
    exact ⟨sub i (e i hi),htN,e⟩
  have rows : Rows R T := by
    rintro s hs ⟨t,hK,_,_⟩
    let J := Finset.univ.filter (fun i => s ∈ (F i).faces)
    obtain ⟨i,hi⟩ := cover s hK hs
    have apex : Arche.Lessons.Simplicial.Cone.Apex (simplex J) i :=
      fun u hu => Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) hu
    refine ⟨simplex J,fun u => ⟨?_,?_⟩,fun j =>
      (Arche.Lessons.Simplicial.Cone.contraction R apex j).1⟩
    · exact fun g l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _,g.2.2 l hl⟩
    · intro g
      have m : s ∈ (intersection F u).faces := fun l hl => (Finset.mem_filter.mp (g hl)).2
      exact ⟨hK,.inr ⟨s,m,hs⟩,m⟩
  apply compare rows columns
  · exact fun s => ⟨fun h => h.1,fun h => ⟨h,(nerve F).empty,fun i hi => by simp at hi⟩⟩
  · exact fun t => ⟨fun h => h.2.1,fun h => ⟨K.empty,h,(intersection F t).empty⟩⟩

end Arche.Lessons.Simplicial.Nerve
