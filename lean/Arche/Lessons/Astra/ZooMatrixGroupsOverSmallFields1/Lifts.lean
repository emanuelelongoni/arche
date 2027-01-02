import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Lines
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Census


namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Lifts

open Lines Subgroup Equiv Equiv.Perm
open Arche.Lessons.Astra.ZooSymmetricGroupS41
open Arche.Lessons.CertFour.PermSmall.Shared
open scoped Pointwise

abbrev Fiber (K : Subgroup S) := {H : Subgroup L // (-1:L) ∉ H ∧ H.map π = K}
noncomputable def count (K : Subgroup S) := Nat.card (Fiber K)

lemma same {x y : L} (h : π x = π y) : x = y ∨ x = -y := by
  have he : x*y⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
  rcases (kernel _).mp he with e|e
  · exact .inl (mul_inv_eq_one.mp e)
  · exact .inr (by simpa using mul_inv_eq_iff_eq_mul.mp e)

lemma noBoth {H : Subgroup L} (h : (-1:L) ∉ H) {x : L} (hx : x ∈ H) (hy : -x ∈ H) : False :=
  h (by simpa using H.mul_mem hy (H.inv_mem hx))

lemma determine {K : Subgroup S} {A H : Subgroup L} (h : (-1:L) ∉ H)
    (a : A.map π = K) (b : H.map π = K) (le : A ≤ H) : H = A := by
  apply le_antisymm _ le
  intro x hx
  have ex : π x ∈ A.map π := by rw [a,← b]; exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,eq⟩ := ex
  rcases same eq with rfl|e
  · exact hy
  · exact (noBoth h hx (e ▸ le hy : -x ∈ H)).elim

lemma conjCount (K : Subgroup S) (g : L) :
    count K = count (K.map (MulAut.conj (π g)).toMonoidHom) := by
  let c := MulAut.conj g
  let d := MulAut.conj (π g)
  let e : Subgroup L ≃ Subgroup L :=
    { toFun := fun H => H.map c.toMonoidHom
      invFun := fun H => H.map c.symm.toMonoidHom
      left_inv := by intro H; ext x; simp only [mem_map_equiv, MulEquiv.symm_symm, MulEquiv.symm_apply_apply]
      right_inv := by intro H; ext x; simp only [mem_map_equiv, MulEquiv.symm_symm, MulEquiv.apply_symm_apply] }
  refine Nat.card_congr (Equiv.subtypeEquiv e fun H => ?_)
  change _ ↔ -1 ∉ H.map c.toMonoidHom ∧ (H.map c.toMonoidHom).map π = K.map d.toMonoidHom
  have cm : c.symm (-1) = -1 := by change g⁻¹ * (-1) * (g⁻¹)⁻¹ = _; simp
  have eq : π.comp c.toMonoidHom = d.toMonoidHom.comp π := by
    apply MonoidHom.ext; intro x
    change π (g*x*g⁻¹) = π g * π x * (π g)⁻¹
    simp
  rw [mem_map_equiv,cm,map_map,eq,← map_map,(Subgroup.map_injective d.injective).eq_iff]

lemma orbit {K H : Subgroup S} (e : H ∈ Census.O K) : count H = count K := by
  obtain ⟨g,rfl⟩ := e
  obtain ⟨x,hx⟩ := onto (ConjAct.ofConjAct g)
  change count (K.map (MulAut.conj (ConjAct.ofConjAct g)).toMonoidHom) = _
  rw [← hx, ← conjCount]

abbrev s : S := c[1,2,3]
abbrev t : S := swap 2 3
abbrev gen {X : Type*} [Group X] (x y : X) := Subgroup.closure ({x,y} : Set X)
lemma first {X : Type*} [Group X] (x y : X) : x ∈ gen x y := subset_closure (by simp)
lemma second {X : Type*} [Group X] (x y : X) : y ∈ gen x y := subset_closure (by simp)

lemma normalForms {X : Type*} [Group X] (x y : X) (hx : x^3 = 1) (hy : y^2 = 1) (rel : y*x = x^2*y)
    (g : X) (hg : g ∈ gen x y) :
    g = 1 ∨ g = x ∨ g = x^2 ∨ g = y ∨ g = x*y ∨ g = x^2*y := by
  let W (a : X) := a = 1 ∨ a = x ∨ a = x^2 ∨ a = y ∨ a = x*y ∨ a = x^2*y
  have xx : x*x = x^2 := (pow_two _).symm
  have xxx : x*x^2 = 1 := (pow_succ' x 2).symm.trans hx
  have yy : y*y = 1 := (pow_two y).symm.trans hy
  have yxx : y*x^2 = x*y := by
    calc y*x^2 = (y*x)*x := by rw [pow_two,mul_assoc]
         _ = x^2*(x^2*y) := by rw [rel,mul_assoc,rel]
         _ = x*y := by rw [← mul_assoc,← pow_add,show 2+2 = 3+1 by rfl,pow_succ,hx,one_mul]
  have left (a : X) (ha : W a) : W (x*a) ∧ W (y*a) := by
    have h1 : x*(x*y) = x^2*y := by rw [← mul_assoc,xx]
    have h2 : x*(x^2*y) = y := by rw [← mul_assoc,xxx,one_mul]
    have h3 : y*(x*y) = x^2 := by rw [← mul_assoc,rel,mul_assoc,yy,mul_one]
    have h4 : y*(x^2*y) = x := by rw [← mul_assoc,yxx,mul_assoc,yy,mul_one]
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [W,h1,h2,h3,h4,xx,xxx,yy,rel,yxx]
  change W g
  induction hg using Subgroup.closure_induction_left with
  | one => exact Or.inl rfl
  | mul_left a ha b _ hb =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · exact (left b hb).1
    · exact (left b hb).2
  | inv_mul_cancel a ha b _ hb =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · rw [inv_eq_of_mul_eq_one_right xxx,pow_two,mul_assoc]
      exact (left _ (left b hb).1).1
    · rw [inv_eq_of_mul_eq_one_right yy]
      exact (left b hb).2
lemma minus : π (-1) = 1 := (kernel _).mpr (.inr rfl)
lemma neg (y : L) : π (-y) = π y := by
  calc π (-y) = π (-1*y) := by simp
       _ = _ := by rw [map_mul,minus,one_mul]

lemma good (x y : L) (hx : x^3 = 1) (hy : y^2 = 1) (rel : y*x = x^2*y)
    (px : π x = s) (py : π y = t) : (-1:L) ∉ gen x y := by
  intro h
  have ne : (-1:L) ≠ 1 := by
    intro e
    exact (by decide : (-1:Special.F) ≠ 1)
      (by simpa using congrArg (fun M : L => M.val 0 0) e)
  rcases normalForms x y hx hy rel _ h with e|e|e|e|e|e
  · exact ne e
  all_goals
    have eq := congrArg π e
    simp only [minus,map_pow,map_mul,px,py] at eq
    exact absurd eq (by decide +kernel)

lemma lifts (H : Subgroup L) (h : (-1:L) ∉ H) {x : L} (hx : x^3 = 1)
    (p : π x ∈ H.map π) : x ∈ H := by
  obtain ⟨z,hz,eq⟩ := p
  rcases same eq with rfl|e
  · exact hz
  rw [e] at hz
  have pow := H.pow_mem hz 3
  rw [show (-x)^3 = -(x^3) by rw [pow_succ _ 2,neg_sq, mul_neg,← pow_succ], hx] at pow
  exact (h (by simpa using pow)).elim

lemma two (K : Subgroup S) (A B : Subgroup L) (a : (-1:L) ∉ A) (b : (-1:L) ∉ B)
    (p : A.map π = K) (q : B.map π = K) (ne : A ≠ B)
    (all : ∀ H : Subgroup L, (-1:L) ∉ H → H.map π = K → A ≤ H ∨ B ≤ H) :
    count K = 2 := by
  let f : Bool → Fiber K := fun z => if z then ⟨A,a,p⟩ else ⟨B,b,q⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      have hh := congrArg Subtype.val e
      cases i <;> cases j <;> first | rfl | exact (ne hh).elim | exact (ne hh.symm).elim
    · rintro ⟨H,h,m⟩
      rcases all H h m with ha|hb
      · exact ⟨true,Subtype.ext (determine h p m ha).symm⟩
      · exact ⟨false,Subtype.ext (determine h q m hb).symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (by simp)

lemma stab : gen s t = Six.stab 0 := by
  apply le_antisymm
  · rw [gen,Subgroup.closure_le]
    rintro g (rfl|e)
    · exact (by decide : s 0 = 0)
    · rw [Set.mem_singleton_iff] at e
      exact e.symm ▸ (show t ∈ Six.stab 0 from (by decide : t 0 = 0))
  intro g hg
  have e := (show ∀ z : S, z 0 = 0 → ∃ i : Fin 3, ∃ j : Fin 2, z = s^i.val*t^j.val
    by decide +kernel) g hg
  obtain ⟨i,j,rfl⟩ := e
  exact mul_mem (pow_mem (first _ _) _) (pow_mem (second _ _) _)



lemma single (K : Subgroup S) (A : Subgroup L) (a : (-1:L) ∉ A) (p : A.map π = K)
    (all : ∀ H : Subgroup L, (-1:L) ∉ H → H.map π = K → A ≤ H) : count K = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun ⟨H,h,m⟩ ⟨J,j,n⟩ => Subtype.ext
    ((determine h p m (all H h m)).trans (determine j p n (all J j n)).symm)⟩,⟨⟨A,a,p⟩⟩⟩

lemma casesLift (x y : L) (hx : x^3 = 1) (hy : y^2 = 1) (rel : y*x = x^2*y)
    (px : π x = s) (py : π y = t) :
    count ⊥ = 1 ∧ count (zpowers t) = 2 ∧ count (zpowers s) = 1 ∧ count (Six.stab 0) = 2 := by
  have a := good x y hx hy rel px py
  have b := good x (-y) hx (by rwa [neg_sq]) (by rw [neg_mul,rel,mul_neg]) px ((neg y).trans py)
  have ant : ∀ H : Subgroup L, t ∈ H.map π → y ∈ H ∨ -y ∈ H := by
    rintro H ⟨z,hz,e⟩
    rcases same (e.trans py.symm) with rfl|e'
    · exact .inl hz
    · exact .inr (e' ▸ hz)
  have lift (H : Subgroup L) (h : (-1:L) ∉ H) (hs : s ∈ H.map π) : x ∈ H :=
    lifts H h hx (by rwa [px])
  have aa : (-1:L) ∉ zpowers y := fun h => a (zpowers_le.mpr (second x y) h)
  have bb : (-1:L) ∉ zpowers (-y) := fun h => b (zpowers_le.mpr (second x (-y)) h)
  refine ⟨single ⊥ ⊥ (fun h => a ((bot_le : (⊥ : Subgroup L) ≤ gen x y) h)) (by simp) (fun _ _ _ => bot_le),?_,?_,?_⟩
  · apply two _ _ _ aa bb (by rw [MonoidHom.map_zpowers,py]) (by rw [MonoidHom.map_zpowers,neg,py])
    · intro e
      exact noBoth aa (mem_zpowers _) (by rw [e]; exact mem_zpowers _)
    · intro H _ m
      simp only [zpowers_le]
      exact ant _ (by rw [m]; exact mem_zpowers _)
  · apply single _ (zpowers x) (fun h => a (zpowers_le.mpr (first x y) h))
      (by rw [MonoidHom.map_zpowers,px])
    intro H h m
    exact zpowers_le.mpr (lift H h (by rw [m];exact mem_zpowers _))
  · rw [← stab]
    apply two _ _ _ a b (by simp [gen,MonoidHom.map_closure,px,py]) (by simp [gen,MonoidHom.map_closure,px,neg,py])
    · intro e
      exact noBoth a (second x y) (by rw [e];exact second _ _)
    · intro H h m
      have u := lift H h (by rw [m]; exact first _ _)
      rcases ant H (by rw [m];exact second _ _) with v|v
      · exact .inl (by rw [gen,Subgroup.closure_le];exact Set.insert_subset u (Set.singleton_subset_iff.mpr v))
      · exact .inr (by rw [gen,Subgroup.closure_le];exact Set.insert_subset u (Set.singleton_subset_iff.mpr v))


lemma zero (avoid : ∀ H : Subgroup L, (-1:L) ∉ H → Disjoint (H.map π) V)
    (K : Subgroup S) (z : S) (hz : z ∈ K) (hv : z ∈ V) (ne : z ≠ 1) : count K = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun ⟨H,h,m⟩ => ne (Subgroup.disjoint_def.mp (avoid H h) (by rwa [m]) hv)⟩

theorem fibers (avoid : ∀ H : Subgroup L, (-1:L) ∉ H → Disjoint (H.map π) V)
    (x y : L) (hx : x^3 = 1) (hy : y^2 = 1) (rel : y*x = x^2*y)
    (px : π x = s) (py : π y = t) :
    ∀ (i : Fin 11) (K : Subgroup S), K ∈ Census.O (Census.rep i) →
    Nat.card {H : Subgroup L // (-1:L) ∉ H ∧ H.map π = K} =
    (![1,2,0,1,0,0,0,2,0,0,0] : Fin 11 → ℕ) i := by
  obtain ⟨c0,c1,c3,c7⟩ := casesLift x y hx hy rel px py
  have v : d1 ∈ V := mem_V.mpr (.inr (.inl rfl))
  have ne : d1 ≠ 1 := by decide
  intro i K e
  change count K = _
  rw [orbit e]
  fin_cases i
  · exact c0
  · exact (orbit (Census.orb_gen (x := Census.t) (y := t) (by decide +kernel))).symm.trans c1
  · exact zero avoid (zpowers d1) d1 (mem_zpowers _) v ne
  · exact (orbit (Census.orb_gen (x := Census.a) (y := s) (by decide +kernel))).symm.trans c3
  · exact zero avoid (zpowers Census.b) d2 (by
      rw [show d2 = Census.b ^ 2 by decide +kernel]
      exact pow_mem (mem_zpowers _) _) (mem_V.mpr (.inr (.inr (.inl rfl)))) (by decide)
  · exact zero avoid V d1 v v ne
  · exact zero avoid (Census.C Census.t) d1 ((Census.cmem _ _).mpr (by decide)) v ne
  · have he : Six.stab 0 ∈ Census.O (Six.stab 3) := by
      rw [Census.six_range];exact ⟨0,rfl⟩
    exact (orbit he).symm.trans c7
  · exact zero avoid (MulAction.stabilizer S p1) d1 (by decide +kernel) v ne
  · exact zero avoid (A 4) d1 (V_le v) v ne
  · exact zero avoid ⊤ d1 (mem_top _) v ne

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Lifts
