import Arche.Lessons.EllipticCurves.Shared
import Arche.Lessons.EllipticCurves.Mordell

/-! The rank of `y² = x³ + ax + b` with three rational roots, and the group modulo doubles. -/
namespace Arche.Lessons.EllipticCurves.Rank
open WeierstrassCurve Affine DirectSum

/-- The doubles `2G` of an abelian group. -/
abbrev Dbl (G : Type*) [AddCommGroup G] : AddSubgroup G := (nsmulAddMonoidHom (α := G) 2).range

section groups
variable {G : Type*} [AddCommGroup G]

lemma dbl_index_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    (Dbl G).index = (Dbl H).index := by
  rw [← AddSubgroup.index_map_equiv (Dbl G) e]
  congr 1
  exact AddEquiv.map_range_nsmulAddMonoidHom e 2

/-- `ℤ^r` has `2^r` classes modulo its doubles. -/
lemma dbl_free (r : ℕ) : (Dbl (Fin r → ℤ)).index = 2^r := by
  rw [AddSubgroup.index_range_nsmul, Module.finrank_fin_fun]

/-- The doubles of a product are counted factor by factor. -/
lemma dbl_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    (Dbl (A × B)).index = (Dbl A).index * (Dbl B).index := by
  rw [← AddSubgroup.index_prod]
  congr 1
  ext ⟨a,b⟩
  constructor
  · rintro ⟨⟨c,d⟩,h⟩
    exact ⟨⟨c,congrArg Prod.fst h⟩,⟨d,congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨c,h⟩,⟨d,k⟩⟩
    exact ⟨(c,d),Prod.ext h k⟩

/-- Step 1, existence: the finite factor of the structure theorem is the torsion group. -/
lemma splitting [AddGroup.FG G] :
    Finite (AddCommGroup.torsion G) ∧
      ∃ r : ℕ, Nonempty (G ≃+ AddCommGroup.torsion G × (Fin r → ℤ)) := by
  obtain ⟨r,ι,_,p,hp,k,⟨i⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have : ∀ j, NeZero (p j ^ k j) := fun j => ⟨pow_ne_zero _ (hp j).ne_zero⟩
  have : Finite (⨁ j, ZMod (p j ^ k j)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let F := ⨁ j, ZMod (p j ^ k j)
  -- the elements of finite order are those of `F × {0}`
  have fin (x : G) : IsOfFinAddOrder x ↔ (i x).1 = 0 := by
    rw [← Function.Injective.isOfFinAddOrder_iff (f := i.toAddMonoidHom) i.injective]
    constructor
    · intro h
      obtain ⟨n,n0,hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
      have := congrArg Prod.fst hn
      exact (smul_eq_zero.mp this).resolve_left n0.ne'
    · intro h
      obtain ⟨n,n0,hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite (i x).2)
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,n0,Prod.ext (by simp [h]) hn⟩
  let t : AddCommGroup.torsion G ≃+ F :=
    { toFun := fun x => (i x).2
      invFun := fun y => ⟨i.symm (0,y), (fin _).mpr (by simp)⟩
      left_inv := fun x => Subtype.ext (by
        change i.symm (0,(i x).2) = x
        rw [← (fin x).mp x.2]; simp)
      right_inv := fun y => by simp
      map_add' := fun x y => by simp }
  refine ⟨Finite.of_equiv _ t.symm.toEquiv,r,⟨?_⟩⟩
  exact i.trans (AddEquiv.prodComm.trans
    (t.symm.prodCongr (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv))

/-- Step 1, uniqueness: `G/T ≅ ℤ^r` has `2^r` classes modulo its doubles. -/
lemma quotient_free {r : ℕ} (i : G ≃+ AddCommGroup.torsion G × (Fin r → ℤ)) :
    (Dbl (G ⧸ AddCommGroup.torsion G)).index = 2^r := by
  let q : G →+ (Fin r → ℤ) := (AddMonoidHom.snd _ _).comp i.toAddMonoidHom
  have sur : Function.Surjective q := fun v => ⟨i.symm (0,v), by simp [q]⟩
  have ker : q.ker = AddCommGroup.torsion G := by
    ext x
    change (i x).2 = 0 ↔ IsOfFinAddOrder x
    rw [← Function.Injective.isOfFinAddOrder_iff (f := i.toAddMonoidHom) i.injective]
    constructor
    · intro h
      obtain ⟨n,n0,hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (i x).1.2
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨n,n0,Prod.ext (Subtype.ext hn) (by simp [h])⟩
    · intro h
      obtain ⟨n,n0,hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
      exact (smul_eq_zero.mp (congrArg Prod.snd hn)).resolve_left n0.ne'
  rw [dbl_index_equiv ((QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective q sur)), dbl_free]

/-- Step 2: in a finite group the number of classes modulo doubles is the number of
solutions of `2t=0`. -/
lemma dbl_finite (T : Type*) [AddCommGroup T] [Finite T] :
    (Dbl T).index = Nat.card {t : T // t+t=0} := by
  have a := (nsmulAddMonoidHom (α := T) 2).ker.card_mul_index
  have b := (Dbl T).card_mul_index
  rw [AddSubgroup.index_ker] at a
  have pos : Nat.card (Dbl T) ≠ 0 := Nat.card_pos.ne'
  have c : (Dbl T).index = Nat.card (nsmulAddMonoidHom (α := T) 2).ker := by
    apply mul_left_cancel₀ pos
    rw [b, ← a, mul_comm]
  rw [c]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun t => by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul])

/-- Step 3: a finitely generated group `Q` with `2Q=Q` is finite of odd order, since no cyclic
factor is infinite or of even order. -/
lemma odd_of_divisible (Q : Type*) [AddCommGroup Q] [AddGroup.FG Q]
    (h : ∀ x : Q, ∃ y, x = 2 • y) : Finite Q ∧ Odd (Nat.card Q) := by
  classical
  obtain ⟨n,ι,_,p,hp,k,⟨i⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod Q
  have : ∀ j, NeZero (p j ^ k j) := fun j => ⟨pow_ne_zero _ (hp j).ne_zero⟩
  -- doubling is onto on every quotient, in particular on every cyclic factor
  have factor {C : Type} [AddCommGroup C] (u : Q →+ C) (su : Function.Surjective u) (c : C) :
      ∃ d, c = 2 • d := by
    obtain ⟨x,rfl⟩ := su c
    obtain ⟨y,rfl⟩ := h x
    exact ⟨u y, map_nsmul u 2 y⟩
  have n0 : n = 0 := by
    by_contra ne
    let j : Fin n := ⟨0,Nat.pos_of_ne_zero ne⟩
    let coord : (Fin n →₀ ℤ) →+ ℤ :=
      { toFun := fun v => v j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    obtain ⟨d,hd⟩ := factor ((coord.comp (AddMonoidHom.fst _ _)).comp i.toAddMonoidHom)
      (fun c => ⟨i.symm (Finsupp.single j c,0), by
        change (i (i.symm (Finsupp.single j c,0))).1 j = c
        rw [i.apply_symm_apply]
        exact Finsupp.single_eq_same⟩) (1:ℤ)
    simp at hd
    omega
  have odd (j : ι) : Odd (p j ^ k j) := by
    by_contra ev
    have two : 2 ∣ p j ^ k j := (Nat.not_odd_iff_even.mp ev).two_dvd
    have onto : Function.Surjective ((ZMod.castHom two (ZMod 2)).toAddMonoidHom) :=
      ZMod.castHom_surjective two
    obtain ⟨d,hd⟩ := factor (((ZMod.castHom two (ZMod 2)).toAddMonoidHom.comp
      ((DFinsupp.evalAddMonoidHom j).comp (AddMonoidHom.snd _ _))).comp i.toAddMonoidHom)
      (fun c => by
        obtain ⟨z,hz⟩ := onto c
        exact ⟨i.symm (0,DirectSum.of (fun j => ZMod (p j ^ k j)) j z), by
          change (ZMod.castHom two (ZMod 2)) ((i (i.symm (0,_))).2 j) = c
          rw [i.apply_symm_apply]
          rw [show (DirectSum.of (fun j => ZMod (p j ^ k j)) j z) j = z from
            DirectSum.of_eq_same (β := fun j => ZMod (p j ^ k j)) j z]
          exact hz⟩) (1 : ZMod 2)
    revert hd; revert d; decide
  subst n0
  have : Finite (⨁ j, ZMod (p j ^ k j)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  refine ⟨Finite.of_equiv _ i.symm.toEquiv, ?_⟩
  have e : (⨁ j, ZMod (p j ^ k j)) ≃ ∀ j, ZMod (p j ^ k j) := DFinsupp.equivFunOnFintype
  rw [Nat.card_congr i.toEquiv, Nat.card_prod, Nat.card_unique, one_mul, Nat.card_congr e,
    Nat.card_pi]
  simp only [Nat.card_zmod]
  exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun j _ => odd j

/-- Part (c) for any finitely generated group. -/
lemma odd_index [AddGroup.FG G] (H : AddSubgroup G)
    (h : ∀ x : G, ∃ y ∈ H, ∃ z, x = y + 2 • z) : H.index ≠ 0 ∧ Odd H.index := by
  have : AddGroup.FG (G ⧸ H) := inferInstance
  obtain ⟨fin,odd⟩ := odd_of_divisible (G ⧸ H) fun x => by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y,hy,z,rfl⟩ := h x
    refine ⟨(z : G ⧸ H), ?_⟩
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff y).mpr hy, zero_add]
    rfl
  exact ⟨Nat.card_pos.ne', odd⟩
end groups

/-- The points with `2P=O` are `O` and the three points `(e,0)`. -/
lemma four {W : Affine ℚ} {e f g : ℚ} (hW : W = Descent.E e f g) (s : Shared.Split e f g) :
    Nat.card {P : W.Point // P+P=0} = 4 := by
  subst hW
  have ns {x : ℚ} (h : x = e ∨ x = f ∨ x = g) : (Descent.E e f g).Nonsingular x 0 := by
    have := Shared.elliptic rfl s
    refine (equation_iff_nonsingular).mp ((Shared.eqn s.1).mpr ?_)
    rcases h with rfl|rfl|rfl <;> ring
  have eq : {P : (Descent.E e f g).Point | P+P=0} =
      {0, .some e 0 (ns (.inl rfl)), .some f 0 (ns (.inr (.inl rfl))),
        .some g 0 (ns (.inr (.inr rfl)))} := by
    ext P
    cases P with
    | zero => simp [← Point.zero_def]
    | some x y h =>
      have k := TwoTorsion.self (a := e*f+e*g+f*g) (b := -e*f*g) (two_ne_zero) h
      refine Iff.trans k ?_
      simp only [Set.mem_insert_iff, Point.some_ne_zero, false_or, Set.mem_singleton_iff,
        Point.some.injEq]
      constructor
      · rintro rfl
        have := (Shared.eqn s.1).mp h.1
        have z : (x-e)*(x-f)*(x-g)=0 := by rw [← this]; ring
        simpa [sub_eq_zero, or_assoc] using z
      · rintro (h|h|h) <;> exact h.2
  change Nat.card {P : (Descent.E e f g).Point | P+P=0} = 4
  rw [eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_pair] <;> simp [s.2.1, s.2.2.1, s.2.2.2]

/-- The four conclusions of `nt.elliptic.rank` for the curve `W`. -/
def Conclusion (W : Affine ℚ) : Prop :=
  Finite (AddCommGroup.torsion W.Point) ∧
  (∃! r : ℕ, Nonempty (W.Point ≃+ AddCommGroup.torsion W.Point × (Fin r → ℤ))) ∧
  (∀ r : ℕ, Nonempty (W.Point ≃+ AddCommGroup.torsion W.Point × (Fin r → ℤ)) →
    Nat.card (W.Point ⧸ Dbl W.Point) = 4*2^r) ∧
  ∀ H : AddSubgroup W.Point, (∀ P, ∃ h ∈ H, ∃ Q, P = h + 2 • Q) → H.index ≠ 0 ∧ Odd H.index

lemma ofRoots {W : Affine ℚ} {e f g : ℤ} (hW : W = Descent.E e f g)
    (s : Shared.Split (e:ℚ) f g) : Conclusion W := by
  have : AddGroup.FG W.Point := Shared.mordell hW s
  obtain ⟨fin,r,hr⟩ := splitting (G := W.Point)
  refine ⟨fin,⟨r,hr,?_⟩,?_,odd_index⟩
  · rintro r' ⟨i⟩
    obtain ⟨j⟩ := hr
    exact Nat.pow_right_injective le_rfl ((quotient_free i).symm.trans (quotient_free j))
  · rintro r ⟨i⟩
    change (Dbl W.Point).index = _
    rw [dbl_index_equiv i, dbl_prod, dbl_free, dbl_finite, ← four hW s]
    congr 1
    -- a point with `2P=O` has finite order
    exact Nat.card_congr
      { toFun := fun t => ⟨t.1.1, congrArg Subtype.val t.2⟩
        invFun := fun P => ⟨⟨P.1, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨2,two_pos,by rw [two_nsmul]; exact P.2⟩⟩, Subtype.ext P.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- nt.elliptic.rank.proof. The curve is `y² = x³ + ax + b` with integers `a`, `b` and three
different rational roots `x`, `y`, `z` of the cubic. -/
theorem rank (a b : ℤ) (roots : ∃ x y z : ℚ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x^3+a*x+b=0 ∧ y^3+a*y+b=0 ∧ z^3+a*z+b=0) :
    Conclusion (TwoTorsion.E (a:ℚ) b) := by
  obtain ⟨x,y,z,xy,xz,yz,hx,hy,hz⟩ := roots
  obtain ⟨e,f,g,rfl,rfl,rfl,sum,fac⟩ := Mordell.splitModel hx hy hz xy xz yz
  refine ofRoots (e:=e) (f:=f) (g:=g) ?_ ⟨by exact_mod_cast sum,xy,xz,yz⟩
  have h0 := fac 0
  have h1 := fac 1
  have hb : (b:ℚ) = -e*f*g := by linear_combination h0
  have ha : (a:ℚ) = e*f+e*g+f*g := by
    have : (e:ℚ)+f+g=0 := by exact_mod_cast sum
    linear_combination h1 - h0 - this
  unfold TwoTorsion.E Descent.E
  rw [ha, hb]

end Arche.Lessons.EllipticCurves.Rank
