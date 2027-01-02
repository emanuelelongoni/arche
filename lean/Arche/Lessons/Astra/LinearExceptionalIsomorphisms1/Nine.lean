import Arche.Lessons.Astra.PermutationsAlternatingGroup1.Smaller
import Arche.Lessons.CertFour.LinIwasawa.SmallFields
namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Nine
open Equiv Matrix Arche.Lessons.Astra.PermutationsAlternatingGroup1.Smaller
open Arche.Lessons.CertFour.LinIwasawa Line Transitivity SmallFields
open scoped MatrixGroups
noncomputable section

abbrev S := Fin 6
abbrev Label := Option (ZMod 3 × ZMod 3)

/-- A choice of one side, with 0 through 5 denoting the letters 1 through 6. -/
def side : Label → S → Bool
  | none, j => decide (j.val < 3)
  | some (a,b), j => decide (j.val = a.val ∨ (3 ≤ j.val ∧ j.val ≠ b.val + 3))

def pair (v : S → Bool) (j k : S) := v j == v k

def balanced (v : S → Bool) := ∑ j, (v j).toNat = 3

set_option maxHeartbeats 1200000 in
lemma parts (z : Label) : balanced (side z) := by
  unfold balanced
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  revert z
  decide

set_option maxHeartbeats 1600000 in
lemma labels (v : S → Bool) (h : balanced v) :
    ∃ z : Label, ∀ j k, pair v j k = pair (side z) j k := by
  have tab : ∀ a b c d e f : Bool,
      a.toNat + (b.toNat + (c.toNat + (d.toNat + (e.toNat + (f.toNat + 0))))) = 3 →
      ∃ z : Label, ∀ j : S, pair ![a,b,c,d,e,f] 0 j = pair (side z) 0 j := by decide
  unfold balanced at h
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at h
  obtain ⟨z,hz⟩ := tab (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) h
  have ve : ![v 0,v 1,v 2,v 3,v 4,v 5] = v := by ext j; fin_cases j <;> rfl
  rw [ve] at hz
  have aux : ∀ a b c d e f : Bool, (a == b) = (d == e) → (a == c) = (d == f) →
      (b == c) = (e == f) := by decide
  exact ⟨z,fun j k => aux _ _ _ _ _ _ (hz j) (hz k)⟩

lemma unique (z w : Label) (h : ∀ j k, pair (side z) j k = pair (side w) j k) : z = w := by
  have tab : ∀ z w : Label, (∀ j, pair (side z) 0 j = pair (side w) 0 j) → z = w := by decide
  exact tab _ _ (h 0)

lemma moved (g : Perm S) (z : Label) :
    ∃ w : Label, ∀ j k, pair (side w) (g j) (g k) = pair (side z) j k := by
  have bal : balanced (side z ∘ g.symm) := (g.symm.sum_comp
    (fun j => (side z j).toNat)).trans (parts z)
  obtain ⟨w, hw⟩ := labels _ bal
  refine ⟨w, fun j k => ?_⟩
  simpa [pair] using (hw (g j) (g k)).symm

def send (g : Perm S) (z : Label) := (moved g z).choose

lemma sends (g : Perm S) (z : Label) (j k : S) :
    pair (side (send g z)) (g j) (g k) = pair (side z) j k :=
  (moved g z).choose_spec j k

lemma send_one (z : Label) : send 1 z = z := unique _ _ (sends 1 z)

lemma send_mul (g h : Perm S) (z : Label) : send (g*h) z = send g (send h z) := by
  apply unique
  intro j k
  obtain ⟨j,rfl⟩ := (g*h).surjective j
  obtain ⟨k,rfl⟩ := (g*h).surjective k
  rw [sends, Perm.mul_apply, Perm.mul_apply, sends, sends]

def act : Perm S →* Perm Label where
  toFun g := {
    toFun := send g
    invFun := send g⁻¹
    left_inv := fun z => by rw [← send_mul, inv_mul_cancel, send_one]
    right_inv := fun z => by rw [← send_mul, mul_inv_cancel, send_one] }
  map_one' := Perm.ext send_one
  map_mul' g h := Perm.ext (send_mul g h)

lemma triple (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ z : Label, ∀ j, pair (side z) a j = true ↔ j = a ∨ j = b ∨ j = c := by
  let t : Finset S := {a,b,c}
  let v : S → Bool := fun i => decide (i ∈ t)
  have bal : balanced v := by
    unfold balanced
    have eq (i : S) : (v i).toNat = if i ∈ t then 1 else 0 := by by_cases h : i ∈ t <;> simp [h,v]
    simp_rw [eq]
    rw [← Finset.sum_filter]
    rw [show Finset.univ.filter (fun i => i ∈ t) = t by ext j; simp]
    simp [t,ab,ac,bc]
  obtain ⟨z,hz⟩ := labels _ bal
  exact ⟨z, fun j => by rw [← hz]; simp [pair,v,t]⟩

lemma faithful : Function.Injective act := by
  apply (injective_iff_map_eq_one act).2
  intro g hg
  have fixed (z : Label) (j k : S) : pair (side z) (g j) (g k) = pair (side z) j k := by
    have hz : send g z = z := DFunLike.congr_fun hg z
    simpa only [hz] using sends g z j k
  apply Perm.ext
  intro a
  by_contra ne
  let b := g a
  have ab : a ≠ b := Ne.symm ne
  have keep (c : S) (ac : a ≠ c) (bc : b ≠ c) (j : S) (hj : j = b ∨ j = c) :
      g j = a ∨ g j = c := by
    obtain ⟨z,hz⟩ := triple a b c ab ac bc
    have eq : side z a = side z (g a) := beq_iff_eq.mp ((hz b).2 (by simp))
    have e := fixed z a j
    change (side z (g a) == side z (g j)) = _ at e
    rw [← eq] at e
    have mem := (hz (g j)).1 (e.trans ((hz j).2 (.inr hj)))
    have aj : a ≠ j := by grind
    have jb : g j ≠ b := g.injective.ne aj.symm
    grind
  have exists_two : ∀ a b : S, ∃ c d : S, a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide
  obtain ⟨c,d,ac,bc,ad,bd,cd⟩ := exists_two a b
  have ba : g b = a := by
    have := keep c ac bc b (.inl rfl)
    have := keep d ad bd b (.inl rfl)
    grind
  have other (j : S) (aj : a ≠ j) (bj : b ≠ j) : g j = j :=
    (keep j aj bj j (.inr rfl)).resolve_left (ba ▸ g.injective.ne bj.symm)
  obtain ⟨z,hz⟩ := triple a c d ac ad cd
  have h := fixed z c a
  rw [other c ac bc,show g a = b from rfl] at h
  have ca : side z a = side z c := beq_iff_eq.mp ((hz c).2 (by simp))
  unfold pair at h
  rw [← ca, beq_self_eq_true] at h
  exact (hz b).1 h |>.elim ab.symm (fun h => h.elim bc bd)

def first : Perm S := C 0 1 2
def second : Perm S := C 3 4 5
def third : Perm S := C 0 1 3

def up : Label → Label := Option.map (fun (a,b) => (a+1,b))
def across : Label → Label := Option.map (fun (a,b) => (a,b+1))

def turn : Label → Label
  | none => some (0,0)
  | some (a,b) => ![![some (1,0),some (2,2),some (2,1)],
                       ![none,some (0,1),some (0,2)],
                       ![some (2,0),some (1,2),some (1,1)]] a b

lemma table (g : Perm S) (f : Label → Label)
    (h : ∀ z j, pair (side (f z)) (g 0) (g j) = pair (side z) 0 j) (z : Label) :
    act g z = f z := by
  apply unique
  intro j k
  obtain ⟨j,rfl⟩ := g.surjective j
  obtain ⟨k,rfl⟩ := g.surjective k
  change pair (side (send g z)) _ _ = _
  rw [sends]
  have aux : ∀ a b c d e f : Bool, (a == b) = (d == e) → (a == c) = (d == f) →
      (b == c) = (e == f) := by decide
  exact (aux _ _ _ _ _ _ (h z j) (h z k)).symm

lemma tables : (∀ z, act first z = up z) ∧ (∀ z, act second z = across z) ∧
    (∀ z, act third z = turn z) :=
  ⟨table first up (by decide), table second across (by decide), table third turn (by decide)⟩

variable {F : Type*} [Field F] [Finite F]

lemma char_three (h : Nat.card F = 9) : CharP F 3 := by
  let := Fintype.ofFinite F
  obtain ⟨m, hp, hm⟩ := FiniteField.card F (ringChar F)
  have div : ringChar F ∣ 3^2 := by
    rw [← show Nat.card F = 3^2 from h, Nat.card_eq_fintype_card, hm]
    exact dvd_pow_self _ m.ne_zero
  have e := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow div)
  rw [← e]
  infer_instance

lemma root (h : Nat.card F = 9) : ∃ i : F, i ^ 2 = -1 := by
  let := Fintype.ofFinite F
  obtain ⟨x,hx⟩ := (FiniteField.isSquare_neg_one_iff (F := F)).2
    (by rw [← Nat.card_eq_fintype_card, h]; decide)
  exact ⟨x, (sq x).trans hx.symm⟩

variable [CharP F 3]
abbrev cast3 (F : Type*) [Field F] [CharP F 3] : ZMod 3 →+* F := ZMod.castHom (m := 3) dvd_rfl F

def coord (i : F) (a b : ZMod 3) := cast3 F a + cast3 F b * i

def point (i : F) : Label → OnePoint F
  | none => OnePoint.infty
  | some (a,b) => (coord i a b : F)

omit [Finite F] in
lemma coord_inj (i : F) (hi : i^2 = -1) (a b c d : ZMod 3)
    (e : coord i a b = coord i c d) : a = c ∧ b = d := by
  have zero : cast3 F ((a-c)^2 + (b-d)^2) = cast3 F 0 := by
    simp only [map_add,map_pow,map_sub,map_zero]
    unfold coord at e
    linear_combination (cast3 F a - cast3 F c - (cast3 F b - cast3 F d)*i)*e +
      (cast3 F b - cast3 F d)^2*hi
  have test : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by decide
  simpa only [sub_eq_zero] using test (a-c) (b-d) (ZMod.castHom_injective F zero)

lemma count : Nat.card Label = 10 := by
  simp [Label, Nat.card_eq_fintype_card, ZMod.card]

variable [DecidableEq F]

def label (h : Nat.card F = 9) (i : F) (hi : i^2 = -1) : Label ≃ OnePoint F :=
  letI : Finite (OnePoint F) := inferInstanceAs (Finite (Option F))
  Equiv.ofBijective (point i) ((Nat.bijective_iff_injective_and_card _).2 ⟨by
    rintro (_|⟨a,b⟩) (_|⟨c,d⟩) he
    · rfl
    · exact (OnePoint.infty_ne_coe _ he).elim
    · exact (OnePoint.infty_ne_coe _ he.symm).elim
    · obtain ⟨eq1,eq2⟩ := coord_inj i hi a b c d (OnePoint.coe_injective he)
      exact congrArg some (Prod.ext eq1 eq2), by rw [count,card_line,h]⟩)


/-- The determinant-one matrix acting by 1/(1-z). -/
def mu (F : Type*) [Field F] : PGL(2,F) :=
  ProjGenLinGroup.mk (mat 0 1 (-1) 1 (by simp))

omit [Finite F] [CharP F 3] [DecidableEq F] in
lemma mu_mem : mu F ∈ H F := by
  refine ⟨⟨!![0,1;-1,1], by simp⟩, ?_⟩
  change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

omit [Finite F] [CharP F 3] in
lemma mu_finite (z : F) :
    mu F • (z : OnePoint F) =
      if 1-z = 0 then OnePoint.infty else ((1/(1-z) : F) : OnePoint F) := by
  rw [mu, mk_smul, OnePoint.smul_some_eq_ite]
  change (if (-1 : F) * z + 1 = 0 then OnePoint.infty else
    (((0 * z + 1) / (-1 * z + 1) : F) : OnePoint F)) = _
  simp [sub_eq_add_neg,add_comm]

omit [Finite F] [CharP F 3] in
lemma mu_infty : mu F • (OnePoint.infty : OnePoint F) = ((0:F) : OnePoint F) := by
  rw [mu, mk_smul, OnePoint.smul_infty_eq_ite]
  change (if (-1:F) = 0 then OnePoint.infty else ((0 / (-1) : F) : OnePoint F)) = _
  simp


omit [Finite F] in
lemma coordinates (i : F) (hi : i^2 = -1) (z : Label) :
    aff 1 (1:F) • point i z = point i (up z) ∧
    aff 1 i • point i z = point i (across z) ∧
    mu F • point i z = point i (turn z) := by
  rcases z with _ | ⟨a,b⟩
  · exact ⟨aff_infty _ _, aff_infty _ _, by
      rw [point,mu_infty]
      change _ = ((coord i 0 0 : F) : OnePoint F)
      simp [coord]⟩
  refine ⟨?_,?_,?_⟩
  · change aff 1 (1:F) • ((coord i a b : F) : OnePoint F) =
      ((coord i (a+1) b : F) : OnePoint F)
    rw [aff_coe]
    simp [coord,add_right_comm]
  · change aff 1 i • ((coord i a b : F) : OnePoint F) =
      ((coord i a (b+1) : F) : OnePoint F)
    rw [aff_coe]
    simp [coord,add_mul,add_assoc]
  · rw [point,mu_finite]
    cases e : turn (some (a,b)) with
    | none =>
      have tb : ∀ a b : ZMod 3, turn (some (a,b)) = none → a = 1 ∧ b = 0 := by decide
      obtain ⟨rfl,rfl⟩ := tb a b e
      change (if 1-coord i 1 0 = 0 then _ else _) = _
      simp [coord,point]
    | some x =>
      obtain ⟨c,d⟩ := x
      have tb : ∀ a b c d : ZMod 3, turn (some (a,b)) = some (c,d) →
          (1-a)*c + b*d = 1 ∧ (1-a)*d - b*c = 0 := by decide
      obtain ⟨r,s⟩ := tb a b c d e
      have re := congrArg (cast3 F) r
      have im := congrArg (cast3 F) s
      simp only [map_add,map_sub,map_mul,map_zero,map_one] at re im
      have prod : coord i c d * (1 - coord i a b) = 1 := by
        unfold coord
        linear_combination re + i*im - (cast3 F b * cast3 F d)*hi
      rw [ite_eq_right (right_ne_zero_of_mul_eq_one prod)]
      exact congrArg OnePoint.some ((div_eq_iff (right_ne_zero_of_mul_eq_one prod)).2 prod.symm)

lemma generate {U : Subgroup (Perm S)} (a : first ∈ U) (b : second ∈ U) (c : third ∈ U) :
    alternatingGroup S ≤ U := by
  apply anchored (a := 0) (b := 1) (by decide)
  intro i h0 h1
  have d : C (0:S) 1 4 ∈ U := relabel b c
  have e : C (0:S) 1 5 ∈ U := relabel b d
  fin_cases i
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · exact a
  · exact c
  · exact d
  · exact e


def a : alternatingGroup S := ⟨first, by
  simp [first,C]⟩
def b : alternatingGroup S := ⟨second, by
  simp [second,C]⟩
def c : alternatingGroup S := ⟨third, by
  simp [third,C]⟩

lemma card_a : Nat.card (alternatingGroup S) = 360 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  decide

def rho (F : Type*) [Field F] [DecidableEq F] : PSL(2,F) →* Perm (OnePoint F) :=
  (moeb F).comp ProjectiveSpecialLinearGroup.toPGL

omit [CharP F 3] in
lemma rho_inj : Function.Injective (rho F) :=
  by
    let := Fintype.ofFinite F
    exact moeb_injective.comp ProjectiveSpecialLinearGroup.toPGL_injective

omit [CharP F 3] [Finite F] in
lemma in_image {g : PGL(2,F)} (hg : g ∈ H F) : moeb F g ∈ (rho F).range := by
  obtain ⟨m,rfl⟩ := hg
  exact ⟨QuotientGroup.mk m, rfl⟩

omit [CharP F 3] in
lemma card_p (h : Nat.card F = 9) : Nat.card PSL(2,F) = 360 := by
  let := Fintype.ofFinite F
  obtain ⟨e⟩ := psl_equiv (F := F)
  rw [Nat.card_congr e.toEquiv]
  have o := card_H_odd (F := F) (by rw [h]; decide)
  rw [h] at o
  omega

def action (e : Label ≃ OnePoint F) : Perm S →* Perm (OnePoint F) :=
  e.permCongrHom.toMonoidHom.comp act

omit [Field F] [Finite F] [CharP F 3] [DecidableEq F] in
lemma action_label (e : Label ≃ OnePoint F) (g : Perm S) (z : Label) :
    action e g (e z) = e (act g z) := by
  change e (act g (e.symm (e z))) = _
  rw [Equiv.symm_apply_apply]

lemma generators (h : Nat.card F = 9) (i : F) (hi : i^2 = -1) :
    action (label h i hi) first = moeb F (aff 1 1) ∧
    action (label h i hi) second = moeb F (aff 1 i) ∧
    action (label h i hi) third = moeb F (mu F) := by
  have go (g : Perm S) (m : PGL(2,F)) (hm : ∀ z, m • point i z = point i (act g z)) :
      action (label h i hi) g = moeb F m := by
    apply Perm.ext
    intro x
    obtain ⟨z,rfl⟩ := (label h i hi).surjective x
    rw [action_label]
    exact (hm z).symm
  exact ⟨go _ _ fun z => by rw [tables.1]; exact (coordinates i hi z).1,
         go _ _ fun z => by rw [tables.2.1]; exact (coordinates i hi z).2.1,
         go _ _ fun z => by rw [tables.2.2]; exact (coordinates i hi z).2.2⟩

lemma onto (h : Nat.card F = 9) (i : F) (hi : i^2 = -1) :
    ∃ φ : alternatingGroup S ≃* PSL(2,F),
      ∀ g : alternatingGroup S, rho F (φ g) = action (label h i hi) g.val := by
  let T := action (label h i hi)
  let f := T.comp (alternatingGroup S).subtype
  have inj : Function.Injective f :=
    (label h i hi).permCongrHom.injective.comp (faithful.comp Subtype.val_injective)
  obtain ⟨h1,h2,h3⟩ := generators h i hi
  have le : alternatingGroup S ≤ (rho F).range.comap T := by
    apply generate
    · exact show T first ∈ (rho F).range from h1.symm ▸ in_image (translation_mem (1:F))
    · exact show T second ∈ (rho F).range from h2.symm ▸ in_image (translation_mem i)
    · exact show T third ∈ (rho F).range from h3.symm ▸ in_image mu_mem
  have sub : f.range ≤ (rho F).range := by
    rintro _ ⟨g,rfl⟩
    exact le g.property
  let E := MonoidHom.ofInjective inj
  let D := MonoidHom.ofInjective (rho_inj (F := F))
  have eq : f.range = (rho F).range := by
    let : Finite (rho F).range := Finite.of_surjective D D.surjective
    apply Subgroup.eq_of_le_of_card_ge sub
    rw [← Nat.card_congr D.toEquiv, ← Nat.card_congr E.toEquiv, card_a, card_p h]
  let J := MulEquiv.subgroupCongr eq
  refine ⟨(E.trans J).trans D.symm, fun g => ?_⟩
  exact congrArg Subtype.val (D.apply_symm_apply (J (E g)))

omit [CharP F 3] in
theorem certificate (h : Nat.card F = 9) :
    letI : CharP F 3 := char_three h
    Nat.card Label = 10 ∧
    (∀ z, balanced (side z)) ∧
    (∀ v, balanced v → ∃! z, ∀ j k, pair v j k = pair (side z) j k) ∧
    Function.Injective act ∧
    Nat.card (alternatingGroup S) = 360 ∧ Nat.card PSL(2,F) = 360 ∧
    (∃ i : F, i^2 = -1) ∧
    ∀ i : F, i^2 = -1 → ∃ (e : Label ≃ OnePoint F) (φ : alternatingGroup S ≃* PSL(2,F)),
      (∀ z, e z = point i z) ∧
      (∀ (g : Perm S) z j k, pair (side (act g z)) (g j) (g k) = pair (side z) j k) ∧
      (∀ (g : alternatingGroup S) z, rho F (φ g) (e z) = e (act g.val z)) ∧
      rho F (φ a) = moeb F (aff 1 1) ∧ rho F (φ b) = moeb F (aff 1 i) ∧
      rho F (φ c) = moeb F (mu F) := by
  let : CharP F 3 := char_three h
  refine ⟨count,parts,?_,faithful,card_a,card_p h,root h,?_⟩
  · intro v hv
    obtain ⟨z,hz⟩ := labels v hv
    exact ⟨z,hz,fun w hw => unique w z fun j k => (hw j k).symm.trans (hz j k)⟩
  · intro i hi
    obtain ⟨φ,hφ⟩ := onto h i hi
    obtain ⟨h1,h2,h3⟩ := generators h i hi
    refine ⟨label h i hi,φ,fun _ => rfl,sends,?_,(hφ a).trans h1,(hφ b).trans h2,(hφ c).trans h3⟩
    intro g z
    rw [hφ,action_label]

end
end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Nine
