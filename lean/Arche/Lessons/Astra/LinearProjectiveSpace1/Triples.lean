import Arche.Lessons.Astra.LinearProjectiveSpace1.Extend
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Triples
open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix MulAction Projectivization Module
variable {F : Type*} [Field F] {n : ℕ}
local notation "V" => (Fin n → F)
local notation "P" => ℙ F V
local notation "T" => (Fin 3 ↪ P)

def collinear (x : T) : Prop :=
  ∃ W : Submodule F V, finrank F W = 2 ∧ ∀ i, (x i).rep ∈ W

omit [Field F] in
lemma pair_range (v w : V) : Set.range ![v,w] = {v,w} := by
  ext z
  simp [eq_comm,or_comm]

lemma dim (v w : V) (h : LinearIndependent F ![v,w]) :
    finrank F (Submodule.span F {v,w}) = 2 := by
  rw [← pair_range,finrank_span_eq_card h,Fintype.card_fin]

lemma pair (x : T) : LinearIndependent F ![(x 0).rep,(x 1).rep] :=
  linearIndependent_pair_iff_ne.mpr (x.injective.ne (by decide))

lemma collinear_iff (x : T) :
    collinear x ↔ (x 2).rep ∈ Submodule.span F {(x 0).rep,(x 1).rep} := by
  have hd := dim _ _ (pair x)
  constructor
  · rintro ⟨W,hW,h⟩
    have hle : Submodule.span F {(x 0).rep,(x 1).rep} ≤ W := by
      apply Submodule.span_le.mpr
      rintro z (rfl|hz)
      · exact h 0
      · rw [Set.mem_singleton_iff.mp hz]; exact h 1
    rw [Submodule.eq_of_le_of_finrank_eq hle (hd.trans hW.symm)]
    exact h _
  · intro h
    refine ⟨_,hd,fun i => ?_⟩
    fin_cases i
    · apply Submodule.subset_span; simp
    · apply Submodule.subset_span; simp
    · exact h

lemma noncollinear_iff (x : T) :
    ¬ collinear x ↔ LinearIndependent F (fun i => (x i).rep) := by
  have h : Fin.init (fun i : Fin 3 => (x i).rep) = ![(x 0).rep,(x 1).rep] := by
    funext i; fin_cases i <;> rfl
  rw [collinear_iff,linearIndependent_finSucc',h,pair_range,and_iff_right (pair x)]
  rfl


lemma extendPair (hn : 3 ≤ n) (v w : V) (h : LinearIndependent F ![v,w]) :
    ∃ z : V, LinearIndependent F ![v,w,z] := by
  obtain ⟨z,hz⟩ := (Submodule.span F {v,w}).exists_of_finrank_lt (by
    rw [dim v w h,finrank_pi,Fintype.card_fin]; omega)
  have hi : Fin.init ![v,w,z] = ![v,w] := by funext i; fin_cases i <;> rfl
  refine ⟨z,?_⟩
  rw [linearIndependent_finSucc',hi,pair_range]
  exact ⟨h,by simpa using hz 1 one_ne_zero⟩

lemma adapted (hn : 3 ≤ n) (x : T) (hx : collinear x) :
    ∃ (v : Fin 3 → V) (a b : Fˣ), LinearIndependent F v ∧
      v 0 = a • (x 0).rep ∧ v 1 = b • (x 1).rep ∧ v 0 + v 1 = (x 2).rep := by
  obtain ⟨a,b,h⟩ := Submodule.mem_span_pair.mp ((collinear_iff x).mp hx)
  have ha : a ≠ 0 := by
    rintro rfl
    apply x.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
    rw [← mk_rep (x 2),← mk_rep (x 1),mk_eq_mk_iff']
    exact ⟨b,by simpa using h⟩
  have hb : b ≠ 0 := by
    rintro rfl
    apply x.injective.ne (show (2 : Fin 3) ≠ 0 by decide)
    rw [← mk_rep (x 2),← mk_rep (x 0),mk_eq_mk_iff']
    exact ⟨a,by simpa using h⟩
  let c := Units.mk0 a ha
  let d := Units.mk0 b hb
  have hi : LinearIndependent F ![a • (x 0).rep,b • (x 1).rep] := by
    have he : ![a • (x 0).rep,b • (x 1).rep] = ![c,d] • ![(x 0).rep,(x 1).rep] := by
      funext i; fin_cases i <;> rfl
    rw [he]
    exact (pair x).units_smul _
  obtain ⟨z,hz⟩ := extendPair hn _ _ hi
  exact ⟨_,c,d,hz,rfl,rfl,h⟩

lemma carry (g : SL(n,F)) (p q : P) (a b : Fˣ)
    (h : g • (a • p.rep) = b • q.rep) : g • p = q := by
  rw [← mk_rep p,← mk_rep q,smul_mk,mk_eq_mk_iff]
  refine ⟨a⁻¹ * b,?_⟩
  rw [mul_smul,← h,Units.smul_def a,smul_comm g,← Units.smul_def,inv_smul_smul]

lemma on_line (hn : 3 ≤ n) (x y : T) (hx : collinear x) (hy : collinear y) :
    ∃ g : SL(n,F), g • x = y := by
  obtain ⟨v,a,b,hv,h0,h1,h2⟩ := adapted hn x hx
  obtain ⟨w,c,d,hw,k0,k1,k2⟩ := adapted hn y hy
  obtain ⟨g,_,h⟩ := Extend.special hv hw 2
  have h0' : g • v 0 = w 0 := by simpa using h 0
  have h1' : g • v 1 = w 1 := by simpa using h 1
  refine ⟨g,?_⟩
  ext i
  change g • (x i) = y i
  fin_cases i
  · exact carry g (x 0) (y 0) a c (by rw [← h0,← k0,h0'])
  · exact carry g (x 1) (y 1) b d (by rw [← h1,← k1,h1'])
  · apply carry g (x 2) (y 2) 1 1
    rw [one_smul,one_smul,← h2,← k2,smul_add,h0',h1']

lemma off_line (x y : T) (hx : ¬collinear x) (hy : ¬collinear y) :
    ∃ g : SL(n,F), g • x = y := by
  obtain ⟨g,a,h⟩ := Extend.special ((noncollinear_iff x).mp hx) ((noncollinear_iff y).mp hy) 0
  refine ⟨g,?_⟩
  ext i
  change g • (x i) = y i
  rw [← mk_rep (x i),← mk_rep (y i),smul_mk,mk_eq_mk_iff']
  by_cases e : i = 0
  · exact ⟨a.val,by simpa [e] using (h i).symm⟩
  · exact ⟨1,by simpa [e] using (h i).symm⟩


lemma exists_frame (hn : 3 ≤ n) : ∃ x : T, ¬collinear x := by
  let v := (Pi.basisFun F (Fin n)) ∘ Fin.castLE hn
  have hi : LinearIndependent F v :=
    (Pi.basisFun F (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hn)
  let f := fun i => Projectivization.mk F (v i) (hi.ne_zero i)
  have hp : Projectivization.Independent f := .mk _ _ hi
  have hv := Projectivization.independent_iff.mp hp
  exact ⟨⟨f,Function.Injective.of_comp hv.injective⟩,(noncollinear_iff _).mpr hv⟩

lemma exists_line (hn : 3 ≤ n) : ∃ x : T, collinear x := by
  obtain ⟨x,_⟩ := exists_frame (F := F) hn
  have hi := LinearIndependent.pair_iff.mp (pair x)
  let u := (x 0).rep + (x 1).rep
  have hu : u ≠ 0 := by
    intro h
    exact one_ne_zero (hi 1 1 (by simpa using h)).1
  let p := Projectivization.mk F u hu
  have ha : p ≠ x 0 := by
    intro h
    rw [← mk_rep (x 0)] at h
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
    apply one_ne_zero (hi (1-a) 1 ?_).2
    rw [sub_smul,one_smul,one_smul,ha]
    unfold u; abel
  have hb : p ≠ x 1 := by
    intro h
    rw [← mk_rep (x 1)] at h
    obtain ⟨a,ha⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
    apply one_ne_zero (hi 1 (1-a) ?_).1
    rw [sub_smul,one_smul,one_smul,ha]
    unfold u; abel
  have hinj : Function.Injective ![x 0,x 1,p] := by
    intro i j he
    have hab := x.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ha he).elim | exact (hb he).elim | exact (hab he).elim | exact (ha he.symm).elim | exact (hb he.symm).elim | exact (hab he.symm).elim
  refine ⟨⟨_,hinj⟩,(collinear_iff _).mpr ?_⟩
  change p.rep ∈ Submodule.span F {(x 0).rep,(x 1).rep}
  obtain ⟨a,h⟩ := exists_smul_eq_mk_rep F u hu
  exact Submodule.mem_span_pair.mpr ⟨a.val,a.val,by rw [← smul_add]; exact h⟩

lemma gl_independent (x : T) (g : GL (Fin n) F) (hx : ¬collinear x) :
    ¬collinear (g • x) := by
  let e := (GeneralLinearGroup.toLin g).toLinearEquiv
  have hi := ((noncollinear_iff x).mp hx).map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)
  rw [noncollinear_iff]
  apply (Projectivization.independent_iff (f := ⇑(g • x))).mp
  have eq : ⇑(g • x) = fun i => Projectivization.mk F (e (x i).rep) (hi.ne_zero i) := by
    funext i
    change g • x i = _
    conv => lhs; rw [← mk_rep (x i),smul_mk]
    rfl
  rw [eq]
  exact Projectivization.Independent.mk _ _ hi

lemma invariant (g : GL (Fin n) F) (x : T) : collinear x ↔ collinear (g • x) := by
  apply not_iff_not.mp
  refine ⟨gl_independent x g,fun h => ?_⟩
  have eq : g⁻¹ • g • x = x := inv_smul_smul g x
  exact eq ▸ gl_independent (g • x) g⁻¹ h


def Two (G : Type*) [Group G] [MulAction G P] : Prop :=
  (∀ x y : T, (∃ g : G, g • x = y) ↔ (collinear x ↔ collinear y)) ∧
  Nat.card (orbitRel.Quotient G T) = 2 ∧ ¬IsMultiplyPretransitive G P 3

lemma classify (hn : 3 ≤ n) {G : Type*} [Group G] [MulAction G P]
    (inG : ∀ g : SL(n,F), ∃ h : G, ∀ x : P, h • x = g • x)
    (inGL : ∀ h : G, ∃ g : GL (Fin n) F, ∀ x : P, h • x = g • x) :
    Two (F := F) (n := n) G := by
  classical
  have cl (x y : T) : (∃ g : G, g • x = y) ↔ (collinear x ↔ collinear y) := by
    constructor
    · rintro ⟨h,rfl⟩
      obtain ⟨g,hg⟩ := inGL h
      have eq : h • x = g • x := by ext i; exact hg (x i)
      rw [eq]
      exact invariant g x
    · intro h
      have hs : ∃ g : SL(n,F), g • x = y := by
        by_cases hx : collinear x
        · exact on_line hn x y hx (h.mp hx)
        · exact off_line x y hx (mt h.mpr hx)
      obtain ⟨g,rfl⟩ := hs
      obtain ⟨k,hk⟩ := inG g
      exact ⟨k,by ext i; exact hk (x i)⟩
  obtain ⟨a,ha⟩ := exists_frame (F := F) hn
  obtain ⟨b,hb⟩ := exists_line (F := F) hn
  refine ⟨cl,?_,?_⟩
  · let f : orbitRel.Quotient G T → Bool := Quotient.lift
      (fun x : T => decide (collinear x))
      (fun x y h => by
        have hc := (cl y x).mp (mem_orbit_iff.mp (orbitRel_apply.mp h))
        rw [propext hc])
    have hf : Function.Bijective f := by
      constructor
      · intro u v
        induction u using Quotient.inductionOn with
        | _ x =>
          induction v using Quotient.inductionOn with
          | _ y =>
            change decide (collinear x) = decide (collinear y) → _
            intro h
            apply Quotient.sound
            apply orbitRel_apply.mpr
            rw [mem_orbit_iff,cl]
            by_cases hx : collinear x <;> by_cases hy : collinear y <;> simp [hx,hy] at h ⊢
      · intro z
        cases z
        · exact ⟨Quotient.mk _ a,show decide (collinear a) = false by simp [ha]⟩
        · exact ⟨Quotient.mk _ b,show decide (collinear b) = true by simp [hb]⟩
    rw [Nat.card_congr (Equiv.ofBijective f hf)]
    simp
  · intro h
    exact ha ((cl a b).mp (exists_smul_eq G a b) |>.mpr hb)

theorem certificate (hn : 3 ≤ n) :
    (∃ x : T, collinear x) ∧ (∃ x : T, ¬collinear x) ∧
    Two (F := F) (n := n) SL(n,F) ∧
    Two (F := F) (n := n) (GL (Fin n) F) ∧
    Two (F := F) (n := n) PSL(n,F) ∧
    Two (F := F) (n := n) PGL(Fin n,F) := by
  refine ⟨exists_line hn,exists_frame hn,
    classify hn (fun g => ⟨g,fun _ => rfl⟩) (fun g => ⟨g.toGL,fun _ => rfl⟩),
    classify hn (fun g => ⟨g.toGL,fun _ => rfl⟩) (fun g => ⟨g,fun _ => rfl⟩),
    classify hn (fun g => ⟨↑g,fun _ => rfl⟩) ?_,
    classify hn (fun g => ⟨ProjGenLinGroup.mk g.toGL,fun _ => rfl⟩) ?_⟩
  · intro g
    induction g using QuotientGroup.induction_on with
    | _ s => exact ⟨s.toGL,fun _ => rfl⟩
  · intro g
    obtain ⟨s,rfl⟩ := ProjGenLinGroup.mk_surjective g
    exact ⟨s,fun _ => rfl⟩

end Arche.Lessons.Astra.LinearProjectiveSpace1.Triples

