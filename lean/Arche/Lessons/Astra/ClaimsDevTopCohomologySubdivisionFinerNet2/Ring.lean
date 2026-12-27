import Arche.Lessons.SimplicialCohomology.Carriers

open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology.Shared
open Arche.Lessons.SimplicialCohomology.Carriers

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Ring

noncomputable section

abbrev V := Fin 3

def ringK : Complex V where
  faces := {s | s.card ≤ 2}
  empty := by simp
  down := fun h g => (Finset.card_le_card g).trans h

def ψ : V → V := Equiv.swap 0 1

lemma simplicial : IsMap ringK ringK ψ :=
  fun _ h => Finset.card_image_le.trans h

def reflect := pushHom (R := ℤ) simplicial

def triangle : E ℤ V := word ℤ [0,1,2]

def trip : (chains ℤ ringK).Z 1 := by
  have hm : d ℤ triangle ∈ C ℤ ringK 2 := by
    have he : d ℤ triangle =
        word ℤ [1,2] - word ℤ [0,2] + word ℤ [0,1] := by
      simp only [triangle,word,d_join,d_vtx,mul_one,mul_sub]
      abel
    rw [he]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (gen ℤ (l := [1,2]) (by
      change ([1,2] : List V).toFinset.card ≤ 2; decide))
      (gen ℤ (l := [0,2]) (by change ([0,2] : List V).toFinset.card ≤ 2; decide)))
      (gen ℤ (l := [0,1]) (by change ([0,1] : List V).toFinset.card ≤ 2; decide))
  refine ⟨⟨d ℤ triangle,hm⟩,?_⟩
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  exact (bd_val (K := ringK) (R := ℤ) 0 ⟨_,hm⟩).trans (Boundary.twice ℤ _)

lemma reversed : reflect.f 1 trip.val = -trip.val := by
  apply Subtype.ext
  change push ℤ ψ (d ℤ (word ℤ [0,1,2])) = -d ℤ (word ℤ [0,1,2])
  rw [← Boundary.commuteWord,Boundary.onWord,show List.map ψ [0,1,2] = [1,0,2] by decide]
  rw [show word ℤ ([1,0,2] : List V) = -word ℤ ([0,1,2] : List V) from by
    simp only [word, ← mul_assoc]
    rw [show vtx ℤ (1 : V) * vtx ℤ 0 = -(vtx ℤ 0 * vtx ℤ 1) from
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _), neg_mul,neg_mul],
    map_neg]

private lemma no_faces (x : (chains ℤ ringK).X 2) : x = 0 := by
  refine C_induction (p := fun x => x = 0) ?_ rfl ?_ ?_ x
  · intro l hl h hn
    change l.toFinset.card ≤ 2 at h
    rw [List.toFinset_card_of_nodup hn,hl] at h
    omega
  · intro x y hx hy; rw [hx,hy,add_zero]
  · intro r x hx; subst x; exact smul_zero r

private lemma distinct : -trip.val ≠ trip.val := by
  intro he
  have he' : -(d ℤ triangle) = d ℤ triangle := congrArg Subtype.val he
  have hj : vtx ℤ (0 : V) * d ℤ triangle = triangle := by
    have h : vtx ℤ (0 : V) * triangle = 0 :=
      word_zero ℤ (l := [0,0,1,2]) (by simp)
    have e := d_join ℤ (0 : V) triangle
    rw [h,map_zero] at e
    exact (sub_eq_zero.mp e.symm).symm
  have ht : -triangle = triangle := by
    have e := congrArg (vtx ℤ (0 : V) * ·) he'
    rw [mul_neg,hj] at e
    exact e
  have hb := congrArg ((basis ℤ (V := V)).coord ([0,1,2] : List V).toFinset) ht
  unfold triangle at hb
  rcases oriented ℤ (l := ([0,1,2] : List V)) (by decide) with h|h <;>
    rw [h] at hb <;> simp at hb

theorem action :
    reflect.onH 1 (Cx.hcl trip) = -Cx.hcl trip ∧ reflect.onH 1 (Cx.hcl trip) ≠ Cx.hcl trip := by
  rw [Cx.Hom.onH_cl]
  constructor
  · have he : (⟨reflect.f 1 trip.val, reflect.cycle trip.property⟩ : (chains ℤ ringK).Z 1) =
        -trip := Subtype.ext reversed
    rw [he]; rfl
  · intro he
    obtain ⟨x,hx⟩ := (Cx.hcl_eq _ _).mp he
    change (chains ℤ ringK).bd 1 x = reflect.f 1 trip.val - trip.val at hx
    rw [no_faces x,map_zero,reversed] at hx
    exact distinct (sub_eq_zero.mp hx.symm)

def cone (L : Complex V) := ∃ a : V, ∀ s ∈ L.faces, insert a s ∈ L.faces

def allEdges (L : Complex V) :=
  {0,1} ∈ L.faces ∧ {1,2} ∈ L.faces ∧ {0,2} ∈ L.faces

lemma impossible (L : Complex V) (hs : L.faces ⊆ ringK.faces) (he : allEdges L) : ¬ cone L := by
  rintro ⟨v,h⟩
  fin_cases v
  · have := hs (h _ he.2.1)
    exact (by decide : ¬ (insert (0:V) {1,2} : Finset V).card ≤ 2) this
  · have := hs (h _ he.2.2)
    exact (by decide : ¬ (insert (1:V) {0,2} : Finset V).card ≤ 2) this
  · have := hs (h _ he.1)
    exact (by decide : ¬ (insert (2:V) {0,1} : Finset V).card ≤ 2) this

def covers (P : Finset V → Complex V) :=
  (∀ s ∈ ringK.faces, (P s).faces ⊆ ringK.faces) ∧
  (∀ s ∈ ringK.faces, ∀ t ∈ ringK.faces, s ⊆ t → (P s).faces ⊆ (P t).faces) ∧
  (∀ s ∈ ringK.faces, s ∈ (P s).faces ∧ s.image ψ ∈ (P s).faces)

theorem forced (P : Finset V → Complex V) (hp : covers P) (hb : cone (P {1})) :
    ∃ e ∈ ringK.faces, e.card = 2 ∧ allEdges (P e) ∧ ¬ cone (P e) := by
  have b : {1} ∈ ringK.faces := by change ({1} : Finset V).card ≤ 2; decide
  have ab : {0,1} ∈ ringK.faces := by change ({0,1} : Finset V).card ≤ 2; decide
  have bc : {1,2} ∈ ringK.faces := by change ({1,2} : Finset V).card ≤ 2; decide
  have h := hp.2.2 _ b
  rw [show ({1} : Finset V).image ψ = {0} by decide] at h
  have hbc := hp.2.2 _ bc
  rw [show ({1,2} : Finset V).image ψ = {0,2} by decide] at hbc
  have yes (e) (he : e ∈ ringK.faces) (hc : e.card = 2) (ha : allEdges (P e)) :
      ∃ e ∈ ringK.faces, e.card = 2 ∧ allEdges (P e) ∧ ¬ cone (P e) :=
    ⟨e,he,hc,ha,impossible _ (hp.1 _ he) ha⟩
  have up := hp.2.1 _ b _ bc (by decide)
  have left := hp.2.1 _ b _ ab (by decide)
  obtain ⟨v,hv⟩ := hb
  fin_cases v
  · exact yes _ bc (by decide) ⟨up (hv _ h.1), hbc⟩
  · apply yes _ bc (by decide)
    refine ⟨up ?_,hbc⟩
    rw [show ({0,1} : Finset V) = insert 1 {0} by decide]
    exact hv _ h.2
  · apply yes _ ab (by decide)
    refine ⟨(hp.2.2 _ ab).1,left ?_,left ?_⟩
    · rw [show ({1,2} : Finset V) = insert 2 {1} by decide]
      exact hv _ h.1
    · rw [show ({0,2} : Finset V) = insert 2 {0} by decide]
      exact hv _ h.2

lemma no_acyclic (Q : Pieces ringK (chains ℤ ringK))
    (hp : ∀ n, Carried Q (reflect.f n)) (hi : ∀ n, Carried Q (Cx.Hom.one.f n))
    (up : Unital Q reflect) (ui : Unital Q Cx.Hom.one) : False := by
  obtain ⟨h,_⟩ := homotopy Q reflect Cx.Hom.one hp hi up ui
  apply action.2
  rw [sameH h,Cx.Hom.onH_one]

theorem reflect_a_ring :
    (∀ n x, (chains ℤ ringK).bd n (reflect.f (n+1) x) = reflect.f n ((chains ℤ ringK).bd n x)) ∧
    reflect.onH 1 (Cx.hcl trip) = -Cx.hcl trip ∧ reflect.onH 1 (Cx.hcl trip) ≠ Cx.hcl trip ∧
    (∀ P, covers P → cone (P {1}) →
      ∃ e ∈ ringK.faces, e.card = 2 ∧ allEdges (P e) ∧ ¬ cone (P e)) ∧
    (∀ Q : Pieces ringK (chains ℤ ringK), (∀ n, Carried Q (reflect.f n)) →
      (∀ n, Carried Q (Cx.Hom.one.f n)) → Unital Q reflect → Unital Q Cx.Hom.one → False) :=
  ⟨reflect.comm,action.1,action.2,forced,no_acyclic⟩

end

end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Ring
