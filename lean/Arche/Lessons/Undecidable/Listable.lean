import Mathlib
import Arche.Lessons.Undecidable.Universal
import Arche.Lessons.Undecidable.Halting
namespace Arche.Lessons.Undecidable.Listable
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable Encodable Computable
open Universal Halting

def Listed (S : ℕ → Prop) :=
  (∀ x, ¬ S x) ∨ ∃ f : ℕ → ℕ, Computable f ∧ ∀ x, S x ↔ ∃ n, f n = x

def Domain (S : ℕ → Prop) :=
  ∃ g : ℕ →. ℕ, Partrec g ∧ ∀ x, S x ↔ (g x).Dom

def Projected (S : ℕ → Prop) :=
  ∃ R : ℕ × ℕ → Prop, ComputablePred R ∧ ∀ x, S x ↔ ∃ t, R (x,t)

variable {S : ℕ → Prop}

theorem searchDomain : Listed S → Domain S := by
  rintro (h | ⟨f,hf,H⟩)
  · exact ⟨_, Partrec.none, fun x => by simp [h x]⟩
  let g (x : ℕ) := Nat.rfind fun n => Part.some (decide (f n = x))
  have hg : Partrec g := Partrec.rfind
    (Primrec.eq.decide.to_comp.comp (hf.comp snd) fst).partrec
  refine ⟨g,hg,fun x => (H x).trans ?_⟩
  constructor
  · rintro ⟨n,hn⟩
    exact Nat.rfind_dom.mpr ⟨n, by simp [hn], fun _ => trivial⟩
  · intro h
    obtain ⟨n,hn,_⟩ := Nat.rfind_dom.mp h
    exact ⟨n, by simpa using hn⟩

theorem projectDomain : Domain S → Projected S := by
  rintro ⟨g,hg,H⟩
  obtain ⟨e,rfl⟩ := indexOfPart hg
  let R (p : ℕ × ℕ) := (evaln p.2 (ofNat Code e) p.1).isSome = true
  have hr : ComputablePred R := ComputablePred.computable_iff.mpr
    ⟨_, (Primrec.option_isSome.comp (primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const (ofNat Code e))).pair Primrec.fst))).to_comp,rfl⟩
  refine ⟨R,hr,fun x => (H x).trans ?_⟩
  simp only [φ, Part.dom_iff_mem, evaln_complete, R, Option.isSome_iff_exists]
  exact exists_comm

theorem listProjection : Projected S → Listed S := by
  rintro ⟨R,⟨d,hr⟩,H⟩
  by_cases h : ∃ a, S a
  case neg => exact Or.inl (not_exists.mp h)
  obtain ⟨a,ha⟩ := h
  let f (n : ℕ) := if R n.unpair then n.unpair.1 else a
  have hf : Computable f := ComputablePred.ite (fst.comp unpair) (Computable.const a)
    ⟨_,hr.comp unpair⟩
  refine Or.inr ⟨f,hf,fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨t,ht⟩ := (H x).mp hx
    exact ⟨Nat.pair x t, by simp [f,ht]⟩
  · rintro ⟨n,rfl⟩
    unfold f
    split
    · exact (H _).mpr ⟨_,by assumption⟩
    · exact ha

theorem domainIff : Listed S ↔ Domain S :=
  ⟨searchDomain, fun h => listProjection (projectDomain h)⟩

theorem both : ComputablePred S ↔ Listed S ∧ Listed (fun x => ¬ S x) := by
  constructor
  · have lift : ∀ P : ℕ → Prop, ComputablePred P → Listed P := by
      rintro P ⟨d,h⟩
      exact listProjection ⟨fun p => P p.1, ⟨fun p => d p.1,h.comp fst⟩,fun x => by simp⟩
    exact fun h => ⟨lift S h,lift _ h.not⟩
  rintro ⟨h,k⟩
  obtain ⟨R,⟨d,r⟩,H⟩ := projectDomain (searchDomain h)
  obtain ⟨Q,⟨d',q⟩,J⟩ := projectDomain (searchDomain k)
  let P (x t : ℕ) := R (x,t) ∨ Q (x,t)
  have ex : ∀ x, ∃ t, P x t := by
    intro x
    by_cases hx : S x
    · obtain ⟨t,ht⟩ := (H x).mp hx
      exact ⟨t,Or.inl ht⟩
    · obtain ⟨t,ht⟩ := (J x).mp hx
      exact ⟨t,Or.inr ht⟩
  let : DecidableRel P := fun x t => instDecidableOr
  have hp : ComputablePred (fun p : ℕ × ℕ => P p.1 p.2) := by
    apply Computable.computablePred
    exact (Primrec.or.to_comp.comp r q).of_eq fun p => by simp [P]
  have ht := Computable.find (P := P) hp ex
  refine ComputablePred.of_eq (p := fun x => R (x,Nat.find (ex x)))
    ⟨_,r.comp (Computable.id.pair ht)⟩ (fun x => ⟨fun hr => (H x).mpr ⟨_,hr⟩,fun hx => ?_⟩)
  exact (Nat.find_spec (ex x)).resolve_right fun hq => (J x).mpr ⟨_,hq⟩ hx

/-- logic.diagonal.listable.proof. Range search, bounded evaluation, fallback and joint search. -/
theorem listable (P : ℕ → Prop) :
    (Listed P ↔ Domain P) ∧ (Listed P ↔ Projected P) ∧
    (ComputablePred P ↔ Listed P ∧ Listed (fun x => ¬ P x)) :=
  ⟨domainIff,⟨fun h => projectDomain (searchDomain h),listProjection⟩,both⟩

theorem reIff : Listed S ↔ REPred S := by
  constructor
  · intro h
    obtain ⟨g,hg,H⟩ := searchDomain h
    exact hg.dom_re.of_eq fun x => (H x).symm
  · intro h
    unfold REPred at h
    exact domainIff.mpr ⟨_,h.map (Computable.const 0).to₂,fun x => by simp [Part.dom_iff_mem]⟩

/-- logic.diagonal.halting-listable.proof. K is the diagonal domain. -/
theorem haltListed : Listed K ∧ ¬ Listed (fun x => ¬ K x) := by
  have h : Listed K := reIff.mpr (universal.comp Computable.id Computable.id).dom_re
  exact ⟨h,fun k => diagonal (both.mpr ⟨h,k⟩)⟩

end Arche.Lessons.Undecidable.Listable
