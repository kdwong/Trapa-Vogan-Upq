import Upq.Aq.ShiftPicture

/-! # Multiplicity forms and polynomial action after division by the radical -/

noncomputable section
open ClassicalFPP LinearMap
open scoped InnerProductSpace
namespace Upq.Aq
open Angular
variable {p q : ℕ} {A : Order q} {L N : Space q} {r : ℤ}
  {G : UnitaryPair p q} {M X : Representations.{0} G.pair} {T : Rows}

namespace FlagMultiplicity

variable (C : Picture G M (Angular.translate A.γ r)) (Z : G.SimpleQuotient M)

def represents (L : Space q) (S : L.V →ₗ[ℂ] ((W G Z.Y).adjust r).V) (x : L.V) : Prop :=
  ∃ R, C.Represents (L := L.twist r) R x ∧ Z.map.comp R = (incl G Z.Y r).comp S

variable {C Z} {S : L.V →ₗ[ℂ] ((W G Z.Y).adjust r).V} {x : L.V}

theorem realize (hc : C.Reciprocity) (Z : G.SimpleQuotient M)
    (hl : L.Rational) (hx : x ∈ L.weight A.γ) : ∃ S, represents C Z L S x := by
  obtain ⟨R,hr⟩ := hc.lift _ (hl.twist r) x ((L.twist_weight r _ _).mpr hx)
  have hf := hr.1.comp Z.intertwines
  exact ⟨(Z.map.comp R).codRestrict (G.upperInvariants Z.Y)
    (fun v i j ↦ hf.fixed i j v),R,hr,rfl⟩

theorem weight (h : represents C Z L S x) : x ∈ L.weight A.γ := by
  obtain ⟨_,hr,_⟩ := h
  exact (L.twist_weight r A.γ x).mp hr.2.1

theorem lower (h : represents C Z L S x) : S ∈ L.intertwiners ((W G Z.Y).adjust r).D := by
  obtain ⟨R,hr,he⟩ := h
  have hf := hr.1.comp Z.intertwines
  rw [he] at hf
  rintro ⟨i,j⟩ v
  symm
  apply Subtype.ext
  change G.units Z.Y (.inr i) (.inr j) ((incl G Z.Y r).comp S v) -
    (if i = j then (r:ℂ) else 0) • ((incl G Z.Y r).comp S v) =
      (incl G Z.Y r).comp S (L.E i j v)
  rw [hf.equiv,Space.twist_apply,map_add,map_smul,add_sub_cancel_right]

theorem natural (hl : L.Rational) (hn : N.Rational) (h : represents C Z L S x)
    (f : N.V →ₗ[ℂ] L.V) (hf : f ∈ N.intertwiners L.E) :
    represents C Z N (S.comp f) (adjoint f x) := by
  obtain ⟨R,hr,he⟩ := h
  refine ⟨R.comp f,hr.precomp (hl.twist r) (hn.twist r) f ?_,?_⟩
  · intro i j v
    rw [Space.twist_apply,Space.twist_apply,← hf (i,j),map_add,map_smul]
  · rw [← comp_assoc,he,comp_assoc]

theorem trace {J : Module.End ℂ M.V} (hw : C.OnWeights J A.word)
    (hc : C.Reciprocity) (H : G.Form Z.Y)
    (he : ∀ v w, C.Pair J v w = H.toForm (Z.map v) (Z.map w))
    (ha : A.Presents T) (hl : L.Rational)
    {S' : L.V →ₗ[ℂ] ((W G Z.Y).adjust r).V} {y : L.V}
    (hs : represents C Z L S x) (hs' : represents C Z L S' y) :
    tracePair L (pull H.toForm (incl G Z.Y r)) S S' = ⟪A.H L y,x⟫_ℂ := by
  obtain ⟨R,hr,er⟩ := hs
  obtain ⟨R',hr',er'⟩ := hs'
  have h := hw.trace hc (hl.twist r) hr hr'
  rw [Space.twist_product _ _ _ _ (fun c h ↦ (A.regular ha c h).1)] at h
  rw [Order.H,Order.operator_eq,← h]
  rw [tracePair_apply,tracePair_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [he]
  exact congrArg₂ (fun v w ↦ H.toForm v w) (LinearMap.congr_fun er _).symm
    (LinearMap.congr_fun er' _).symm

theorem poly {a : Axes p q} (f : a.Differential (G.units M)
    (Angular.translate A.γ r) A.ν A.σ C.ev) (hl : L.Rational)
    {S : L.Bundle →ₗ[ℂ] ((W G Z.Y).adjust r).V} {x : L.Bundle}
    (hs : represents C Z L.defining S x) (z : ℝ) :
    represents C Z L.defining (((W G Z.Y).adjust r).auxiliary L z S) (A.P L z x) := by
  obtain ⟨R,hr,er⟩ := hs
  refine ⟨_,translated_entry f hr hl z,?_⟩
  rw [Z.auxiliary_map (L := L),er]
  apply L.column_ext
  intro i v
  rw [Space.auxiliary_apply,comp_apply,Coeff.auxiliary_apply,map_sum]
  rfl

end FlagMultiplicity

theorem LargeFlag.correspondence (F : LargeFlag G X A r) (ha : A.Presents T) :
    Nonempty (Correspondence A ((W G X).adjust r)) := by
  obtain ⟨M,F,Z,rfl,hγ,hs,hb⟩ := F
  obtain ⟨C,he,hc,π,hf⟩ := F.picture (A := A)
  obtain ⟨J,hj,hw⟩ := hf.pairing hc hb ha
  obtain ⟨L,hL⟩ := Space.External.simple hγ
  obtain ⟨S,_,hpos,hre⟩ := hw.normalization hc hL (fun c h ↦ (A.regular ha c h).1)
  obtain ⟨H,_,hh⟩ := Z.normalized F.hc hs (Picture.line hc F.hc hγ) hj L S hpos hre
  have hu : UpperFixed G Z.Y := ⟨_,hs Z,fun _ ↦ rfl⟩
  have hi := simple Z.hc Z.simple (hu.nontrivial Z.hc)
  have hd : F.a.Differential (G.units M) (Angular.translate A.γ r) A.ν A.σ C.ev :=
    by rw [he]; exact F.differential
  exact ⟨_,adjoint_restriction G Z.Y r H,((W G Z.Y).adjustment r).simple hi,
    FlagMultiplicity.represents C Z,fun _ hl _ hx ↦ FlagMultiplicity.realize hc Z hl hx,
    FlagMultiplicity.weight,FlagMultiplicity.lower,fun hl hm _ _ h ↦ FlagMultiplicity.natural hl hm h,
    fun hl ↦ FlagMultiplicity.trace hw hc H hh ha hl,fun hl ↦ FlagMultiplicity.poly hd hl⟩

end Upq.Aq
