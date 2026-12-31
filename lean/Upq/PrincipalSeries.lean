import Upq.Aq.BoundedLowest

/-! # Real parabolic realization of the bounded lowest type -/

noncomputable section
open ClassicalFPP
namespace Upq
open Angular

theorem Picture.Family.comparison_eq {p n : ℕ} {G : UnitaryPair p n}
    {T X : Representations.{0} G.pair} {γ : Angular.Weight n} {C : Picture G T γ}
    {π : Picture.Actions G T} {A : Order n} {R : Rows} {ha : Antitone γ}
    (hf : C.Family A π) (hc : C.Reciprocity)
    (hb : ∀ i, |γ i| ≤ ((p-n : ℕ) : ℤ)) (hp : A.Presents R)
    (ht : T.IsHarishChandra) (Y : G.SimpleQuotient T)
    (hs : ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y (dominantLower p ha))
    (he : Y.Y = X) (H : G.Form X) (hn : G.PositiveAt X H (dominantLower p ha))
    {L : Space n} {δ : Angular.Weight n} (hl : L.Simple δ) :
    G.NonnegativeAt X H (dominantLower p hl.dominant) ↔ A.AtCharacter L γ := by
  subst X
  exact hf.comparison hc hb hp ht Y hs H hn hl

namespace Datum
variable (D : Datum)

theorem principal_series (hz : D.InRange) :
    ∃ (R : Rows) (γ : Angular.Weight D.q) (ν : Fin D.q → ℝ),
      D.τ.val = lowerType D.p γ ∧ Encodes R ((D.p-D.q : ℕ)+1) γ ν ∧ D.Compare R γ := by
  obtain ⟨L,hL⟩ := Aq.spectrum_iff.mp D.integral
  obtain ⟨B,hB,hc⟩ := Aq.External.labels D.hc D.irr hL
  have hs := D.centered_labels hz hB
  have hp := (Nat.add_sub_of_le hz.2.1).symm
  let r : ℤ := ((D.p-D.q : ℕ) : ℤ)+1
  obtain ⟨R,hr⟩ := Aq.Blocks.parameters (r := r) (d := -(D.p : ℤ)) hB.1 hc (by
    dsimp [r]
    omega)
  obtain ⟨A,ha⟩ := Aq.order_of_card (show R.card = D.q by
    simpa [ClassOf] using (congrArg Multiset.card hr).trans (hs.card hB.1))
  have hc' : characters (Angular.translate A.γ r) A.ν = B.paired := by
    rw [A.characters_eq,ha.1,hr]
  have ht := D.lowest_unique hz _ (hB.prescribed_type hs (translate_antitone ha.2.1 r) hc')
  have enc : Encodes R r (Angular.translate A.γ r) A.ν := ⟨hr.trans hc'.symm,A,ha,rfl⟩
  refine ⟨R,Angular.translate A.γ r,A.ν,congrArg Subtype.val ht,enc,?_⟩
  intro U hu K δ hK
  obtain ⟨F⟩ := Aq.toFlag D.hc D.irr hB hp hs hr hu
  obtain ⟨C,_,hC,π,hf⟩ := F.picture
  rw [← enc.weight hu]
  have hn := D.norm
  rw [ht] at hn
  have hτ : dominantLower D.p F.angle = dominantLower D.p (translate_antitone ha.2.1 r) :=
    Subtype.ext (congrArg (lowerType D.p) (enc.weight hu))
  rw [← hτ] at hn
  exact hf.comparison_eq hC F.bound hu F.F.hc F.Z F.occurs F.target D.H hn hK

end Datum
end Upq
