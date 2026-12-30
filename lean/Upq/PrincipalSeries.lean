import Upq.FlagIntertwiners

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
  obtain ⟨γ,B,he,hb,hu,hl,hr⟩ := D.lower_parameters hz
  obtain ⟨ν,hν⟩ := External.upperParameters D B hr hu hl
  obtain ⟨Λ,_,hΛ,h₁,h₂⟩ := hν.endpoints
  have hp : D.p = D.q + (D.p-D.q) := by have := hz.2.1; omega
  obtain ⟨R,enc⟩ := list_of_character hp hΛ B.paired hν.radial h₁ h₂
  refine ⟨R,γ,ν,he,enc,?_⟩
  intro A ha L δ hL
  obtain ⟨T,⟨F⟩⟩ := External.flag D.G hz.2.1 γ A.ν A.σ
  obtain ⟨C,_,hc,π,hf⟩ := F.picture (A := A)
  have heτ : D.τ = dominantLower D.p B.paired := Subtype.ext he
  have ho : D.G.Occurs T D.τ := by rw [heτ]; exact Picture.occurs hc F.hc B.paired
  obtain ⟨hs,Y,hy⟩ := hν.quotient hz.2.1 B.paired hb he ha (enc.characters ha) F ho
  have hn := D.norm
  rw [heτ] at hs hn
  exact hf.comparison_eq hc hb ha F.hc Y hs hy D.H hn hL

end Datum
end Upq
