import ClassicalFPP.PairHermitianFormDescent
import Upq.Radical

/-! # Descent of an invariant form to a simple quotient -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
namespace Upq.UnitaryPair.SimpleQuotient

variable {p q : ℕ} {G : UnitaryPair p q} {T : Representations.{0} G.pair} {μ : Dominant p q}
  (Y : G.SimpleQuotient T)

theorem descend (H : G.Form T) (hr : ∀ z x, Y.map x = 0 → H.toForm z x = 0) :
    ∃ B : G.Form Y.Y, ∀ v w, B.toForm (Y.map v) (Y.map w) = H.toForm v w := by
  obtain ⟨B,hB,_⟩ := H.exists_descendedForm Y.projection Y.onto (fun u hu v ↦ by
    rw [← H.hermitian.eq v u, hr _ _ hu, map_zero])
  exact ⟨B,hB⟩

theorem hw_equiv (ho : G.Occurs Y.Y μ)
    (hl : Module.finrank ℂ (G.hw T μ) = 1) :
    Nonempty (G.hw T μ ≃ₗ[ℂ] G.hw Y.Y μ) := by
  let F := Y.map.restrict (p := G.hw T μ) (q := G.hw Y.Y μ)
    (fun _ hv ↦ Y.intertwines.map_highest hv)
  apply Nonempty.intro
  apply LinearEquiv.ofBijective F
  constructor
  · intro v w he
    by_contra h
    apply Y.survives ho hl (Submodule.sub_mem _ v.property w.property)
    · exact sub_ne_zero.mpr (fun he ↦ h (Subtype.ext he))
    · rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val he
  · intro v
    obtain ⟨x,hx,he⟩ := Y.lift_highest v.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem quotient_line (ho : G.Occurs Y.Y μ)
    (hl : Module.finrank ℂ (G.hw T μ) = 1) : G.multiplicity Y.Y μ = 1 := by
  obtain ⟨F⟩ := Y.hw_equiv ho hl
  rw [G.mult_eq Y.Y Y.hc, ← F.finrank_eq, hl]

end Upq.UnitaryPair.SimpleQuotient
