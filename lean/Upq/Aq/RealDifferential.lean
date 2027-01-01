import Upq.Aq.RealLine
import Upq.Aq.PrincipalLine

/-! # The differentiated principal-series law in the paired coordinates -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {x : AllSlots q (p-q) → ℤ} {M : Representations.{0} G.pair}
  (F : G.Flag M (angular p x) (radial x) σ)
  (e : (residualSpace p x).V ≃ₗ[ℂ] ℂ)
  (he : ∀ i j v, e ((residualSpace p x).E i j v) = 0)

include F in
theorem standard_action :
    Fibre.standard p σ x =
      Fibre.principal σ (angular p x) (2 • radial x) (residualSpace p x) := by
  have heig (i : Pos q) :
      Fibre.eigenvalue (p-q) σ (angular p x) (2 • radial x) i =
        (Fibre.paired (raw p σ x) i:ℝ) := by
    rcases i with i|i
    · exact (Fibre.holomorphic F.a _ _ _ i).trans (hol_raw _ _)
    exact (Fibre.antiholomorphic F.a _ _ _ i).trans (anti_raw _ _)
  funext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [Fibre.standard,Fibre.inflate,Fibre.principal,heig,Complex.ofReal_intCast]

include he in
theorem line_differential :
    Fibre.Map σ (Axial.units F.a G M) (Fibre.standard p σ x) (e.symm.toLinearMap.comp F.ev) := by
  rw [standard_action F]
  exact trivial_differential F e he

theorem line_realizes (hx : remaining p x = 0) :
    Nonempty (Induced (G := G) F.a σ (Fibre.standard p σ x) M) := by
  obtain ⟨e,he⟩ := residual_line hx
  rw [standard_action F]
  exact trivial_realizes F e he

theorem line_series {I : (AllSlots q (p-q) → ℤ) → Virtual G}
    (hi : SimpleInduction F.a σ I) (hx : remaining p x = 0) : Series G M (I x) := by
  have ha : Antitone (remaining p x) := by rw [hx]; exact antitone_const
  obtain ⟨H⟩ := line_realizes F hx
  have h := H.series hi (Fibre.standard_integral p σ x) (Fibre.standard_character p σ x)
  rwa [fibre_numerator σ ha,eval_numerator σ I ha] at h

end Upq.Aq.Pf.Isotropic
end
