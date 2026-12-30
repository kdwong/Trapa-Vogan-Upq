import ClassicalFPP.CompactOppositeLeviQuotient
import ClassicalFPP.ParabolicCompactGrading

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactOppositeLeviTangent hC hB
local notation "N" => Q.compactOppositeRadicalSubspace.comap (LieHom.toLinearMap (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl)))
local notation "Cq" => quotientAdjointComodule (H) (O)
  (Q.compactOppositeLeviTangentPair hC hB) (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB

private theorem compactOppositeRadical_atPoint_mem
    (p : B →ₐ[ℂ] ℂ) {x : J} (hx : x ∈ N) : atPoint p (O).adjoint x ∈ N := by
  letI := Q.ambientPair.adjoint
  let E := Q.compactLevi_gradingPart {z | z.re < 0}
  letI := E.instComodule
  let i := TauCeti.Subcomodule.subtype E
  have hE : E.toSubmodule = Q.oppositeRadical.toSubmodule :=
    (Q.compactLevi_gradingPart_toSubmodule _).trans Q.oppositeRadical_eq_gradingPart.symm
  let v : E := ⟨((x : P.k) : 𝔤), by
    change ((x : P.k) : 𝔤) ∈ E.toSubmodule
    rw [hE]
    exact hx⟩
  have h₁ := atPoint_natural p (J).incl.toLinearMap
    (Q.compactOppositeParabolicPair_adjoint hC hB) x
  have h₂ := atPoint_natural p P.k.incl.toLinearMap
    (Q.compactLieAtLeviGroup_adjoint hC) ((J).incl x)
  have h₃ := atPoint_natural p i.toLinearMap i.map_coact v
  change ((atPoint p (O).adjoint x : P.k) : 𝔤) ∈ Q.oppositeRadical
  have h₄ : atPoint p Q.ambientPair.adjoint ((x : P.k) : 𝔤) =
      ((atPoint p (O).adjoint x : P.k) : 𝔤) :=
    h₂.trans (congrArg P.k.incl h₁)
  rw [← h₄]
  change atPoint p Q.ambientPair.adjoint (i.toLinearMap v) ∈ Q.oppositeRadical
  rw [h₃]
  change (atPoint p E.instComodule v : 𝔤) ∈ Q.oppositeRadical.toSubmodule
  rw [← hE]
  exact (atPoint p E.instComodule v).property

/-- The compact opposite nilradical as a rational subcomodule of its parabolic. -/
def compactOppositeRadicalSubcomodule :
    letI := (O).adjoint
    TauCeti.Subcomodule ℂ B (J) :=
  subcomoduleOfAlgebraicPoints hB (O).adjoint (N)
    (fun p _ hx ↦ Q.compactOppositeRadical_atPoint_mem hC hB p hx)

/-- The rational compact Levi coaction on the compact opposite nilradical. -/
abbrev compactOppositeRadicalCoaction : TauCeti.Comodule ℂ B (N) :=
  letI := (O).adjoint
  TauCeti.Subcomodule.instComodule (Q.compactOppositeRadicalSubcomodule hC hB)

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- The quotient by the compact Levi tangent algebra, identified with the
compact opposite nilradical inside its parabolic. -/
def compactOppositeLeviQuotientRadicalEquiv : ((J) ⧸ (H).toSubmodule) ≃ₗ[ℂ] (N) :=
  Submodule.quotientEquivOfIsCompl (H).toSubmodule (N)
    (Q.isCompl_compactOppositeLevi_radical hC hB)

local notation "e" => Q.compactOppositeLeviQuotientRadicalEquiv hC hB
local notation "Cn" => Q.compactOppositeRadicalCoaction hC hB

set_option backward.isDefEq.respectTransparency false in
/-- The inverse quotient identification commutes with every algebraic compact Levi point. -/
theorem compactOppositeLeviQuotientRadicalEquiv_symm_atPoint
    (p : B →ₐ[ℂ] ℂ) (x : N) :
    (e).symm (atPoint p (Cn) x) = atPoint p (Cq) ((e).symm x) := by
  letI := (O).adjoint
  letI := Cn
  let j : Hom ℂ B (N) (J) :=
    ⟨(N).subtype, (TauCeti.Subcomodule.subtype (Q.compactOppositeRadicalSubcomodule hC hB)).map_coact⟩
  change (H).toSubmodule.mkQ ((N).subtype (atPoint p (Cn) x)) =
    atPoint p (Cq) ((H).toSubmodule.mkQ ((N).subtype x))
  have hn : (N).subtype (atPoint p (Cn) x) = atPoint p (O).adjoint ((N).subtype x) :=
    (atPoint_natural p j.toLinearMap j.map_coact x).symm
  exact (congrArg (H).toSubmodule.mkQ hn).trans
    (atPoint_quotientAdjoint (H) (O) (Q.compactOppositeLeviTangentPair hC hB)
      (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB p ((N).subtype x)).symm

/-- The actual nilradical quotient identification respects the rational
compact Levi coactions, including the determinant action they induce. -/
theorem compactOppositeLeviQuotientRadicalEquiv_colinear :
    ((e).toLinearMap.rTensor B).comp (Cq).coact = (Cn).coact.comp (e).toLinearMap := by
  apply colinear_of_algebraicPoints hB (c := Cq) (d := Cn)
  intro p x
  apply (e).symm.injective
  have h := Q.compactOppositeLeviQuotientRadicalEquiv_symm_atPoint hC hB p ((e) x)
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h.symm

end ClassicalFPP.ProperThetaStableParabolic
