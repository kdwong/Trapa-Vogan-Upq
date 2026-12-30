import AlgebraicFPP.Symplectic.ClosedSubpairs

/-! Nested compact restrictions and inclusions of Lie subalgebras. -/

noncomputable section
open WithConv ClassicalFPP.RationalComodule ClassicalFPP.ReductiveGrading ClassicalFPP.ABPTV
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    {P : GKCoordinates A g} {Q : GKCoordinates B g}

variable {U V : LieSubalgebra ℂ g} {L : GKCoordinates A U}
    {L' : GKCoordinates A V} {N : GKCoordinates B U}

/-- The inclusion of nested Lie subalgebras is equivariant for the
compact action if their inclusions into the same ambient pair are. -/
theorem inclusion_nested [R : P.Presentation] (h : U ≤ V)
    (hu : PairLieInclusion L P U.incl) (hv : PairLieInclusion L' P V.incl) :
    PairLieInclusion L L' (LieSubalgebra.inclusion h) := by
  constructor
  · apply DFunLike.ext
    intro Y
    exact Subtype.ext ((DFunLike.congr_fun hu.1 Y).trans (DFunLike.congr_fun hv.1 Y).symm)
  apply colinear_of_algebraicPoints R.separates
  intro k x
  apply Subtype.ext
  have h₁ := hu.point k x
  have h₂ := hv.point k (LieSubalgebra.inclusion h x)
  exact h₁.trans h₂.symm

/-- Compact restriction of a commuting square for a Lie inclusion. -/
theorem restrict_inclusion [S : Q.Presentation] {f : A →ₐc[ℂ] B}
    (hP : PairCompactRestriction P Q f) (hL : PairCompactRestriction L N f)
    (hu : PairLieInclusion L P U.incl) : PairLieInclusion N Q U.incl := by
  constructor
  · apply DFunLike.ext
    intro Y
    change U.incl (N.inclusion Y) = Q.inclusion Y
    rw [← hL.inclusion,← hP.inclusion]
    exact DFunLike.congr_fun hu.1 _
  apply colinear_of_algebraicPoints S.separates
  intro k x
  let p := toConv k
  change U.incl (atPoint p.ofConv N.adjoint x) = atPoint p.ofConv Q.adjoint (U.incl x)
  rw [hP.point,hL.point,hu.point]

theorem PairLieInclusion.trans {l : Type} [LieRing l] [LieAlgebra ℂ l]
    {O : GKCoordinates A l} {M : GKCoordinates A h} {i : h →ₗ⁅ℂ⁆ g} {j : l →ₗ⁅ℂ⁆ h}
    [R : P.Presentation]
    (h₁ : PairLieInclusion O M j) (h₂ : PairLieInclusion M P i) :
    PairLieInclusion O P (i.comp j) := by
  constructor
  · apply DFunLike.ext
    intro Y
    exact (congrArg i (DFunLike.congr_fun h₁.1 Y)).trans (DFunLike.congr_fun h₂.1 Y)
  apply colinear_of_algebraicPoints R.separates
  intro k x
  exact (congrArg i (h₁.point k x)).trans (h₂.point k (j x))

theorem PairLieInclusion.contains {Y : AlgebraicGroupLieAlgebra ℂ A}
    (hu : PairLieInclusion L P U.incl) : P.inclusion Y ∈ U :=
  (StableLie.of_inclusion L hu).contains Y

end ClassicalFPP.UnitaryMatrixCoordinates
