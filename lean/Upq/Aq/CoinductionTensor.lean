import AlgebraicFPP.ParabolicInductionStage
import Upq.Aq.CompactTangent
import ClassicalFPP.LieRestrictionProjectivity
import ClassicalFPP.UnitaryBlockInduction
import ClassicalFPP.DerivedZuckermanStages
import ClassicalFPP.NormalizedCompactIntegral
import ClassicalFPP.LieRestrictionTensor
import ClassicalFPP.PairTensorAdjunction
import ClassicalFPP.PairFiniteBidual
import ClassicalFPP.ZuckermanTensorProjection

/-! # Exactness and the tensor identity before Zuckerman induction -/

noncomputable section
open ClassicalFPP CategoryTheory
open ClassicalFPP.Representations
open scoped Classical TensorProduct
namespace Upq.Aq.Parabolic
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)

open RationalCoinduction UnitaryMatrixCoordinates

abbrev restrictQ := restrictLieFunctor P.N.parabolic.incl P.N.parabolic_inclusion
  P.N.parabolic_adjoint

abbrev coinduceQ := lieCoinductionFunctor P.N.parabolic P.N.ambientPair P.N.parabolicPair
  P.N.ambient_bracket P.N.parabolic_adjoint P.N.parabolic_inclusion

abbrev adjunctionQ : P.restrictQ ⊣ P.coinduceQ :=
  lieCoinductionAdjunction P.N.parabolic P.N.ambientPair P.N.parabolicPair
    P.N.ambient_bracket P.N.parabolic_adjoint P.N.parabolic_inclusion

set_option maxHeartbeats 1000000 in
/-- Normalized averaging is available for the compact Levi, also when
coinducing from a larger parabolic. -/
theorem coinduce_epi_of_presentation (G : UnitaryPair p q)
    {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {K : GKCoordinates B l} [K.Presentation] (N : SectionFour.RelativeNormalizedInductionData G.pair K)
    (L : LieSubalgebra ℂ G.g)
    (T : GKCoordinates B L) [T.Presentation] (h : PairLieInclusion T N.ambientPair L.incl) :
    (lieCoinductionFunctor L N.ambientPair T N.ambient_bracket h.2 h.1).PreservesEpimorphisms := by
  let R := N.ambientPresentation
  let s := R.separates
  let l := CompactHecke.normalizedLeftIntegral s R.linearReductivity
  let _ := N.ambientPair.tangentImagePresentation s R.equivariance
  exact lieCoinduction_preservesEpimorphisms L N.ambientPair T
    N.ambient_bracket h.2 h.1 R.adjoint_differential
    N.ambientPair.tangentImage (N.ambientPair.tangentImagePair s R.equivariance)
    (N.ambientPair.tangentImagePair_adjoint s R.equivariance) rfl
    N.ambientPair.inclusion.surjective_rangeRestrict s l.val l.property.1 l.property.2

theorem coinduce_epi (L : LieSubalgebra ℂ G.g)
    (T : GKCoordinates P.B L) [T.Presentation] (h : PairLieInclusion T P.N.ambientPair L.incl) :
    (lieCoinductionFunctor L P.N.ambientPair T P.N.ambient_bracket h.2 h.1).PreservesEpimorphisms :=
  coinduce_epi_of_presentation G P.N L T h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem coinduce_homology (L : LieSubalgebra ℂ G.g)
    (T : GKCoordinates P.B L) [T.Presentation] (h : PairLieInclusion T P.N.ambientPair L.incl) :
    (lieCoinductionFunctor L P.N.ambientPair T P.N.ambient_bracket h.2 h.1).PreservesHomology := by
  have := (lieCoinductionAdjunction L P.N.ambientPair T P.N.ambient_bracket h.2 h.1).isRightAdjoint
  have := P.coinduce_epi L T h
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

theorem coinduceQ_epi : P.coinduceQ.PreservesEpimorphisms :=
  P.coinduce_epi _ _ ⟨P.N.parabolic_inclusion,P.N.parabolic_adjoint⟩

abbrev relativeCoinduction {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {D : GKCoordinates A g} [D.Presentation] {K : GKCoordinates B l} [K.Presentation]
    (N : SectionFour.RelativeNormalizedInductionData D K) :=
  lieCoinductionFunctor N.parabolic N.ambientPair N.parabolicPair
    N.ambient_bracket N.parabolic_adjoint N.parabolic_inclusion

theorem coinduce_exact (G : UnitaryPair p q)
    {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {K : GKCoordinates B l} [K.Presentation] (N : SectionFour.RelativeNormalizedInductionData G.pair K)
    {S : ShortComplex (Representations.{0} N.parabolicPair)}
    (h : S.ShortExact) : (S.map (relativeCoinduction N)).ShortExact := by
  have := (lieCoinductionAdjunction N.parabolic N.ambientPair N.parabolicPair N.ambient_bracket
    N.parabolic_adjoint N.parabolic_inclusion).isRightAdjoint
  have : (relativeCoinduction N).PreservesEpimorphisms :=
    coinduce_epi_of_presentation G N _ _ ⟨N.parabolic_inclusion,N.parabolic_adjoint⟩
  have := h.mono_f
  have := h.epi_g
  exact {
    exact := h.exact.map_of_mono_of_preservesKernel (relativeCoinduction N) h.mono_f inferInstance
    mono_f := (inferInstance : Mono ((relativeCoinduction N).map S.f))
    epi_g := (inferInstance : Epi ((relativeCoinduction N).map S.g)) }

theorem coinduceQ_exact {S : ShortComplex (Representations.{0} P.N.parabolicPair)}
    (h : S.ShortExact) : (S.map P.coinduceQ).ShortExact :=
  coinduce_exact G P.N h

variable (W : Representations.{0} P.N.ambientPair) [FiniteDimensional ℂ W.V]

local instance restrictQ_finite : FiniteDimensional ℂ (P.restrictQ.obj W).V :=
  inferInstanceAs (FiniteDimensional ℂ W.V)

abbrev dualTensorQ :=
  tensorRight (finiteDualModule P.N.ambientPresentation.separates (P.restrictQ.obj W))
    P.N.ambientPresentation.separates

set_option maxHeartbeats 900000 in
/-- The projection formula is the right adjoint of the tensor identity
for restriction of the Lie algebra action. -/
def coinduceQ_tensor : P.coinduceQ ⋙
    tensorRight (finiteDualModule P.N.ambientPresentation.separates W)
      P.N.ambientPresentation.separates ≅ P.dualTensorQ W ⋙ P.coinduceQ := by
  let s := P.N.ambientPresentation.separates
  let a := (tensorDualAdjunction s W).comp P.adjunctionQ
  let b := P.adjunctionQ.comp (tensorDualAdjunction s (P.restrictQ.obj W))
  exact (a.ofNatIsoLeft (restrictLieTensorIso P.N.parabolic.incl P.N.parabolic_inclusion
    P.N.parabolic_adjoint s W)).rightAdjointUniq b

end Upq.Aq.Parabolic
end
