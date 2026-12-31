import Upq.Aq.CompactTangent
import ClassicalFPP.LieRestrictionProjectivity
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

open RationalCoinduction

abbrev restrictQ := restrictLieFunctor P.N.parabolic.incl P.N.parabolic_inclusion
  P.N.parabolic_adjoint

abbrev coinduceQ := lieCoinductionFunctor P.N.parabolic P.N.ambientPair P.N.parabolicPair
  P.N.ambient_bracket P.N.parabolic_adjoint P.N.parabolic_inclusion

abbrev adjunctionQ : P.restrictQ ⊣ P.coinduceQ :=
  lieCoinductionAdjunction P.N.parabolic P.N.ambientPair P.N.parabolicPair
    P.N.ambient_bracket P.N.parabolic_adjoint P.N.parabolic_inclusion

set_option maxHeartbeats 1000000 in
/-- For the actual block Levi, normalized averaging is provided by
linear reductivity of its coordinate algebra. -/
theorem coinduceQ_epi : P.coinduceQ.PreservesEpimorphisms := by
  let R := P.N.ambientPresentation
  let s := R.separates
  let l := CompactHecke.normalizedLeftIntegral s P.realized.reductive
  let _ := P.N.ambientPair.tangentImagePresentation s R.equivariance
  exact lieCoinduction_preservesEpimorphisms P.N.parabolic P.N.ambientPair P.N.parabolicPair
    P.N.ambient_bracket P.N.parabolic_adjoint P.N.parabolic_inclusion R.adjoint_differential
    P.N.ambientPair.tangentImage (P.N.ambientPair.tangentImagePair s R.equivariance)
    (P.N.ambientPair.tangentImagePair_adjoint s R.equivariance) rfl
    P.N.ambientPair.inclusion.surjective_rangeRestrict s l.val l.property.1 l.property.2

theorem coinduceQ_exact {S : ShortComplex (Representations.{0} P.N.parabolicPair)}
    (h : S.ShortExact) : (S.map P.coinduceQ).ShortExact := by
  have := P.adjunctionQ.isRightAdjoint
  have := P.coinduceQ_epi
  have := h.mono_f
  have := h.epi_g
  exact {
    exact := h.exact.map_of_mono_of_preservesKernel P.coinduceQ h.mono_f inferInstance
    mono_f := (inferInstance : Mono (P.coinduceQ.map S.f))
    epi_g := (inferInstance : Epi (P.coinduceQ.map S.g)) }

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
