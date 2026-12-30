import SharedGK.Modules.Basic
import Mathlib.RingTheory.Bialgebra.Convolution

noncomputable section
open WithConv

namespace ClassicalFPP

/-- The homomorphism on points induced by a homomorphism of bialgebras. -/
def pointPullback {k C D F : Type*} [CommRing k] [CommRing C] [Bialgebra k C]
    [CommRing D] [Bialgebra k D] [CommRing F] [Algebra k F] (r : C →ₐc[k] D) :
    WithConv (D →ₐ[k] F) →* WithConv (C →ₐ[k] F) where
  toFun p := toConv (p.ofConv.comp r.toAlgHom)
  map_one' := by
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    change algebraMap k F (Coalgebra.counit (R := k) (r x)) =
      algebraMap k F (Coalgebra.counit (R := k) x)
    rw [CoalgHomClass.counit_comp_apply r]
  map_mul' p q := congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib p q r)

end ClassicalFPP
