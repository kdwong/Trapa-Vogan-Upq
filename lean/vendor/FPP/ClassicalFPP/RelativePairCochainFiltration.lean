import ClassicalFPP.LieCochainFiltration
import ClassicalFPP.RelativePairCohomology

noncomputable section

open CategoryTheory TauCeti.Comodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (Y : Representations.{u} P) (L : LieSubalgebra ℂ g)

local notation "C" => relativePairCochains H P Q hP hi hB hinc hder Y

/-- The transverse filtration on the cochains of the algebraic pair. -/
def relativePairCochainFiltration (n p : ℕ) : Submodule ℂ (C n) :=
  (transverseCochainFiltration L.toSubmodule n p).comap (C n).subtype

variable (hQ : Function.Surjective Q.inclusion)

set_option maxHeartbeats 800000 in
/-- The actual relative coboundary preserves the filtration for every Lie subalgebra. -/
theorem relativePairCochainDifferential_mem_filtration (n p : ℕ) {f : C n}
    (hf : f ∈ relativePairCochainFiltration H P Q hP hi hB hinc hder Y L n p) :
    relativePairCochainDifferential H P Q hP hi hB hinc hder Y hQ n f ∈
      relativePairCochainFiltration H P Q hP hi hB hinc hder Y L (n + 1) p := by
  change differential Y.action.toLinearMap (LieAlgebra.ad ℂ g).toLinearMap n f.val ∈
    transverseCochainFiltration L.toSubmodule (n + 1) p
  exact differential_mem_transverseCochainFiltration L.toSubmodule Y.action.toLinearMap
    (LieAlgebra.ad ℂ g).toLinearMap (fun x y ↦ (lie_skew y x).symm)
    (fun hx hy ↦ L.lie_mem hx hy) hf

end ClassicalFPP.LieCochain
