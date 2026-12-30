import ClassicalFPP.RelativePairCoefficientCochainMap
import SharedGK.Modules.Basic

/-! Detection of a nonzero relative cohomology class by cochain evaluation. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 640000

namespace ClassicalFPP
open Representations
namespace LieCochain

/-- If the target has no cochains immediately below degree $n$, a
nonzero cohomology class killed by a morphism gives a nonzero cochain
in the kernel of its component in degree $n$. -/
theorem cochain_kernel_of_class
    {K L : CochainComplex (ModuleCat.{0} ℂ) ℕ} (f : K ⟶ L) (n : ℕ)
    (hprev : ∀ i, i + 1 = n → ∀ y : L.X i, y = 0)
    (x : K.homology n) (hx : x ≠ 0) (hf : HomologicalComplex.homologyMap f n x = 0) :
    ∃ z : K.X n, z ≠ 0 ∧ f.f n z = 0 := by
  have hd : L.d (n - 1) n = 0 := by
    by_cases hn : n = 0
    · rw [hn]
      exact L.shape _ _ (by simp)
    letI : Subsingleton (L.X (n - 1)) :=
      ⟨fun u v ↦ (hprev _ (by omega) u).trans (hprev _ (by omega) v).symm⟩
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  have hindex : (ComplexShape.up ℕ).prev n = n - 1 := by
    cases n with
    | zero => exact CochainComplex.prev_nat_zero
    | succ i => exact CochainComplex.prev_nat_succ i
  letI := L.isIso_homologyπ (n - 1) n hindex hd
  obtain ⟨y,rfl⟩ := ((ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance) x
  have hy : y ≠ 0 := fun h ↦ hx (by rw [h,map_zero])
  have hz : HomologicalComplex.cyclesMap f n y = 0 := by
    apply (ModuleCat.mono_iff_injective (L.homologyπ n)).mp inferInstance
    rw [map_zero]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality f n)) y).symm.trans hf
  refine ⟨K.iCycles n y,?_,?_⟩
  · exact fun h ↦ hy (((ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance)
      (h.trans (map_zero _).symm))
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i f n)) y).symm.trans
        ((congrArg (fun a ↦ L.iCycles n a) hz).trans (map_zero _))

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
  (hQ : Function.Surjective Q.inclusion) {Y Y' : Representations.{u} P} (f : Y ⟶ Y')

local notation "e" => relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y

/-- A coefficient map that annihilates a relative cochain annihilates
its value on every exterior vector of the compact quotient. -/
theorem relative_map_zero_eval (n : ℕ)
    (z : relativePairCochains H P Q hP hi hB hinc hder Y n)
    (hz : relativePairCoefficientMap H P Q hP hi hB hinc hder hQ f n z = 0)
    (w : (relativeExteriorGKModule H P Q hP hi hB hinc hder n).V) :
    linearMap f (((e n).symm z) w) = 0 := by
  let W := relativeExteriorGKModule H P Q hP hi hB hinc hder n
  letI := W.coaction
  letI := Y.coaction
  let a := (e n).symm z
  have ha : e n a = z := (e n).apply_symm_apply _
  have h : (linearMap f).comp a.toLinearMap = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    choose x hx using fun i ↦ H.toSubmodule.mkQ_surjective (v i)
    have hv : (fun i ↦ H.toSubmodule.mkQ (x i)) = v := funext hx
    have hx' := relativePairCoefficientMap_apply H P Q hP hi hB hinc hder hQ f n z x
    rw [hz,← ha] at hx'
    change linearMap f (a (exteriorPower.ιMulti ℂ n v)) = 0
    rw [← hv]
    exact hx'.symm
  exact LinearMap.congr_fun h w

end LieCochain

end ClassicalFPP
