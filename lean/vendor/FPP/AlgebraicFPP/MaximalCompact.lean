import AlgebraicFPP.CompactPair
import AlgebraicFPP.Symplectic.RealCompact

/-! The topology of the maximal compact subgroup in affine coordinates. -/
noncomputable section

open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open Langlands.RealCoveringGroups WithConv
open scoped CategoryTheory.MonObj TensorProduct
namespace ClassicalFPP.ClassicalLinearRealGroup
open RationalComodule
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing K] [HopfAlgebra ℝ K]
local notation "G" => Spec (CommRingCat.of K)
local notation "K₀" => Langlands.AlgebraicGeometry.points ℝ G ℝ
local notation "ε" => (Spec.mapMulEquiv (R := ℝ) (S := K) (T := ℝ)).symm

private local instance : TopologicalSpace K₀ := realPointsTopology G

/-- A surjection on coordinate algebras induces a homeomorphism onto the
image of the real points. In particular the topology used in the definition
of a maximal compact subgroup gives a connected compact group of real points. -/
theorem IsMaximalCompact.real_points {r : A →ₐc[ℝ] K} (h : IsMaximalCompact r)
    (hr : Function.Surjective r) :
    CompactSpace K₀ ∧ ConnectedSpace K₀ := by
  classical
  let E := Set.range (fun k : K →ₐ[ℝ] ℝ ↦ toConv (k.comp r.toAlgHom))
  let X := pointSet E
  letI : CompactSpace X := isCompact_iff_compactSpace.mp h.1
  letI : ConnectedSpace X := isConnected_iff_connectedSpace.mp h.2.1
  have lift (x : X) : ∃ p : K₀, ∀ a : A, (ε p) (r a) = x.val a := by
    obtain ⟨y,⟨k,rfl⟩,he⟩ := x.property
    refine ⟨(ε).symm (toConv k), fun a ↦ ?_⟩
    rw [MulEquiv.apply_symm_apply]
    exact congrFun he a
  choose u hu using lift
  have hc : Continuous u := by
    apply (continuous_realPoints_iff G u).mpr
    intro f
    obtain ⟨a,ha⟩ := hr ((Scheme.ΓSpecIso (.of K)).hom f)
    have ht : Continuous fun x : X ↦ x.val a := (continuous_apply a).comp continuous_subtype_val
    convert ht using 1
    ext x
    have hv := spec_coordinate_eq_evaluation K (u x) ((Scheme.ΓSpecIso (.of K)).hom f)
    simp only [Iso.hom_inv_id_apply] at hv
    rw [← hv, ← ha]
    exact hu x a
  have hs : Function.Surjective u := by
    intro p
    let x : X := ⟨fun a ↦ (ε p) (r a), toConv ((ε p).ofConv.comp r.toAlgHom),
      ⟨(ε p).ofConv, rfl⟩, rfl⟩
    refine ⟨x, (ε).injective ?_⟩
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro k
    obtain ⟨a,rfl⟩ := hr k
    exact hu x a
  exact ⟨Function.Surjective.compactSpace hc hs, hs.connectedSpace hc⟩

/-- When the regular functions are determined by the real compact group,
the compact averaging construction applies to that group itself. -/
def IsMaximalCompact.realization {r : A →ₐc[ℝ] K} (h : IsMaximalCompact r)
    (hr : Function.Surjective r)
    (hd : SeparatingPointFamily (fun k : K →ₐ[ℝ] ℝ ↦ complexPoint K k)) :
    ABPTV.CompactRealization K :=
  ABPTV.CompactRealization.ofRealPoints K (h.real_points hr).1 hd

end ClassicalFPP.ClassicalLinearRealGroup
