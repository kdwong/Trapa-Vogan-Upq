import ClassicalFPP.FiniteCoefficientAdjoint
import ClassicalFPP.SemisimpleTangentCharacters
import ClassicalFPP.RationalComoduleProduct
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import ClassicalFPP.BlockTangentComplement
import ClassicalFPP.AffineSubgroupProductConnected
import ClassicalFPP.RationalVectorStabilizerHopf

/-! Connectedness of the centralizer of a compact semisimple grading. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

/-- The finite-type connectedness assertion for the centralizer of
a semisimple tangent. The equations of the centralizer are specified
by their complex solutions in a tangent-faithful rational representation. -/
def FiniteSemisimpleCentralizerConnected : Prop :=
  ∀ (B W : Type u) [CommRing B] [HopfAlgebra ℂ B] [Algebra.FiniteType ℂ B]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
    (∀ a : B, a * a = a → a = 0 ∨ a = 1) →
    ∀ (d : TauCeti.Comodule ℂ B W) (t : AlgebraicGroupLieAlgebra ℂ B)
      (J : TauCeti.HopfIdeal ℂ B),
      letI := d
      Function.Injective (lieAction (B := B) W) →
      (⨆ a : ℂ, (lieAction W t).eigenspace a) = ⊤ →
      (∀ p : B →ₐ[ℂ] ℂ, J.toIdeal ≤ RingHom.ker p.toRingHom ↔
        Commute (atPoint p d) (lieAction W t)) →
      ∀ x : B ⧸ J.toIdeal, x * x = x → x = 0 ∨ x = 1

open Langlands.AlgebraicGeometry

/-- The centralizer of a semisimple tangent in a connected complex
affine algebraic group of finite type is connected. -/
theorem finiteSemisimpleCentralizerConnected : FiniteSemisimpleCentralizerConnected.{u} := by
  intro A V _ _ _ _ _ _ hA d D J
  intro hd hD hJ
  classical
  letI := d
  obtain ⟨N, n, b, w, hb, hw⟩ := exists_faithful_eigenbasis D hd hD
  letI := N.instComodule
  have hb' := lieAction_injective_of_surjective_coordinate b hb
  have hJ' (p : A →ₐ[ℂ] ℂ) : J.toIdeal ≤ RingHom.ker p.toRingHom ↔
      Commute (atPoint p N.instComodule) (lieAction N D) := by
    rw [hJ p, commute_atPoint_lieAction_iff d (toConv p) D hd,
      commute_atPoint_lieAction_iff N.instComodule (toConv p) D hb']
  have hD' : (⨆ a : ℂ, Module.End.eigenspace D.val.toLinearMap a) = ⊤ :=
    regular_eigenspaces_span_of_detecting_representation D hd hD
  obtain ⟨z, hz⟩ := exists_separating_realPart w
  let l (i : Fin n) := (z * w i).re
  let I := blockUnitriangularHopfIdeal (B := A) b (OrderDual.toDual ∘ l)
  let K := blockTriangularHopfIdeal (B := A) b l
  let B := A ⧸ I.toIdeal
  let C := A ⧸ K.toIdeal
  let r : A →ₐc[ℂ] B := Bialgebra.Quotient.mkBialgHom I.toIdeal
  let s : A →ₐc[ℂ] C := Bialgebra.Quotient.mkBialgHom K.toIdeal
  have hr : Function.Surjective r := Ideal.Quotient.mk_surjective
  have hs : Function.Surjective s := Ideal.Quotient.mk_surjective
  letI : Algebra.FiniteType ℂ B := Algebra.FiniteType.of_surjective r.toAlgHom hr
  letI : Algebra.FiniteType ℂ C := Algebra.FiniteType.of_surjective s.toAlgHom hs
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  letI : FiniteDimensional ℂ (hopfAugmentationIdeal ℂ A).Cotangent :=
    finiteDimensional_cotangent_of_noetherian
  letI : IsReduced A := isReduced_hopf_overComplex
  letI : IsDomain A := isDomain_of_connected_reduced_hopf (K := ℂ) hA
  have hmul := subgroupProductCoordinate_injective_of_tangent_isCompl hA r s hr hs
    (blockSubgroups_tangent_isCompl b hb D w hw z)
  have htriv (F : Type u) [Field F] [Algebra ℂ F] (p : B →ₐ[ℂ] F) (q : C →ₐ[ℂ] F)
      (h : p.comp r.toAlgHom = q.comp s.toAlgHom) :
      p.comp r.toAlgHom = (Algebra.ofId ℂ F).comp (Bialgebra.counitAlgHom ℂ A) := by
    let l' : Fin n → ULift.{u} ℝ := fun i ↦ ⟨l i⟩
    refine blockSubgroups_intersection_is_identity l' b hb (p.comp r.toAlgHom) ?_ ?_
    · rw [h]
      intro x hx
      change q (s x) = 0
      rw [show s x = 0 from Ideal.Quotient.eq_zero_iff_mem (I := K.toIdeal) |>.mpr hx, map_zero]
    · intro x hx
      change p (r x) = 0
      rw [show r x = 0 from Ideal.Quotient.eq_zero_iff_mem (I := I.toIdeal) |>.mpr hx, map_zero]
  have hC := idempotent_trivial_of_dominant_subgroup_product r s hr hs hmul htriv
  obtain ⟨p, q, _, hpq, _⟩ :=
    exists_blockTriangularSpecialization_section b D hD' w hw hb z hz J hJ'
  intro x hx
  have hqx : q x * q x = q x := by rw [← map_mul, hx]
  rcases hC (q x) hqx with h | h
  · apply Or.inl
    have e := congrArg p h
    change (p.comp q) x = p 0 at e
    rw [hpq, AlgHom.id_apply, map_zero] at e
    exact e
  · apply Or.inr
    have e := congrArg p h
    change (p.comp q) x = p 1 at e
    rw [hpq, AlgHom.id_apply, map_one] at e
    exact e

namespace BottomLayerCartan

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- A semisimple element of the compact Lie algebra has connected stabilizer.
No compact Cartan or initial choice of parabolic is needed. -/
theorem compactGrading_connected_of_finiteCentralizers
    (hfinite : FiniteSemisimpleCentralizerConnected.{0})
    (hK : ∀ x : ℂ ⊗[ℝ] A₀, x * x = x → x = 0 ∨ x = 1)
    (H : 𝔤) (hk : H ∈ P.k) (hs : (ad ℂ 𝔤 H).IsSemisimple) :
    ∀ x : rationalStabilizerCoordinate P.adjoint H, x * x = x → x = 0 ∨ x = 1 := by
  let t := P.compactTangentEquiv ⟨H,hk⟩
  have hH : P.inclusion t = H := P.compactTangentEquiv_inclusion _
  apply rationalStabilizer_connected_of_finiteCoefficients P.adjoint H hK
  intro F _ _ _ i hi hF d hd
  letI := d
  let e := P.finiteAdjointTangentEquiv i d hd hi hK hF
  have hinj := P.finiteAdjoint_lieAction_injective i d hd hi hK hF
  have hsem : (⨆ a : ℂ, (lieAction 𝔤 (e t)).eigenspace a) = ⊤ := by
    rw [P.finiteAdjoint_differential_of_tangent i d hd hi hK hF,
      e.symm_apply_apply, hH]
    exact hs.iSup_eigenspace_eq_top
  let W := Fin (Module.finrank ℂ 𝔤) → ℂ
  let b : W ≃ₗ[ℂ] 𝔤 := (Module.finBasis ℂ 𝔤).equivFun.symm
  let c : TauCeti.Comodule ℂ F W := transport d b
  letI := c
  let j : Hom ℂ F W 𝔤 := transportHom d b
  have hdif (s : AlgebraicGroupLieAlgebra ℂ F) (w : W) :
      b (lieAction W s w) = lieAction 𝔤 s (b w) :=
    (differential_natural s j w).symm
  have hc : Function.Injective (lieAction (B := F) W) := by
    intro s s' h
    apply hinj
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := b.surjective x
    exact (hdif s w).symm.trans
      ((congrArg b (LinearMap.congr_fun h w)).trans (hdif s' w))
  have hmap (z : ℂ) :
      ((lieAction W (e t)).eigenspace z).map b.toLinearMap =
        (lieAction 𝔤 (e t)).eigenspace z := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      exact (hdif (e t) w).symm.trans
        ((congrArg b (Module.End.mem_eigenspace_iff.mp hw)).trans (b.map_smul z w))
    · intro hx
      obtain ⟨w, rfl⟩ := b.surjective x
      refine ⟨w, Module.End.mem_eigenspace_iff.mpr (b.injective ?_), rfl⟩
      exact (hdif (e t) w).trans
        ((Module.End.mem_eigenspace_iff.mp hx).trans (b.map_smul z w).symm)
  have hcsem : (⨆ z : ℂ, (lieAction W (e t)).eigenspace z) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := b.toLinearMap) b.injective
    simp only [Submodule.map_iSup, hmap, hsem, Submodule.map_top,
      LinearMap.range_eq_top.mpr b.surjective]
  apply hfinite F W hF c (e t) (rationalStabilizerHopfIdeal d H) hc hcsem
  intro p
  rw [rationalStabilizerHopfIdeal_toIdeal, rationalStabilizerIdeal_le_ker_iff_atPoint, ← hH]
  exact P.finiteAdjoint_stabilizes_iff_commute i d hd hi hK hF
    c hc t (toConv p)

end BottomLayerCartan
end ClassicalFPP
