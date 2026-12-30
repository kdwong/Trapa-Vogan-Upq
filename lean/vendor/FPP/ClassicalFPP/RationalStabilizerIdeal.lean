import ClassicalFPP.LeftTensorComponents

/-! The ideal of coefficients expressing that a rational coaction fixes a vector. -/

noncomputable section

open ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP

variable {A S V : Type*} [CommRing A] [Algebra ℂ A]
  [CommRing S] [Algebra ℂ S] [AddCommGroup V] [Module ℂ V]

/-- The coefficient ideal of the equation that a coaction fixes a vector. -/
def rationalStabilizerIdeal (d : V →ₗ[ℂ] V ⊗[ℂ] A) (v : V) : Ideal A :=
  Ideal.span (Set.range fun f : Module.Dual ℂ V ↦
    TensorProduct.lid ℂ A (f.rTensor A (d v - v ⊗ₜ[ℂ] (1 : A))))

/-- Coefficients on the first factor separate tensors. -/
theorem tensor_eq_of_left_components {x y : V ⊗[ℂ] S}
    (h : ∀ f : Module.Dual ℂ V, originalLeftComponent f x =
      originalLeftComponent f y) : x = y := by
  apply (TensorProduct.comm ℂ V S).injective
  apply CompactHecke.tensor_eq_of_components
  exact h

/-- A homomorphism factors through the stabilizer equations exactly when
the specialized coaction fixes the prescribed vector. -/
theorem rationalStabilizerIdeal_le_ker_iff
    (d : V →ₗ[ℂ] V ⊗[ℂ] A) (v : V) (p : A →ₐ[ℂ] S) :
    rationalStabilizerIdeal d v ≤ RingHom.ker p.toRingHom ↔
      TensorProduct.map LinearMap.id p.toLinearMap (d v) =
        v ⊗ₜ[ℂ] (1 : S) := by
  let z : V ⊗[ℂ] A := d v - v ⊗ₜ[ℂ] (1 : A)
  constructor
  · intro h
    have hz : TensorProduct.map LinearMap.id p.toLinearMap z = 0 := by
      apply tensor_eq_of_left_components
      intro f
      rw [originalLeftComponent_map, map_zero]
      have hf : TensorProduct.lid ℂ A (f.rTensor A z) ∈
          rationalStabilizerIdeal d v :=
        Ideal.subset_span ⟨f, rfl⟩
      have hp : p (TensorProduct.lid ℂ A (f.rTensor A z)) = 0 := h hf
      exact (congrArg p (originalLeftComponent_eq_lid f z)).trans hp
    have he : TensorProduct.map LinearMap.id p.toLinearMap (d v) -
        v ⊗ₜ[ℂ] (1 : S) = 0 := by
      simpa only [z, map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, map_one] using hz
    exact sub_eq_zero.mp he
  · intro h
    apply Ideal.span_le.mpr
    rintro a ⟨f, rfl⟩
    have hz : TensorProduct.map LinearMap.id p.toLinearMap z = 0 := by
      simpa only [z, map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, map_one] using sub_eq_zero.mpr h
    change p (TensorProduct.lid ℂ A (f.rTensor A z)) = 0
    exact (congrArg p (originalLeftComponent_eq_lid f z)).symm.trans
      ((originalLeftComponent_map f p.toLinearMap z).symm.trans
        ((congrArg (originalLeftComponent f) hz).trans (map_zero _)))

end ClassicalFPP
