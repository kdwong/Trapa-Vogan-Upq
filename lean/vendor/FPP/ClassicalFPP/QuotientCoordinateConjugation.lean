import ClassicalFPP.CoordinateConjugation

noncomputable section

open scoped ComplexConjugate TensorProduct

namespace ClassicalFPP.CoordinateConjugation

variable {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  (γ : CoordinateConjugation A) (r : A →ₐc[ℂ] B)
  (hr : Function.Surjective r) (hker : ∀ a, r a = 0 → r (γ.equiv a) = 0)

private def ringHom : A →+* A where
  toFun := γ.equiv
  map_one' := γ.map_one
  map_mul' := γ.map_mul
  map_add' := γ.equiv.map_add
  map_zero' := γ.equiv.map_zero

private def quotientRingHom : B →+* B :=
  r.toAlgHom.toRingHom.liftOfSurjective hr
    ⟨r.toAlgHom.toRingHom.comp γ.ringHom, fun _ h ↦ hker _ h⟩

private theorem quotientRingHom_apply (a : A) :
    quotientRingHom γ r hr hker (r a) = r (γ.equiv a) :=
  RingHom.liftOfSurjective_comp_apply r.toAlgHom.toRingHom hr _ a

private theorem quotientRingHom_involutive : Function.Involutive (quotientRingHom γ r hr hker) := by
  intro b
  obtain ⟨a, rfl⟩ := hr b
  rw [quotientRingHom_apply, quotientRingHom_apply, γ.involutive a]

private def quotientEquiv : B ≃ₛₗ[starRingEnd ℂ] B where
  toEquiv := (quotientRingHom_involutive γ r hr hker).toPerm
  map_add' := (quotientRingHom γ r hr hker).map_add
  map_smul' z b := by
    obtain ⟨a, rfl⟩ := hr b
    change quotientRingHom γ r hr hker (z • r a) =
      conj z • quotientRingHom γ r hr hker (r a)
    rw [← show r (z • a) = z • r a from r.toAlgHom.toLinearMap.map_smul z a,
      quotientRingHom_apply, quotientRingHom_apply, map_smulₛₗ]
    exact r.toAlgHom.toLinearMap.map_smul (conj z) (γ.equiv a)

private theorem quotientEquiv_apply (a : A) :
    quotientEquiv γ r hr hker (r a) = r (γ.equiv a) :=
  quotientRingHom_apply γ r hr hker a

/-- A conjugation descends along a quotient of coordinate Hopf algebras when its kernel is stable. -/
def quotient : CoordinateConjugation B where
  equiv := quotientEquiv γ r hr hker
  involutive := quotientRingHom_involutive γ r hr hker
  map_one := (quotientRingHom γ r hr hker).map_one
  map_mul := (quotientRingHom γ r hr hker).map_mul
  counit := by
    intro b
    obtain ⟨a, rfl⟩ := hr b
    rw [quotientEquiv_apply, CoalgHomClass.counit_comp_apply r, CoalgHomClass.counit_comp_apply r, γ.counit]
  comul := by
    intro b
    obtain ⟨a, rfl⟩ := hr b
    rw [quotientEquiv_apply, ← CoalgHomClass.map_comp_comul_apply r,
      ← CoalgHomClass.map_comp_comul_apply r, γ.comul]
    generalize Coalgebra.comul (R := ℂ) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul x y =>
      simp only [TensorProduct.congr_tmul, TensorProduct.map_tmul]
      change r (γ.equiv x) ⊗ₜ[ℂ] r (γ.equiv y) =
        quotientEquiv γ r hr hker (r x) ⊗ₜ[ℂ] quotientEquiv γ r hr hker (r y)
      rw [quotientEquiv_apply, quotientEquiv_apply]

@[simp] theorem quotient_apply (a : A) :
    (quotient γ r hr hker).equiv (r a) = r (γ.equiv a) :=
  quotientEquiv_apply γ r hr hker a

end ClassicalFPP.CoordinateConjugation

