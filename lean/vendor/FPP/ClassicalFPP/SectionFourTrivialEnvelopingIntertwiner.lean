import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

noncomputable section

open UniversalEnvelopingAlgebra

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A linear intertwiner of Lie actions intertwines their
extensions to the universal enveloping algebra. -/
theorem intertwines_enveloping_lift
    {R g V W : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (a : g →ₗ⁅R⁆ Module.End R V) (b : g →ₗ⁅R⁆ Module.End R W)
    (f : V →ₗ[R] W) (hf : ∀ X x, f (a X x) = b X (f x))
    (D : UniversalEnvelopingAlgebra R g) (x : V) :
    f (lift R a D x) = lift R b D (f x) := by
  induction D using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing x with
  | «ι» X => simpa only [lift_ι_apply] using hf X x
  | algebraMap c =>
    simp only [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, map_smul, map_one]
  | add D E hD hE => simp only [map_add, LinearMap.add_apply, hD, hE]
  | mul D E hD hE => simp only [map_mul, Module.End.mul_apply, hD, hE]

end ClassicalFPP.SectionThree
