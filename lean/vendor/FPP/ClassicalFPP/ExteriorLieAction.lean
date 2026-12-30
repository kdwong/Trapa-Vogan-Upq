import ClassicalFPP.ExteriorActionProduct
import ClassicalFPP.RelativeChainCoordinates
import Mathlib.Algebra.Lie.OfAssociative

noncomputable section

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

private abbrev exteriorOne (w : W) : ⋀[ℂ]^1 W :=
  exteriorPower.ιMulti ℂ 1 (fun _ ↦ w)

private theorem exteriorAction_one (D : Module.End ℂ W) (w : W) :
    exteriorAction D 1 (exteriorOne w) = exteriorOne (D w) := by
  rw [exteriorOne, exteriorAction_apply, Fin.sum_univ_one]
  congr 1
  funext i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  exact Function.update_self _ _ _

private theorem exteriorAction_commutator (D E : Module.End ℂ W) (n : ℕ) :
    exteriorAction (D * E - E * D) n =
      exteriorAction D n * exteriorAction E n - exteriorAction E n * exteriorAction D n := by
  apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ n W)
  rintro _ ⟨v, rfl⟩
  change exteriorAction (D * E - E * D) n (exteriorPower.ιMulti ℂ n v) =
    exteriorAction D n (exteriorAction E n (exteriorPower.ιMulti ℂ n v)) -
      exteriorAction E n (exteriorAction D n (exteriorPower.ιMulti ℂ n v))
  induction n with
  | zero =>
    have hz (F : Module.End ℂ W) :
        exteriorAction F 0 (exteriorPower.ιMulti ℂ 0 v) = 0 := by
      simp only [exteriorAction_apply, Finset.univ_eq_empty, Finset.sum_empty]
    rw [hz, hz, hz, map_zero, map_zero, sub_zero]
  | succ n ih =>
    let x := exteriorPower.ιMulti ℂ n (Fin.init v)
    let w := v (Fin.last n)
    let y := exteriorOne w
    have hxy : wedgeProduct x y = exteriorPower.ιMulti ℂ (n + 1) v := by
      apply Subtype.ext
      simp only [x, y, w, exteriorOne, wedgeProduct_coe, exteriorPower.ιMulti_apply_coe]
      rw [ExteriorAlgebra.ιMulti_mul_ιMulti, Fin.append_right_eq_snoc, Fin.snoc_init_self]
    rw [← hxy]
    simp only [exteriorAction_wedgeProduct, map_add]
    have hx : exteriorAction (D * E - E * D) n x =
        exteriorAction D n (exteriorAction E n x) - exteriorAction E n (exteriorAction D n x) :=
      ih (Fin.init v)
    have hy : exteriorAction (D * E - E * D) 1 y =
        exteriorAction D 1 (exteriorAction E 1 y) - exteriorAction E 1 (exteriorAction D 1 y) := by
      simp only [y, exteriorAction_one, LinearMap.sub_apply, Module.End.mul_apply]
      exact (exteriorPower.oneEquiv ℂ W).symm.map_sub _ _
    rw [hx, hy]
    simp only [map_sub, LinearMap.sub_apply]
    abel

/-- Endomorphisms act on exterior powers by a Lie algebra homomorphism. -/
def exteriorActionLieHom (n : ℕ) : Module.End ℂ W →ₗ⁅ℂ⁆ Module.End ℂ (⋀[ℂ]^n W) where
  toFun D := exteriorAction D n
  map_add' D E := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ n W)
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.add_apply, exteriorAction_apply, AlternatingMap.map_update_add, Finset.sum_add_distrib]
  map_smul' c D := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ n W)
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.smul_apply, exteriorAction_apply, AlternatingMap.map_update_smul, Finset.smul_sum, RingHom.id_apply]
  map_lie' {D E} := by
    simp only [Ring.lie_def]
    exact exteriorAction_commutator D E n

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] (H : LieSubalgebra ℂ g)

private abbrev adjointBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap

private theorem bracket_mem_subalgebra (x y : H) :
    adjointBracket (x : g) (y : g) ∈ H.toSubmodule :=
  H.lie_mem x.property y.property

/-- The adjoint action of the smaller Lie algebra on the quotient vector space. -/
def quotientAdjointLieHom : H →ₗ⁅ℂ⁆ Module.End ℂ (g ⧸ H.toSubmodule) where
  toFun := quotientAdjoint H.toSubmodule adjointBracket (bracket_mem_subalgebra H)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := H.toSubmodule.mkQ_surjective v
    simp only [LinearMap.add_apply, quotientAdjoint_mkQ]
    change H.toSubmodule.mkQ (adjointBracket ((x : g) + (y : g)) w) = _
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := H.toSubmodule.mkQ_surjective v
    simp only [LinearMap.smul_apply, quotientAdjoint_mkQ, RingHom.id_apply]
    change H.toSubmodule.mkQ (adjointBracket (c • (x : g)) w) = _
    rw [map_smul, LinearMap.smul_apply, map_smul]
  map_lie' {x y} := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := H.toSubmodule.mkQ_surjective v
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, quotientAdjoint_mkQ]
    rw [← map_sub]
    exact congrArg H.toSubmodule.mkQ (eq_sub_of_add_eq (leibniz_lie (x : g) (y : g) w).symm)

/-- The smaller Lie algebra acts on every exterior power of the quotient. -/
def relativeExteriorAction (n : ℕ) :
    H →ₗ⁅ℂ⁆ Module.End ℂ (⋀[ℂ]^n (g ⧸ H.toSubmodule)) :=
  (exteriorActionLieHom n).comp (quotientAdjointLieHom H)

end ClassicalFPP.LieCochain
