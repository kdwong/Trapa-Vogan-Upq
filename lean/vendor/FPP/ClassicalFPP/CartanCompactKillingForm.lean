import ClassicalFPP.ClassicalGroup
import ClassicalFPP.AdjointTrace

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.CartanPair

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "κ" => killingForm ℂ 𝔤

private abbrev complexThetaHom : 𝔤 →ₗ⁅ℂ⁆ 𝔤 :=
  complexificationLieHom P.theta.toLieHom

local notation "θ₀" => P.complexThetaHom

private theorem complexThetaHom_tmul (r : ℂ) (x : g₀) :
    (θ₀) (r ⊗ₜ[ℝ] x) = r ⊗ₜ[ℝ] P.theta x :=
  LinearMap.baseChange_tmul P.theta.toLinearMap r x

private theorem complexThetaHom_involutive : Function.Involutive (θ₀) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c x => rw [P.complexThetaHom_tmul, P.complexThetaHom_tmul, P.isCartan.1 x]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private def complexTheta : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 :=
  LieEquiv.ofBijective (θ₀) P.complexThetaHom_involutive.bijective

private theorem complexTheta_fixed {x : 𝔤} (hx : x ∈ P.k) :
    P.complexTheta x = x := by
  obtain ⟨z, rfl⟩ := hx
  change (θ₀) (complexificationLieHom P.kReal.incl z) =
    complexificationLieHom P.kReal.incl z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r x =>
    change (θ₀) (r ⊗ₜ[ℝ] (x : g₀)) = _
    rw [P.complexThetaHom_tmul, (mem_fixedLieSubalgebra P.theta _).mp x.property]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem complexTheta_neg {x : 𝔤} (hx : x ∈ P.p) :
    P.complexTheta x = -x := by
  change x ∈ P.pReal.baseChange ℂ at hx
  rw [Submodule.baseChange_eq_span] at hx
  refine Submodule.span_induction (p := fun z _ ↦ (θ₀) z = -z) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩
    change (θ₀) ((1 : ℂ) ⊗ₜ[ℝ] y) = -((1 : ℂ) ⊗ₜ[ℝ] y)
    rw [P.complexThetaHom_tmul]
    have h := Module.End.mem_eigenspace_iff.mp hy
    change P.theta y = (-1 : ℝ) • y at h
    rw [h, neg_one_smul, TensorProduct.tmul_neg]
  · rw [map_zero, neg_zero]
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, neg_add]
  · intro r a _ ha
    rw [map_smul, ha, smul_neg]

private theorem killingForm_compact_orthogonal {x y : 𝔤} (hx : x ∈ P.k) (hy : y ∈ P.p) :
    κ x y = 0 := by
  have he := killingForm_of_equiv_apply P.complexTheta x y
  rw [P.complexTheta_fixed hx, P.complexTheta_neg hy, map_neg] at he
  have hz : (2 : ℂ) * κ x y = 0 := calc
    _ = κ x y + κ x y := two_mul _
    _ = κ x y + -κ x y := congrArg (κ x y + ·) he.symm
    _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

/-- The restriction of the complex Killing form to the compact Lie algebra
separates its vectors. -/
theorem compactKillingForm_separating (x : P.k) (h : ∀ y : P.k, κ (x : 𝔤) (y : 𝔤) = 0) :
    x = 0 := by
  apply Subtype.ext
  change (x : 𝔤) = 0
  apply (IsKilling.killingForm_nondegenerate ℂ 𝔤).1
  intro y
  have hsum : y ∈ P.k.toSubmodule ⊔ P.p := by
    rw [P.isCompl_k_p.sup_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hsum
  rw [map_add, show κ (x : 𝔤) a = 0 from h ⟨a, ha⟩,
    P.killingForm_compact_orthogonal x.property hb, zero_add]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
/-- The compact and noncompact summands are Killing-orthogonal. -/
theorem compact_noncompact_killingForm (x : P.k) (y : P.p) : κ (x : 𝔤) (y : 𝔤) = 0 :=
  P.killingForm_compact_orthogonal x.property y.property

/-- The noncompact Cartan summand is precisely the Killing-orthogonal complement of the compact summand. -/
theorem mem_noncompact_iff_killingForm_compact_zero (x : 𝔤) :
    x ∈ P.p ↔ ∀ y : P.k, κ x (y : 𝔤) = 0 := by
  constructor
  · intro hx y
    exact (LieModule.traceForm_comm ℂ 𝔤 𝔤 x (y : 𝔤)).trans
      (P.killingForm_compact_orthogonal y.property hx)
  · intro hx
    have hsum : x ∈ P.k.toSubmodule ⊔ P.p := by
      rw [P.isCompl_k_p.sup_eq_top]
      trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hsum
    have hzero : (⟨a, ha⟩ : P.k) = 0 := by
      apply P.compactKillingForm_separating
      intro y
      have h := hx y
      have hby : κ b (y : 𝔤) = 0 :=
        (LieModule.traceForm_comm ℂ 𝔤 𝔤 b (y : 𝔤)).trans
          (P.killingForm_compact_orthogonal y.property hb)
      rw [map_add, LinearMap.add_apply, hby, add_zero] at h
      exact h
    have ha₀ : a = 0 := congrArg Subtype.val hzero
    simpa only [ha₀, zero_add] using hb

/-- The complexified Cartan involution fixes the actual compact summand. -/
theorem complexificationTheta_fixed {x : 𝔤} (hx : x ∈ P.k) :
    complexificationLieEquiv P.theta x = x := P.complexTheta_fixed hx

/-- The complexified Cartan involution negates the actual noncompact summand. -/
theorem complexificationTheta_neg {x : 𝔤} (hx : x ∈ P.p) :
    complexificationLieEquiv P.theta x = -x := P.complexTheta_neg hx

end ClassicalFPP.CartanPair

