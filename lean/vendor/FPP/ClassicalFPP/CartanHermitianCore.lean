import ClassicalFPP.ComplexifiedHermitianForm
import ClassicalFPP.CartanCompactKillingForm

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.CartanPair

universe u

variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "κ" => killingForm ℂ 𝔤
local notation "θ" => complexificationLieEquiv P.theta
local notation "c₀" => complexificationConjugation g₀

/-- The positive Hermitian Cartan form on the complexified real Lie algebra. -/
def cartanHermitianForm : 𝔤 →ₗ⋆[ℂ] 𝔤 →ₗ[ℂ] ℂ :=
  complexifiedHermitianForm (cartanForm P.theta)

theorem cartanHermitianForm_symm : P.cartanHermitianForm.IsSymm :=
  complexifiedHermitianForm_symm _ (cartanForm_isSymm P.theta P.isCartan.1)

theorem cartanHermitianForm_positive (x : 𝔤) (hx : x ≠ 0) :
    0 < (P.cartanHermitianForm x x).re :=
  complexifiedHermitianForm_positive _ P.isCartan.2 x hx

theorem cartanHermitianForm_separating : P.cartanHermitianForm.SeparatingLeft :=
  complexifiedHermitianForm_separating _ P.isCartan.2

/-- The positive Cartan form is the Killing form twisted by real conjugation
in the first argument and the Cartan involution in the second. -/
theorem cartanHermitianForm_eq (x y : 𝔤) :
    P.cartanHermitianForm x y = -κ (c₀ x) ((θ) y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, neg_zero]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, neg_add]
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, neg_zero]
    | add y z hy hz => simp only [map_add, hy, hz, neg_add]
    | tmul b y =>
      change complexifiedHermitianForm (cartanForm P.theta) (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = _
      rw [complexifiedHermitianForm_tmul, complexificationConjugation_tmul,
        complexificationLieEquiv_tmul]
      change (cartanForm P.theta x y : ℂ) * (conj a * b) =
        -LieModule.traceForm ℂ 𝔤 𝔤 (conj a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] P.theta y)
      rw [LieModule.traceForm_baseChange, LinearMap.BilinForm.baseChange_tmul]
      have hc : cartanForm P.theta x y = -killingForm ℝ g₀ x (P.theta y) := rfl
      rw [hc, Complex.ofReal_neg, Algebra.smul_def]
      rw [neg_mul]
      rfl


include P in
/-- The Cartan involution makes the complex Killing form nondegenerate. -/
theorem complex_isKilling : IsKilling ℂ 𝔤 := by
  refine ⟨(LieSubmodule.toSubmodule_eq_bot _).mp ?_⟩
  change (LieIdeal.toLieSubalgebra ℂ 𝔤 (LieIdeal.killingCompl ℂ 𝔤 ⊤)).toSubmodule = ⊥
  rw [LieIdeal.coe_killingCompl_top]
  apply le_antisymm ?_ bot_le
  intro x hx
  have he : κ x = 0 := LinearMap.mem_ker.mp hx
  have hz : c₀ x = 0 := by
    by_contra hn
    have hp := P.cartanHermitianForm_positive _ hn
    rw [P.cartanHermitianForm_eq,complexificationConjugation_involutive,he,
      LinearMap.zero_apply,neg_zero,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  rw [Submodule.mem_bot]
  have h := complexificationConjugation_involutive g₀ x
  rwa [hz,map_zero,eq_comm] at h

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

theorem cartanHermitianForm_compact (x : 𝔤) (y : P.k) :
    P.cartanHermitianForm x y = -κ (c₀ x) (y : 𝔤) := by
  rw [P.cartanHermitianForm_eq, P.complexificationTheta_fixed y.property]

theorem cartanHermitianForm_noncompact (x : 𝔤) (y : P.p) :
    P.cartanHermitianForm x y = κ (c₀ x) (y : 𝔤) := by
  rw [P.cartanHermitianForm_eq, P.complexificationTheta_neg y.property, map_neg, neg_neg]

end ClassicalFPP.CartanPair
