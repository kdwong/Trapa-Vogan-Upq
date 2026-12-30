import Upq.CrossingKernel

/-! # Compression of an interchange identity by a positive form -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}

def pencil (J : Module.End ℂ V) (t : ℝ) := (t : ℂ) • (1 : Module.End ℂ V) - J

omit [FiniteDimensional ℂ V] in
theorem pencil_apply (J : Module.End ℂ V) (t : ℝ) (x : V) :
    pencil J t x = (t : ℂ) • x - J x := rfl

structure Interchange (M J : Module.End ℂ V) (B : ℝ → Module.End ℂ V) : Prop where
  positive : M.IsPositive
  symm : J.IsSymmetric
  adj : ∀ t, (B t).IsSymmetric
  continuous : Continuous fun p : ℝ × V ↦ B p.1 p.2
  exchange : ∀ t x, pencil J t (M (B t x)) = B t (M (pencil J t x))
  regular : ∀ t ∈ Ioo (0:ℝ) 1, Function.Injective (B t)
  initial : (B 0).IsPositive
  zero : ∀ p ∈ M.range, B 0 p = 0 → square J p = 0

def conjugateBy (F : V →ₗ[ℂ] W) (T : Module.End ℂ V) := F ∘ₗ T ∘ₗ adjoint F

theorem conjugate_apply (F : V →ₗ[ℂ] W) (T : Module.End ℂ V) (v : W) :
    conjugateBy F T v = F (T (adjoint F v)) := rfl

theorem conjugate_square (F : V →ₗ[ℂ] W) (T : Module.End ℂ V) (v : W) :
    square (conjugateBy F T) v = square T (adjoint F v) := by
  rw [square,square,pairRe,pairRe,conjugate_apply,adjoint_inner_right]

theorem adjoint_zero (hs : Function.Surjective F) {v : W} (hv : adjoint F v = 0) : v = 0 := by
  obtain ⟨w,hw⟩ := hs v
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [← hw,← adjoint_inner_left,hw,hv,inner_zero_left]

theorem adjoint_factor (h : ∀ x y, ⟪F x,F y⟫_ℂ = ⟪M x,y⟫_ℂ) (v : V) :
    adjoint F (F v) = M v := by
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left,h]

end Upq.Hermitian
