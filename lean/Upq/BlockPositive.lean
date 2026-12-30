import Upq.BlockRegular
import Upq.MonicPositive

/-! # Positivity of the shorter polynomial by continuation in the translation -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {H K P : Module.End ℂ V} {S : Submodule ℂ V} {a c s : ℝ}
variable {T : Submodule ℂ W} {B Q : Module.End ℂ W} {F : V →ₗ[ℂ] W}

namespace BlockComparison
variable (h : BlockComparison S T H K P B Q F a c)
    (hH : ∀ x ∈ S, ∀ y ∈ S, ⟪H x,y⟫_ℂ = ⟪x,H y⟫_ℂ)
    (hP : ∀ x ∈ S, ∀ y ∈ S, ⟪H (P x),y⟫_ℂ = ⟪x,H (P y)⟫_ℂ)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ⟪H (K x),y⟫_ℂ = ⟪x,H (K y)⟫_ℂ)

theorem eliminated_expand (H K P : Module.End ℂ V) (a c s : ℝ) (x : V) :
    H (eliminated P K a c s x) = (s:ℂ)^2 • H x +
      (s:ℂ) • (H (eliminated P K a c 1 x) - H (eliminated P K a c 0 x) - H x) +
        H (eliminated P K a c 0 x) := by
  simp only [eliminated_apply,map_add,map_smul,Complex.ofReal_zero,Complex.ofReal_one]
  module

include h hH hP hK in
theorem positive [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hp : ∀ x ∈ S, 0 ≤ (⟪H x,x⟫_ℂ).re)
    (hk : ∀ x ∈ S, H x = 0 → H (P x) = 0)
    (hj : ∀ s : ℝ, 0 < s → ∀ x ∈ S, H (K x) = 0 →
      H (P x + (s:ℂ) • x) = 0 → H x = 0)
    (hw : ∀ s : ℝ, 0 < s → ∀ w ∈ T, B (Q w + (s:ℂ) • w) = 0 → B w = 0) :
    ∀ x ∈ S, 0 ≤ (⟪H (P x),x⟫_ℂ).re := by
  let R : ℝ → Module.End ℂ S := fun s ↦
    (H.comp (eliminated P K a c s)).restrict (fun _ ↦ h.eliminated_stable s)
  have h₀ : (H.restrict h.stableH).IsPositive :=
    ⟨fun x y ↦ hH _ x.property _ y.property,fun x ↦ hp _ x.property⟩
  have he : (R 0).IsPositive := by
    apply monic_positive R h₀
    · exact fun s x y ↦ eliminated_symmetric hH hP hK a c s x.property y.property
    · exact fun s x ↦ Subtype.ext (eliminated_expand H K P a c s x.val)
    · intro s x hx
      have hz : H x.val = 0 := congrArg Subtype.val hx
      apply Subtype.ext
      change H (eliminated P K a c s x.val) = 0
      simp only [eliminated_apply,map_add,map_smul,hk _ x.property hz,h.comm,hz,map_zero,
        smul_zero,add_zero]
    · exact fun s hs x hx ↦ Subtype.ext (h.eliminated_regular hH hP hK hs (hj s hs)
        (hw s hs) x.property (congrArg Subtype.val hx))
  intro x hx
  have hu : 0 ≤ (⟪H (eliminated P K a c 0 x),x⟫_ℂ).re := he.2 ⟨x,hx⟩
  simp only [eliminated_apply,Complex.ofReal_zero,add_zero,zero_smul,map_smul,
    inner_smul_left,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.re_ofReal_mul] at hu
  exact nonneg_of_mul_nonneg_right hu (mul_pos h.posA h.posC)

end BlockComparison
end Upq.Hermitian
