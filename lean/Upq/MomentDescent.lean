import Upq.PositiveTranslate
import Upq.InsertedSquare

/-! # Descent of the two auxiliary forms in the first-row argument -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {H K B C : Module.End ℂ V} {m : ℝ}

theorem moment_descent (hh : H.IsSymmetric) (hs : (H*K).IsSymmetric)
    (hc : (H*C).IsSymmetric) (hk : ∀ x, 0 ≤ (⟪K x,x⟫_ℂ).re)
    (he : ∀ q, C q = B q - (m:ℂ) • (q + K q))
    (ho : ∀ d : ℝ, 0 ≤ d → Function.Surjective ⇑(C + ((m+d : ℝ) : ℂ) •
      (1 + K + (d : ℂ) • (1 : Module.End ℂ V))))
    (h : ∀ p q, 0 ≤ insertedSquare H K B m p q) :
    (H*K).IsPositive ∧ (H*C).IsPositive := by
  constructor
  · refine cancel_one_add hh hs hk ?_
    intro x
    simpa only [insertedSquare,square,pairRe,Module.End.mul_apply,map_zero,
      zero_sub,map_neg,inner_neg_left,inner_neg_right,neg_neg,inner_zero_left,
      Complex.zero_re,mul_zero,sub_zero] using h x 0
  have hg : (H * (1 + K)).IsSymmetric := by
    rw [mul_add,mul_one]
    exact hh.add hs
  refine comparison hh hc hg (fun _ hd ↦ one_translate_onto hd hk) ho ?_
  intro x y hy
  change y + K y = C x at hy
  let p := y + (m : ℂ) • x
  have h₁ : p - (m : ℂ) • x = y := add_sub_cancel_right _ _
  have h₂ : B x - K p - (m : ℂ) • x = y := by
    rw [eq_add_of_sub_eq (he x).symm,
      ← hy, show p = y + (m : ℂ) • x from rfl,map_add,map_smul,smul_add]
    abel
  have hp := h p x
  have hh' : SymmetricOn ⊤ H := fun _ _ _ _ ↦ hh _ _
  have hs' : SymmetricOn ⊤ (H*K) := fun _ _ _ _ ↦ hs _ _
  rw [inserted_forward hh' hs' (fun t _ ↦ he t) Submodule.mem_top
    Submodule.mem_top Submodule.mem_top Submodule.mem_top,h₁,h₂,
    add_comm (square (H*K) y)] at hp
  change 0 ≤ pairRe H (C x) y + m * square (H*C) x
  rw [← hy,pairRe_add]
  exact hp

end Upq.Hermitian
