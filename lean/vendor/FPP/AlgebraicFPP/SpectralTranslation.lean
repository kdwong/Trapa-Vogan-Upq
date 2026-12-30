import AlgebraicFPP.SpectralBlockTrace
import Mathlib.Algebra.Polynomial.Taylor

/-! Translation of the spectral parameter by the content of a block. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

theorem translate_divided (s c : ℝ) (p : ℝ[X]) :
    taylor c (divided (s+c) p) = divided s (taylor c p) := by
  have e := congrArg (taylor c) (factor (s+c) p)
  rw [taylor_mul,map_sub,taylor_X,taylor_C,map_add,map_sub,taylor_C,
    show X + C c - (C s + C c) = X - C s by ring] at e
  apply mul_left_cancel₀ (X_sub_C_ne_zero s)
  rw [factor,taylor_eval,e]

namespace Block

def translate (B : Block) (c : ℝ) : Block :=
  ⟨B.src.comp (taylor c),B.dst.comp (taylor c),fun p ↦ B.square (taylor c p)⟩

theorem inverse_translation (p : ℝ[X]) (c : ℝ) :
    taylor c (taylor (-c) p) = p := by rw [taylor_taylor,add_neg_cancel,taylor_zero]

theorem Boundary.translate {B : Block} {s : ℝ} (h : B.Boundary s) (c : ℝ) :
    (B.translate c).Boundary (s+c) := by
  obtain ⟨f,hf,hn,h'⟩ := h
  refine ⟨taylor (-c) f,?_,?_,?_⟩
  · intro p
    simp only [Block.translate,LinearMap.comp_apply,taylor_mul,inverse_translation,
      hf,taylor_eval]
  · simp only [Block.translate,LinearMap.comp_apply,inverse_translation,taylor_eval,
      add_neg_cancel_right]
    exact hn
  intro p hp
  change 0 < B.square (taylor c (taylor (-c) f * p))
  rw [taylor_mul,inverse_translation]
  exact h' _ (by rwa [taylor_eval])

theorem Above.translate {B : Block} {s : ℝ} (h : B.Above s) (c : ℝ) :
    (B.translate c).Above (s+c) := by
  obtain ⟨d,u,v,hd,hu,hv,hs,h⟩ := h
  refine ⟨taylor (-c) d,u,v,?_,hu,hv,hs,?_⟩
  · simpa only [taylor_eval,add_neg_cancel_right] using hd
  intro p hp
  have h₀ : d ∣ taylor c p := by
    obtain ⟨q,rfl⟩ := hp
    rw [taylor_mul,inverse_translation]
    exact dvd_mul_right _ _
  simpa only [Block.translate,LinearMap.comp_apply,translate_divided,taylor_eval] using
    h (taylor c p) h₀

end Block

end SpectralPolynomial

end ClassicalFPP
