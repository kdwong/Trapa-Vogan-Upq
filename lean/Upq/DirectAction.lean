import Upq.TwoColumns
import Upq.PassagePolynomial

/-! # The first column of the full quadratic polynomial -/

noncomputable section
open LinearMap
namespace Upq.Interlacing
open Hermitian
variable {E : Type} [AddCommGroup E] [Module ℂ E] (p : Interlacing (Module.End ℂ E))

theorem upper_direct_first (x : E) : first (p.upper (direct x)) = -(p.U x + x) := by
  rw [upper,LinearMap.add_apply,K_direct,map_add,lower_first,first_direct,last_direct,map_neg,
    U,LinearMap.add_apply]
  abel

theorem upper_direct_last (x : E) : last (p.upper (direct x)) = p.V x + x := by
  rw [upper,LinearMap.add_apply,K_direct,map_add,lower_last,first_direct,last_direct,map_neg,
    sub_neg_eq_add]
  rfl

theorem entry_first (x : E) : first (p.lower (p.upper (direct x))) = -(p.X x) := by
  rw [lower_first,upper_direct_first,upper_direct_last,map_neg]
  simp only [X,LinearMap.add_apply,Module.End.mul_apply,Module.End.one_apply]
  abel

theorem entry_last (x : E) : last (p.lower (p.upper (direct x))) = p.Y x := by
  rw [lower_last,upper_direct_first,upper_direct_last,map_neg,sub_neg_eq_add]
  rfl

theorem direct_action (r : ℝ) {Y : Module.End ℂ E} (hy : p.S * Y = p.Z) (x : E) :
    passagePoly p.upper p.lower r (direct x) =
      direct (p.moment r Y x) + p.second (Y x) := by
  have e : p.A (Y x) + p.B (Y x) = p.X x - p.Y x := LinearMap.congr_fun hy x
  rw [passage_expand (show p.upper = p.lower+p.K from rfl),K_direct]
  apply double_ext
  · simp only [map_sub,map_smul,first_direct,entry_first,map_add,first_second,
      moment,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,Module.End.mul_apply]
    push_cast
    module
  · simp only [map_sub,map_smul,last_direct,entry_last,map_add,last_second,
      moment,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,Module.End.mul_apply]
    rw [add_assoc _ (p.A (Y x)),e]
    push_cast
    module

theorem shifted_K (hs : Function.Surjective p.S) (d : ℝ) (hd : 0 ≤ d)
    (ht : Function.Surjective ⇑(p.S + ((1+d : ℝ):ℂ) • (1 : Module.End ℂ E))) :
    Function.Surjective ⇑(p.K + (d:ℂ) • (1 : Module.End ℂ (Double E))) := by
  intro v
  obtain ⟨x,y,rfl⟩ := p.split hs v
  obtain ⟨z,rfl⟩ := ht y
  have hn := Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg zero_lt_one hd).ne'
  let w := ((1+d : ℝ):ℂ)⁻¹ • x
  have he : w + (d:ℂ) • w = x := by
    have eq : ((1+d:ℝ):ℂ) • w = x := smul_inv_smul₀ hn x
    rwa [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul] at eq
  refine ⟨direct w + p.second z,?_⟩
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,
    K_direct,K_second,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,map_smul]
  rw [show direct x = direct w + (d:ℂ) • direct w by rw [← map_smul,← map_add,he]]
  abel

end Upq.Interlacing
