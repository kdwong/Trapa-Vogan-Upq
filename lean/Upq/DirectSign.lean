import Upq.DirectAction
import Upq.PositiveTranslate

/-! # Recovery of the old form from the two triangular systems -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Interlacing
open Hermitian
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {p : Interlacing (Module.End ℂ E)} {r : ℝ} {H G : Module.End ℂ (Double E)}
    {B : Module.End ℂ E}

theorem second_null (hb : B.IsPositive) (hs : Function.Surjective p.S)
    (hp : (B*p.S).IsPositive) (ht : p.S.IsPositive)
    (he : ∀ x, B x = 0 → (H*p.K) (p.second x) = 0)
    (x : E) (hx : (B*p.S) x = 0) : H (p.second x) = 0 := by
  have hz : B x = 0 := (ker_mul_of_onto hb.1 hp.1 hs).le hx
  obtain ⟨y,hy⟩ := translate_onto (K := p.S) zero_lt_one (fun y ↦ ht.2 y) x
  have hy' : p.S y + y = x := by simpa using hy
  have h₀ : B y = 0 := by
    apply sum_null hb hp zero_lt_one
    rw [Module.End.mul_apply,Complex.ofReal_one,one_smul,← map_add,hy',hz]
  have h := he y h₀
  rwa [Module.End.mul_apply,K_second,← map_add,hy'] at h

theorem Triangular.direct_sign (h : p.Triangular)
    (hh : H.IsSymmetric) (hk : (H*p.K).IsSymmetric)
    (hp : (H*passagePoly p.upper p.lower r).IsPositive)
    (hj : NoJointCovector p.K (passagePoly p.upper p.lower r))
    (hb : B.IsPositive) (hs : Function.Surjective p.S) (ht : p.S.IsPositive)
    (hr : (B*p.S).IsPositive) (hw : (B*p.combined r).IsPositive)
    (he : ∀ x, B x = 0 → (H*p.K) (p.second x) = 0) :
    (adjoint direct ∘ₗ (H*p.K) ∘ₗ direct).IsPositive := by
  let f := LinearEquiv.ofBijective p.S ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  let Y := f.symm.toLinearMap * p.Z
  have hy : p.S*Y = p.Z := LinearMap.ext fun x ↦ f.apply_symm_apply (p.Z x)
  refine column_sign hh hk hp hj p.K_direct p.K_second hs (p.direct_action r hy) hr hw ?_
    ?_ (second_null hb hs hr ht he)
  · rw [ker_mul_of_onto hb.1 hr.1 hs]
    exact ker_of_range hw.1 hb.1 (range_comp_le_range _ _)
  · intro x
    exact congrArg B (LinearMap.congr_fun (h.moment r hy) x)

end Upq.Interlacing
