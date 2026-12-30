import Upq.PieriAdjunction
import Upq.Correspondence

/-! # Operations on the compact multiplicities of the quotient -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular.Order.Realization
variable {n : ℕ} {A : Order n} {L : Space n} (F : A.Realization)
variable {F} {S R : L.V →ₗ[ℂ] F.Y.Y.V} {x y : L.V}

theorem Represents.sub (hs : F.Represents L S x) (hr : F.Represents L R y) :
    F.Represents L (S-R) (x-y) := by
  obtain ⟨U,hu,rfl⟩ := hs
  obtain ⟨V,hv,rfl⟩ := hr
  refine ⟨U-V,⟨(BalancedTensor.intertwiners _ _).sub_mem hu.1 hv.1,
    Submodule.sub_mem _ hu.2.1 hv.2.1,?_⟩,by rw [LinearMap.comp_sub]⟩
  intro v
  rw [LinearMap.sub_apply,map_sub,hu.2.2,hv.2.2,inner_sub_left]

theorem Represents.eq (hs : F.Represents L S x) (hr : F.Represents L R y) (hl : L.Rational) :
    A.H L x = A.H L y ↔ S = R := by
  rw [← sub_eq_zero,← map_sub,(hs.sub hr).vanish hl,sub_eq_zero]

theorem Represents.contract {M : Space n} (hs : F.Represents L S x)
    (e : M.Embedding L.contragredient) (hl : L.Rational) (hm : M.Rational) :
    F.Represents M.defining (S.comp (Space.contract e)) (LinearMap.adjoint (Space.contract e) x) := by
  obtain ⟨U,hu,rfl⟩ := hs
  exact ⟨_,hu.precomp hl hm.defining _ (Space.contract_equiv e),rfl⟩

end Upq.Angular.Order.Realization
