import Upq.InterlacedMoment
import Upq.TensorSigns

/-! # The two sets of factors on the tensor product -/

noncomputable section
open LinearMap
open scoped TensorProduct
namespace Upq.Interlacing
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def onLeft (W : Type) [AddCommGroup W] [Module ℂ W] :
    Module.End ℂ V →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) where
  toFun f := TensorProduct.map f 1
  map_zero' := TensorProduct.map_zero_left _
  map_one' := TensorProduct.map_one
  map_add' f g := TensorProduct.map_add_left _ _ _
  map_mul' f g := by rw [← TensorProduct.map_mul,one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      TensorProduct.map_smul_left,TensorProduct.map_one]

def onRight (V : Type) [AddCommGroup V] [Module ℂ V] :
    Module.End ℂ W →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) where
  toFun g := TensorProduct.map 1 g
  map_zero' := TensorProduct.map_zero_right _
  map_one' := TensorProduct.map_one
  map_add' f g := TensorProduct.map_add_right _ _ _
  map_mul' f g := by rw [← TensorProduct.map_mul,one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
      TensorProduct.map_smul_right,TensorProduct.map_one]

theorem onLeft_apply (f : Module.End ℂ V) (v : V) (w : W) :
    onLeft W f (v ⊗ₜ[ℂ] w) = f v ⊗ₜ[ℂ] w := TensorProduct.map_tmul _ _ _ _
theorem onRight_apply (g : Module.End ℂ W) (v : V) (w : W) :
    onRight V g (v ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] g w := TensorProduct.map_tmul _ _ _ _

theorem tensor_lr (f : Module.End ℂ V) (g : Module.End ℂ W) :
    onLeft W f * onRight V g = TensorProduct.map f g := by
  change TensorProduct.map f 1 * TensorProduct.map 1 g = _
  rw [← TensorProduct.map_mul,mul_one,one_mul]
theorem tensor_rl (f : Module.End ℂ V) (g : Module.End ℂ W) :
    onRight V g * onLeft W f = TensorProduct.map f g := by
  change TensorProduct.map 1 g * TensorProduct.map f 1 = _
  rw [← TensorProduct.map_mul,mul_one,one_mul]

/-- The lower factor and the compact Casimir on one side. -/
structure Side (V : Type) [AddCommGroup V] [Module ℂ V] where
  lo : Module.End ℂ V
  cas : Module.End ℂ V

namespace Side
variable (s : Side V) (t : Side W) (Q : Module.End ℂ (V ⊗[ℂ] W))

def hi := s.lo + s.cas + 1
def poly (r : ℝ) : Module.End ℂ V :=
  ((r*(r-1):ℝ):ℂ) • 1 - (r:ℂ) • s.cas - s.lo*s.hi

def pair : Interlacing (Module.End ℂ (V ⊗[ℂ] W)) :=
  ⟨onLeft W s.lo,onRight V t.lo,onLeft W s.cas,onRight V t.cas,Q⟩

theorem left_poly (r : ℝ) : (s.pair t Q).leftPoly r = onLeft W (s.poly r) := by
  simp only [leftPoly,C,pair,poly,hi,map_sub,map_smul,map_one,map_mul,map_add]
theorem right_poly (r : ℝ) : (s.pair t Q).rightPoly r = onRight V (t.poly r) := by
  simp only [rightPoly,D,pair,poly,hi,map_sub,map_smul,map_one,map_mul,map_add]

theorem expansion (r : ℝ) : (s.pair t Q).combined r =
    TensorProduct.map (s.poly r) t.cas + TensorProduct.map s.cas (t.poly r) +
      ((2*r-1:ℝ):ℂ) • TensorProduct.map s.cas t.cas := by
  rw [combined,left_poly,right_poly]
  simp only [pair,tensor_lr,tensor_rl]

end Side
end Upq.Interlacing
