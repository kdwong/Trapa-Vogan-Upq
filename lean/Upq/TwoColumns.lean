import Upq.InterlacedMoment
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The two columns $d=(-I,I)$ and $e=(A,B)$ of (54) -/

noncomputable section
open LinearMap
namespace Upq.Interlacing

abbrev Double (E : Type) := WithLp 2 (E × E)
variable {E W : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

def first : Double E →ₗ[ℂ] E :=
  LinearMap.fst ℂ _ _ ∘ₗ (WithLp.linearEquiv 2 ℂ _).toLinearMap
def last : Double E →ₗ[ℂ] E :=
  LinearMap.snd ℂ _ _ ∘ₗ (WithLp.linearEquiv 2 ℂ _).toLinearMap

def column (f g : W →ₗ[ℂ] E) : W →ₗ[ℂ] Double E :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ f.prod g

theorem double_ext {v w : Double E} (hl : first v = first w) (hr : last v = last w) :
    v = w := WithLp.ofLp_injective 2 (Prod.ext hl hr)

@[simp] theorem first_column (f g : W →ₗ[ℂ] E) (w : W) : first (column f g w) = f w := rfl
@[simp] theorem last_column (f g : W →ₗ[ℂ] E) (w : W) : last (column f g w) = g w := rfl

def direct : E →ₗ[ℂ] Double E := column (-1) 1

variable (p : Interlacing (Module.End ℂ E))

def second : E →ₗ[ℂ] Double E := column p.A p.B

def K : Module.End ℂ (Double E) := 1 + p.second ∘ₗ (first + last)

def lower : Module.End ℂ (Double E) :=
  column (p.L ∘ₗ first - ((1-p.Q)*p.A) ∘ₗ last)
    (p.R ∘ₗ last - (p.Q*p.B) ∘ₗ first)

def upper := p.lower + p.K

@[simp] theorem first_direct (x : E) : first (direct x) = -x := rfl
@[simp] theorem last_direct (x : E) : last (direct x) = x := rfl
@[simp] theorem first_second (x : E) : first (p.second x) = p.A x := rfl
@[simp] theorem last_second (x : E) : last (p.second x) = p.B x := rfl

theorem K_apply (v : Double E) : p.K v = v + p.second (first v + last v) := rfl
theorem K_direct (x : E) : p.K (direct x) = direct x := by simp [K_apply]
theorem K_second (x : E) : p.K (p.second x) = p.second (p.S x) + p.second x := by
  rw [K_apply,first_second,last_second,add_comm]
  rfl

theorem split (hs : Function.Surjective p.S) (v : Double E) :
    ∃ x y, v = direct x + p.second y := by
  obtain ⟨y,hy⟩ := hs (first v + last v)
  change p.A y + p.B y = first v + last v at hy
  refine ⟨last v - p.B y,y,double_ext ?_ ?_⟩
  · rw [map_add,first_direct,first_second,neg_sub]
    rw [show p.A y = first v + last v - p.B y by rw [← hy,add_sub_cancel_right]]
    abel
  · rw [map_add,last_direct,last_second,sub_add_cancel]

theorem lower_first (v : Double E) :
    first (p.lower v) = p.L (first v) - ((1-p.Q)*p.A) (last v) := rfl
theorem lower_last (v : Double E) :
    last (p.lower v) = p.R (last v) - (p.Q*p.B) (first v) := rfl

theorem upper_first (v : Double E) :
    first (p.upper v) = (p.L+p.A+1) (first v) + (p.Q*p.A) (last v) := by
  simp only [upper,LinearMap.add_apply,map_add,lower_first,K_apply,first_second,
    Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply]
  abel

theorem upper_last (v : Double E) :
    last (p.upper v) = (p.R+p.B+1) (last v) + ((1-p.Q)*p.B) (first v) := by
  simp only [upper,LinearMap.add_apply,map_add,lower_last,K_apply,last_second,
    Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply]
  abel

end Upq.Interlacing
