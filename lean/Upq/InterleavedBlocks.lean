import Upq.MixedCoordinates
import Upq.LowerEndpoints

/-! # The triangular factors after interleaving the two sets of labels -/

noncomputable section
open LinearMap
open scoped TensorProduct
namespace Upq.Angular.Sides
open Interlacing
variable {n a b : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {S : Sides n a b} {A : Order n} {π : Fin a → Module.End ℂ V} {ρ : Fin b → Module.End ℂ W}
    {s : Side V} {t : Side W} {x : Row}

def mixed (S : Sides n a b) (A : Order n) (π : Fin a → Module.End ℂ V)
    (ρ : Fin b → Module.End ℂ W) (s : Side V) (t : Side W) := s.pair t (S.orderProj A π ρ)
def both (S : Sides n a b) (π : Fin a → Module.End ℂ V) (ρ : Fin b → Module.End ℂ W) :=
  S.projections (fun i ↦ onLeft W (π i)) (fun k ↦ onRight V (ρ k))

theorem mixed_blocks (hc : A.CutAt x.γ S.mark)
    (hl : (S.L A).RadialBlocks π s.hi s.lo (s.cas+1) (S.L A).ν ((S.L A).offset (-x.γ)))
    (hr : (S.R A).RadialBlocks ρ t.hi t.lo (t.cas+1) (S.R A).ν ((S.R A).offset x.γ)) :
    A.RadialBlocks (S.both π ρ) (S.mixed A π ρ s t).upper (S.mixed A π ρ s t).lower
      (S.mixed A π ρ s t).K A.ν (A.distance x.γ) := by
  have hp := hl.parts
  have hq := hr.parts
  refine ⟨S.coordinates (hp.tensorLeft W) (hq.tensorRight V),rfl,?_,?_⟩
  · apply S.blocks (B := onLeft W s.hi) (C := onRight V t.hi)
    · apply (hl.upper.tensorLeft W).transport (fun _ _ h ↦ h)
      intro i
      rw [Function.comp_apply,Lν,left_distance hc]
    · apply (hr.upper.tensorRight V).transport (fun _ _ h ↦ h)
      intro k
      rw [Function.comp_apply,Rν,right_distance hc]
    · intro z hz
      simp only [upper_first,hz,map_zero,add_zero,mixed,Side.pair,Side.hi,map_add,map_one]
    · intro z hz
      simp only [upper_last,hz,map_zero,add_zero,mixed,Side.pair,Side.hi,map_add,map_one]
    · intro i k h z
      rw [upper_last,last_left,first_left,map_zero,zero_add]
      simp only [mixed,Side.pair,Module.End.mul_apply,LinearMap.sub_apply,
        Module.End.one_apply,map_sub,S.projected_right A hp hq,if_pos h,sub_self]
    · intro i k h z
      rw [upper_first,first_right,last_right,map_zero,zero_add]
      simp only [mixed,Side.pair,Module.End.mul_apply,S.projected_left A hp hq,
        if_neg (Order.earlier_asymm h)]
  · apply S.blocks (B := onLeft W s.lo) (C := onRight V t.lo)
    · apply (hl.lower.tensorLeft W).transport
      · intro i j h
        simpa only [L_earlier,Order.reverse_earlier] using h
      · intro i
        rw [Function.comp_apply,Lν,left_distance hc]
    · apply (hr.lower.tensorRight V).transport
      · intro i j h
        simpa only [R_earlier,Order.reverse_earlier] using h
      · intro k
        rw [Function.comp_apply,Rν,right_distance hc]
    · intro z hz
      simp only [Interlacing.lower_first,hz,map_zero,sub_zero,mixed,Side.pair]
    · intro z hz
      simp only [lower_last,hz,map_zero,sub_zero,mixed,Side.pair]
    · intro i k h z
      rw [Order.reverse_earlier] at h
      rw [lower_last,last_left,first_left,map_zero,zero_sub,map_neg]
      simp only [mixed,Side.pair,Module.End.mul_apply,S.projected_right A hp hq,
        if_neg (Order.earlier_asymm h),neg_zero]
    · intro i k h z
      rw [Order.reverse_earlier] at h
      rw [Interlacing.lower_first,first_right,last_right,map_zero,zero_sub,map_neg]
      simp only [mixed,Side.pair,Module.End.mul_apply,LinearMap.sub_apply,
        Module.End.one_apply,map_sub,S.projected_left A hp hq,if_pos h,sub_self,neg_zero]

end Upq.Angular.Sides
