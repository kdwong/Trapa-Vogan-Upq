import Upq.LowerPower

/-! # Projection of the iterated lowerings of the derived map -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

namespace LayerMap

variable {N : Space (n+1)} {c : ℤ} (F : LayerMap L M b) (G : LayerMap L N c)
    (hm : M.Rational) (hn : N.Rational)
    (g : M.V →ₗ[ℂ] N.V) (hg : ∀ (i : Fin n) v, g (M.E i.succ 0 v) = N.E i.succ 0 (g v))
    (hf : ∀ x, g (F.f x) = G.f x)
include hg hf

theorem lower_map (x : L.Bundle) : g (F.lower x) = G.lower x := by
  simp only [lower_apply,map_sum,hg,hf]

theorem φ_map (d : ℕ) (x : (L.power d).V) :
    g (F.φ hm d x) = G.φ hn d x := by
  induction d generalizing L b c with
  | zero => exact hf x
  | succ d ih =>
    rw [φ_next,φ_next]
    exact ih (F.lowered hm) (G.lowered hn) (F.lower_map G g hg hf) _

end LayerMap

theorem HeadMap.derived_φ (F : HeadMap L M b) (hm : M.Rational)
    (x : (L.defining.power d).V) :
    M.component 0 ((F.derived hm).layer.φ hm.defining d x) =
      -(F.layer.lowered hm).φ hm d x := by
  have h := ((F.derived hm).layer.φ_map (F.layer.lowered hm) hm.defining hm
    (-M.component 0) (fun i v ↦ by
      rw [LinearMap.neg_apply,LinearMap.neg_apply,M.defining_apply,if_neg (Fin.succ_ne_zero i),add_zero,map_neg])
    (fun v ↦ by
      rw [LinearMap.neg_apply]
      change -(M.component 0 ((F.derived hm).f v)) = F.layer.lower v
      rw [F.derived_zero,neg_neg]) d x)
  rw [LinearMap.neg_apply] at h
  exact neg_eq_iff_eq_neg.mp h

end Upq.Angular.Space
