import Upq.DerivedHead

/-! # Iterated lowerings, Section 8 -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

namespace LayerMap
variable (F : LayerMap L M b) (hm : M.Rational)

def φ {L : Space n} {b : ℤ} (F : LayerMap L M b) (hm : M.Rational) :
    (d : ℕ) → (L.power d).V →ₗ[ℂ] M.V
  | 0 => F.f
  | d+1 => φ (F.lowered hm) hm d ∘ₗ L.rebase d

theorem φ_zero (x : L.V) : F.φ hm 0 x = F.f x := rfl

theorem φ_next (x : (L.power (d+1)).V) :
    F.φ hm (d+1) x = (F.lowered hm).φ hm d (L.rebase d x) := rfl

theorem φ_old (d : ℕ) (i j : Fin n) (x : (L.power d).V) :
    M.E i.succ j.succ (F.φ hm d x) = F.φ hm d ((L.power d).E i j x) := by
  induction d generalizing L b with
  | zero => exact F.old _ _ _
  | succ d ih =>
    rw [φ_next,φ_next,ih]
    exact congrArg ((F.lowered hm).φ hm d)
      (L.peel_equiv L.defining LinearMap.id (fun _ _ _ ↦ rfl) d i j x)

theorem φ_first (d : ℕ) (x : (L.power d).V) :
    M.E 0 0 (F.φ hm d x) = (↑(b-d:ℤ):ℂ) • F.φ hm d x := by
  induction d generalizing L b with
  | zero => rw [φ_zero,Nat.cast_zero,sub_zero,F.first]
  | succ d ih =>
    rw [φ_next,ih,Nat.cast_succ,show b-1-d = b-(d+1) by omega]

theorem φ_weight {x : (L.power d).V} (hx : x ∈ (L.power d).weight η) :
    F.φ hm d x ∈ M.weight (frontWeight η (b-d)) :=
  (show LayerMap (L.power d) M (b-d) from
    ⟨F.φ hm d,F.φ_old hm d,F.φ_first hm d⟩).weight hx

end LayerMap
end Upq.Angular.Space
