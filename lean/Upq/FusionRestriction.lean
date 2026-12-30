import Upq.ProductSymmetry

/-! # Ignoring or permuting auxiliary positions in a fusion family -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

include h

theorem along (e : Fin n → Fin (d+1)) (he : Function.Injective e) :
    Fusion H (fun i j ↦ J (e i) (e j)) (fun i ↦ B (e i)) := by
  refine ⟨⟨fun i j ↦ h.symmetric _ _,fun i j ↦ h.twice _ _,?_⟩,h.metric,
    fun i j ↦ h.swapAdj _ _,fun i ↦ h.adj _,fun i ↦ h.positive _,fun i ↦ h.cont _,
    fun i ↦ h.regular _,?_,fun i j hij ↦ h.exchange _ _ (he.ne hij)⟩
  · intro i j k l x
    rw [h.change,← he.swap_apply,← he.swap_apply]
  · intro i j k t x
    rw [h.action,← he.swap_apply]

def laterProduct (B : Fin (d+1) → ℝ → Module.End ℂ V) := products (fun i : Fin d ↦ B i.succ)

theorem laterFamily : Fusion H (tail J) (fun i : Fin d ↦ B i.succ) :=
  h.along Fin.succ (Fin.succ_injective d)

def Fixed (J : Fin d → Fin d → Module.End ℂ V) : Submodule ℂ V where
  carrier := {x | ∀ i j, i ≠ j → J i j x = x}
  zero_mem' _ _ _ := map_zero _
  add_mem' := by
    intro x y hx hy i j hij
    rw [map_add,hx i j hij,hy i j hij]
  smul_mem' := by
    intro c x hx i j hij
    rw [map_smul,hx i j hij]

variable {x : V}

theorem later_fixed (hx : x ∈ Fixed (tail J)) : laterProduct B x ∈ Fixed (tail J) :=
  h.laterFamily.preserves hx

theorem extra_fixed (hx : x ∈ Fixed (tail J)) (s : ℝ) : B 0 s x ∈ Fixed (tail J) := by
  intro i j hij
  rw [tail,h.away (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
  exact congrArg (B 0 s) (hx i j hij)

end Fusion
end Upq.Hermitian
