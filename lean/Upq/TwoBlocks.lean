import Upq.GramQuotient
import Mathlib.Tactic.Module

/-! # Equation (70) and elimination of its first component -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {H K P : Module.End ℂ V} {S : Submodule ℂ V} {a c s : ℝ}

def blocks (P K : Module.End ℂ V) (a c : ℝ) : Module.End ℂ (V × V) :=
  let u := (c:ℂ) • LinearMap.fst ℂ V V + LinearMap.snd ℂ V V
  ((a:ℂ) • u).prod (K.comp u + P.comp (LinearMap.snd ℂ V V))

theorem blocks_apply (P K : Module.End ℂ V) (a c : ℝ) (p q : V) :
    blocks P K a c (p,q) =
      ((a:ℂ) • ((c:ℂ) • p + q),K ((c:ℂ) • p + q) + P q) := rfl

theorem blocks_stable (hp : ∀ v ∈ S, P v ∈ S) (hk : ∀ v ∈ S, K v ∈ S) (a c : ℝ)
    (y : V × V) (hy : y ∈ S.prod S) : blocks P K a c y ∈ S.prod S := by
  have h := S.add_mem (S.smul_mem (c:ℂ) hy.1) hy.2
  exact ⟨S.smul_mem _ h,S.add_mem (hk _ h) (hp _ hy.2)⟩

/-- The Schur complement, multiplied by the scalar diagonal entry. -/
def eliminated (P K : Module.End ℂ V) (a c s : ℝ) : Module.End ℂ V :=
  ((a:ℂ)*c+s) • (P + (s:ℂ) • 1) + (s:ℂ) • K

theorem eliminated_apply (P K : Module.End ℂ V) (a c s : ℝ) (q : V) :
    eliminated P K a c s q = ((a:ℂ)*c+s) • (P q + (s:ℂ) • q) + (s:ℂ) • K q := rfl

theorem elimination (P K : Module.End ℂ V) (a c s : ℝ) (p q : V) :
    eliminated P K a c s q =
      ((a:ℂ)*c+s) • ((blocks P K a c (p,q)).2 + (s:ℂ) • q) -
      (c:ℂ) • K ((blocks P K a c (p,q)).1 + (s:ℂ) • p) := by
  simp only [eliminated_apply,blocks_apply,map_add,map_smul]
  module

theorem eliminate_solution (hc : ∀ x, H (K x) = K (H x)) {x p q : V}
    (h : H.prodMap H (blocks P K a c (p,q) + (s:ℂ) • (p,q)) = H.prodMap H (x,-K x)) :
    H (eliminated P K a c s q) = -((a:ℂ)*c+s+c) • H (K x) := by
  have h₁ : H ((blocks P K a c (p,q)).1 + (s:ℂ) • p) = H x := congrArg Prod.fst h
  have h₂ : H ((blocks P K a c (p,q)).2 + (s:ℂ) • q) = H (-K x) := congrArg Prod.snd h
  rw [elimination P K a c s p,map_sub,map_smul,map_smul,h₂,map_neg,hc, hc,h₁]
  module

end Upq.Hermitian
