import Upq.RadialQuadratic

/-! # Radial order excludes a simultaneous eigencovector -/

noncomputable section
open LinearMap
namespace Upq.Angular.Order
open Hermitian
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {A : Order n} {π : Fin n → Module.End ℂ V}
    {D E K : Module.End ℂ V} {ν h : Fin n → ℝ} {r : ℝ}

theorem RadialBlocks.no_joint (b : A.RadialBlocks π D E K ν h)
    (hν : ∀ i, 0 ≤ ν i) (hh : ∀ i, 1 ≤ h i)
    (ha : ∀ i j, A.σ.symm i ≤ A.σ.symm j → ν j ≤ ν i) (r : ℝ) :
    NoJointCovector K (passagePoly D E r) := by
  intro f hk c hp
  by_contra hf
  obtain ⟨i,hi⟩ := A.first_block b.parts hf
  obtain ⟨j,hj⟩ := A.reverse.first_block b.parts hf
  have hij : A.σ.symm i ≤ A.σ.symm j := by
    by_contra! hlt
    obtain ⟨x,hx⟩ := hj.1
    exact hx (hi.2 j hlt x)
  have hu := b.upper.linear_factor b.parts (fun a ↦ by linarith [hh a,hν a]) hi
    (b.dual_quadratic hk hp)
  obtain ⟨x,hx⟩ := hj.1
  have he := hu (π j x)
  rw [b.difference,LinearMap.add_apply,map_add,hk,b.lower.dual_at b.parts hj.2,
    ← add_one_mul] at he
  have eq : ν j - h j + 1 = ν i + h i := by exact_mod_cast mul_right_cancel₀ hx he
  linarith [ha i j hij,hh i,hh j]

theorem RadialBlocks.onto (b : A.RadialBlocks π D E K ν h)
    (hν : ∀ i, 0 ≤ ν i) (hh : ∀ i, 1 ≤ h i) (hr : 0 ≤ r)
    (he : ∀ i, ν i - h i < r) (s : ℝ) (hs : 0 ≤ s) :
    Function.Surjective ⇑(passagePoly D E r + ((2*r+s : ℝ) : ℂ) •
      (K + (s:ℂ) • (1 : Module.End ℂ V))) := by
  intro v
  obtain ⟨y,hy⟩ := b.lower.surjective b.parts (r+s) (fun i ↦ by linarith [he i]) v
  obtain ⟨x,hx⟩ := b.upper.surjective b.parts (-(r+s))
    (fun i ↦ by linarith [hh i,hν i]) (-y)
  have he' : ((r+s : ℝ):ℂ) • x + D x = y := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Complex.ofReal_neg,
      neg_smul,← neg_add'] at hx
    exact neg_injective hx
  refine ⟨x,?_⟩
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.one_apply,passage_denominator b.difference,he']
  exact hy

end Upq.Angular.Order
