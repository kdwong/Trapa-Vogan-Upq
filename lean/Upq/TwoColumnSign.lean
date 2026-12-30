import Upq.DirectSign
import Upq.RadialPassages

/-! # The sign implication for two lowering maps in arbitrary radial order -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Interlacing
open Hermitian Angular
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {p : Interlacing (Module.End ℂ E)} {r : ℝ}
    {G : Module.End ℂ (Double E)} {B : Module.End ℂ E} {A : Order n}
    {π : Fin n → Module.End ℂ (Double E)} {ν h : Fin n → ℝ}

/-- The sign on the direct lowerings. This assertion permits a nontrivial
radical on either side and on the enlarged space. -/
theorem Triangular.sign (h₀ : p.Triangular)
    (b : A.RadialBlocks π p.upper p.lower p.K ν h)
    (hν : ∀ i, 0 ≤ ν i) (hh : ∀ i, 1 ≤ h i)
    (ha : ∀ i j, A.σ.symm i ≤ A.σ.symm j → ν j ≤ ν i)
    (ht : 0 < r) (hv : ∀ i, 0 < r-ν i+h i)
    (hs : Function.Surjective p.S) (hp : p.S.IsPositive)
    (hb : B.IsPositive) (hr : (B*p.S).IsPositive) (hw : (B*p.combined r).IsPositive)
    (he : ∀ x, B x = 0 → G (p.second x) = 0)
    (hg : G.IsSymmetric) (hk : (G*p.K).IsSymmetric)
    (hf : (G * A.radialReturn π p.K ν h r).IsPositive) :
    (adjoint direct ∘ₗ G ∘ₗ direct).IsPositive := by
  have hu (i) : 0 < r+ν i+h i := by linarith [hh i,hν i]
  have hv' (i) : ν i - h i < r := by linarith [hv i]
  have hij (d : ℝ) (hd : 0 ≤ d) := p.shifted_K hs d hd
    (translate_onto (K := p.S) (add_pos_of_pos_of_nonneg zero_lt_one hd) (fun y ↦ hp.2 y))
  obtain ⟨H,hH,eq,hP⟩ := passage_sign hg hk (show 2*r ≠ 0 by linarith)
    hij (b.onto hν hh ht.le hv') (b.return_equation hv hu) hf
  rw [← eq] at he hg ⊢
  exact h₀.direct_sign hH hg hP (b.no_joint hν hh ha r) hb hs hp hr hw he

end Upq.Interlacing
