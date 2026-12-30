import AlgebraicFPP.BalancedExternalPole
import AlgebraicFPP.BalancedPairedResidueSign
import AlgebraicFPP.SpectralTranslation

/-! The block of the two row traces with their common origin at the content. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]
local notation "D" => ι → ℝ
local notation "V" => (ι → ℝ) × (ι → ℝ)
open Polynomial
open SpectralPolynomial
variable {κ : Type} [Fintype κ] [LinearOrder κ]

def rowBlock (x : ι → ℝ) (y : κ → ℝ) (a : ℝ) : Block where
  src := angularTrace x a
  dst := angularTrace y (1-a)
  square p :=
    let F := aeval (coupled x a) p
    source (F (target (F (1,0))))

theorem Boundary.block {x : ι → ℝ} {a : ℝ} {i : ι} (h : Boundary x i)
    (ha : 0 ≤ a) (ha' : a < x i) (y : κ → ℝ) :
    (rowBlock x y a).Boundary (x i) := by
  exact ⟨residue x i,angularTrace_residue x i a,h.residue_trace_nonneg ha',
    h.strict_local ha ha'⟩

theorem Above.small {x : ι → ℝ} {a s : ℝ} (h : Above x s) (ha : a ≤ 1) :
    ∃ r : ℝ, 0 ≤ r ∧ (2*s-1)*r < s-a ∧
      ∀ p : ℝ[X], pairedPolynomial x ∣ p →
        angularTrace x a p = 0 ∧ angularTrace x a (divided s p) = r * p.eval s := by
  obtain ⟨r,hr,he⟩ := h.trace_ratio ha
  have ht := angularTrace_divided x a s
  rw [he _ dvd_rfl] at ht
  refine ⟨r,hr,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ (h.positive.trans_le h.le).le
    rw [mul_assoc,ht]
    exact mul_lt_mul_of_pos_left (sub_lt_self _ h.positive) (by linarith [h.one])
  intro p hp
  refine ⟨?_,he _ hp⟩
  obtain ⟨q,rfl⟩ := hp
  exact angularTrace_mul x a q

theorem Above.block {x : ι → ℝ} {y : κ → ℝ} {a s : ℝ}
    (h : Above x s) (h' : Above y s) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (rowBlock x y a).Above s := by
  obtain ⟨u,hu,hu',h₁⟩ := h.small ha'
  obtain ⟨v,hv,hv',h₂⟩ := h'.small (show 1-a ≤ 1 by linarith)
  refine ⟨pairedPolynomial x * pairedPolynomial y,u,v,?_,hu,hv,?_,?_⟩
  · rw [eval_mul]
    exact mul_pos (h.positive.trans_le h.le) (h'.positive.trans_le h'.le)
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*s-1 by linarith [h.one])
    linarith only [hu',hv']
  intro p hp
  have hx := (dvd_mul_right _ _).trans hp
  obtain ⟨h₃,h₄⟩ := h₁ p hx
  obtain ⟨h₅,h₆⟩ := h₂ p ((dvd_mul_left _ _).trans hp)
  refine ⟨h₃,h₅,?_,h₄,h₆⟩
  obtain ⟨q,rfl⟩ := hx
  simp only [rowBlock,map_mul,paired_annihilates,zero_mul,LinearMap.zero_apply,map_zero]

end BalancedTrace

end ClassicalFPP
