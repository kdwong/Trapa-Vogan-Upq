import Upq.AffineLine

/-! # Specialization of a product with affine diagonal entries -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
variable {w : List (Fin n)} {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

def Specializes {U : Type} [AddCommGroup U] [Module ℂ U] (S : Submodule ℂ U)
    (T : ℕ → U →ₗ[ℂ] V) (T₀ : U →ₗ[ℂ] V) := ∀ x ∈ S, Specialization.Regular (fun p ↦ T p x) (T₀ x)

variable {r : ℕ → Weight n} (A) (hl : L.Rational) (hr : Affine r)
include hr hl

theorem specialize_line (i : Fin (d+1)) (z : ℝ)
    {T : ℕ → (L.power (d+1)).V →ₗ[ℂ] V} {T₀ : (L.power (d+1)).V →ₗ[ℂ] V}
    (h : Specializes ((L.power (d+1)).weight η) T T₀) :
    Specializes ((L.power (d+1)).weight η)
      (fun p ↦ T p ∘ₗ A.line L (r p) i z) (T₀ ∘ₗ A.line L (r 0) i z) := by
  intro x hx
  have hh (k) := h _ (A.line_weight L (r k) hl hx i z)
  have hg := (hh 0).add (Specialization.Regular.smul Scalar.param ((hh 1).sub (hh 0)))
  rw [zero_smul,add_zero] at hg
  refine hg.congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only [comp_apply]
  rw [affine_line _ _ hr _ _ p,map_add,map_smul,map_sub]

theorem specialize_lines (s : Fin d → ℝ)
    {T : ℕ → (L.power d).V →ₗ[ℂ] V} {T₀ : (L.power d).V →ₗ[ℂ] V}
    (h : Specializes ((L.power d).weight η) T T₀) :
    Specializes ((L.power d).weight η)
      (fun p ↦ T p ∘ₗ A.lines L (r p) s) (T₀ ∘ₗ A.lines L (r 0) s) := by
  cases d with
  | zero => exact h
  | succ d =>
    simp only [lines,List.ofFn_eq_map]
    generalize List.finRange (d+1) = l
    induction l generalizing T T₀ with
    | nil => exact h
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      have ht := ih (A.specialize_line hl hr i (s i) h)
      exact fun x hx ↦ ht x hx

end Order
end Upq.Angular
