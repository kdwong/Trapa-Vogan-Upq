import Upq.Aq.RestoreTheta
import Upq.UpperTrapezoids

/-! # The maximally split Cartan and its compact centralizer -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Vogan.Data
open Angular
variable {p q : ℕ} {D : Data p q}

def split (D : Data p q) (i : D.Axis) : ℝ := D.t i.1 i.2

/-- The contribution of each factor to the compact centralizer. -/
theorem Standard.excess (h : D.Standard) (hr : ∀ k, D.s k ≤ D.r k) (k) :
    D.r k = D.s k + (if D.s k < D.r k then 1 else 0) := by
  have := h.sizes k
  have := hr k
  split <;> omega

theorem Standard.ranks (h : D.Standard) (hr : ∀ k, D.s k ≤ D.r k) :
    Fintype.card D.Axis = q ∧ Fintype.card D.Extra + q = p := by
  have hs := Blocks.size_sum D.bottom D.s h.columns
  have ht := Blocks.size_sum D.top D.r h.rows
  constructor
  · simp only [Axis,Fintype.card_sigma,Fintype.card_fin,min_eq_right (hr _)]
    exact hs
  have hu := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun k _ ↦ h.excess hr k)
  rw [sum_add_distrib,ht,hs] at hu
  change Fintype.card {k : Fin D.length // D.s k < D.r k} + q = p
  rw [Fintype.card_subtype,card_filter,add_comm]
  exact hu.symm

/-- Order the unpaired compact directions by decreasing compact
parameter and the paired directions by decreasing split parameter. -/
theorem Standard.axes (h : D.Standard) (hr : ∀ k, D.s k ≤ D.r k) :
    ∃ (u : Fin (p-q) ≃ D.Extra) (e : Fin q ≃ D.Axis),
      StrictAnti (fun i ↦ (u i).val) ∧ Antitone (D.split ∘ e) := by
  obtain ⟨ha,hu⟩ := h.ranks hr
  let a : Fin q ≃ D.Axis := Fintype.equivOfCardEq (by rw [Fintype.card_fin,ha])
  let f : Fin (p-q) ≃ D.Extra := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
  let u := (decreasingOrder f).trans f
  refine ⟨u,(decreasingOrder (D.split ∘ a)).trans a,?_,decreasing (D.split ∘ a)⟩
  intro i j hij
  have hle : u j ≤ u i := decreasing f hij.le
  exact lt_of_le_of_ne hle (fun he ↦ hij.ne (u.injective (Subtype.ext he.symm)))

theorem Standard.split_nonnegative (h : D.Standard) (e : Fin q ≃ D.Axis) :
    ∀ j, 0 ≤ (D.split ∘ e) j :=
  fun j ↦ h.nonnegative (e j).1 (e j).2

end Upq.Aq.Vogan.Data
end
