import Upq.HarmonicSource

/-! # The initial line and the neighboring multiplicity spaces -/

noncomputable section
namespace Upq.Datum
open Upq.Compact
variable (D : Datum) {a b : ℤ} {S : Finset (Index D.p D.q)}

theorem initial_summand (hc : D.Cut S) (hsep : Separates D.τ.val S a b)
    (i : D.Summand a b (Shape.ofWeight a b D.τ)) : i = D.cartanIndex a b D.τ D.lowest.1 := by
  rcases i with ⟨⟨μ,ho,hm⟩,⟨k,hk⟩⟩
  obtain rfl := D.lowest_shape_only hc hsep ho hm
  rw [Shape.cartan] at hk
  have he : k = 0 := by omega
  subst k
  rfl

theorem source_line (hc : D.Cut S) (hsep : Separates D.τ.val S a b) :
    Module.finrank ℂ (D.Source a b (Shape.ofWeight a b D.τ)) = 1 := by
  classical
  let i := D.cartanIndex a b D.τ D.lowest.1
  let F : D.Source a b (Shape.ofWeight a b D.τ) →ₗ[ℂ] highest D.unitAction D.τ :=
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective F := by
    intro x y h
    funext j
    rw [D.initial_summand hc hsep j]
    exact h
  have hs : Function.Surjective F := by
    intro v
    refine ⟨Pi.single i v, ?_⟩
    exact Pi.single_eq_same _ _
  exact (LinearEquiv.ofBijective F ⟨hi,hs⟩).finrank_eq.trans D.lowest_line

theorem initial_positive (hc : D.Cut S) (hsep : Separates D.τ.val S a b) :
    Sesqui.Positive (D.limitForm a b (Shape.ofWeight a b D.τ)) := by
  apply D.source_positive
  intro μ h
  rw [D.lowest_shape_only hc hsep h.1 h.2]
  exact D.norm

theorem neighbor_positive (hc : D.Cut S) (hsep : Separates D.τ.val S a b)
    (ht : D.G.FirstTests D.X D.H D.τ) {Q : Shape D.p D.q}
    (hq : Q ∈ (Shape.ofWeight a b D.τ).neighbors) : Sesqui.Positive (D.limitForm a b Q) :=
  D.source_positive a b Q fun μ h ↦ D.shape_first_positive hc hsep ht hq μ h.1 h.2

theorem support_of_vector (a b : ℤ) {Q : Shape D.p D.q} {v : D.Source a b Q} (h : v ≠ 0) :
    (D.support a b Q).Nonempty := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp h
  exact ⟨i.1.val,i.1.property⟩

end Upq.Datum
