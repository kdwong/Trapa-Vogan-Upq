import Upq.LowestShape
import Upq.FormLimit

/-! # The multiplicity space in the minimal polynomial degree

Choose orthonormal bases in the compact multiplicity factors of (9).
We write the complex conjugate of the space of compact invariants in
(15), so that its coordinates belong to X rather than the contragredient.
The map from these coordinates to the lift is conjugate-linear. -/

noncomputable section
open Finset
namespace Upq.Datum
open Upq.Compact

variable (D : Datum) (a b : ℤ) (Q : Shape D.p D.q)

def support : Set D.Weight :=
  {μ | D.G.Occurs D.X μ ∧ 0 < Q.multiplicity D.G a b μ}

instance supportFintype : Fintype (D.support a b Q) :=
  ((Q.finite D.G a b).subset (show D.support a b Q ⊆ _ from fun _ h ↦ h.2)).fintype

abbrev Summand := Σ μ : D.support a b Q, Fin (Q.multiplicity D.G a b μ.val)

abbrev Source := (i : D.Summand a b Q) → highest D.unitAction i.1.val

instance finiteHighest (μ : D.Weight) : FiniteDimensional ℂ (highest D.unitAction μ) := by
  have ht := ((External.compactDifferential D).2 μ).2.2
  apply Submodule.finiteDimensional_of_le (S₂ := D.G.space D.X μ)
  rw [D.space_eq]
  exact highest_le _ _

instance sourceFinite : FiniteDimensional ℂ (D.Source a b Q) := by
  unfold Source
  infer_instance

/-- The orthogonal sum of the original multiplicity forms, with one
summand per compact multiplicity in (9). -/
def limitForm : Sesqui (D.Source a b Q) :=
  let f : D.Source a b Q →ₗ[ℂ] (D.Summand a b Q → D.X.V) :=
    LinearMap.pi fun i ↦ (highest D.unitAction i.1.val).subtype.comp (LinearMap.proj i)
  ((Sesqui.diagonal D.H.toForm (D.Summand a b Q)).comp f).compl₂ f

theorem limitForm_apply (x y : D.Source a b Q) :
    D.limitForm a b Q x y = ∑ i, D.H.toForm (x i).val (y i).val :=
  Sesqui.diagonal_apply D.H.toForm (fun i ↦ (x i).val) (fun i ↦ (y i).val)

theorem source_positive (h : ∀ μ ∈ D.support a b Q, D.G.PositiveAt D.X D.H μ) :
    Sesqui.Positive (D.limitForm a b Q) := by
  intro x hx
  rw [D.limitForm_apply, Complex.re_sum]
  have hp (i : D.Summand a b Q) (hne : x i ≠ 0) :
      0 < (D.H.toForm (x i).val (x i).val).re := by
    apply h i.1.val i.1.property
    · rw [D.space_eq]
      exact highest_le _ _ (x i).property
    · exact fun he ↦ hne (Subtype.ext he)
  apply sum_pos'
  · intro i _
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hp i hi).le
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,mem_univ _,hp i hi⟩

def cartanIndex (μ : D.Weight) (ho : D.G.Occurs D.X μ) :
    D.Summand a b (Shape.ofWeight a b μ) :=
  let hp := (Shape.cartan D.G a b μ).symm ▸ Nat.zero_lt_one
  ⟨⟨μ,ho,hp⟩,⟨0,hp⟩⟩

theorem source_negative {μ : D.Weight} (h : D.G.NegativeAt D.X D.H μ) :
    Sesqui.NegativeSquare (D.limitForm a b (Shape.ofWeight a b μ)) := by
  classical
  obtain ⟨S,hs,hn,hneg⟩ := D.negative_subspace h
  obtain ⟨x,hx,hv,h0⟩ := D.resolution.highest_in μ S hs.1 hs.2 hn
  let i := D.cartanIndex a b μ (D.G.occurs_of_negative D.X D.H h)
  let v : D.Source a b (Shape.ofWeight a b μ) := Pi.single i ⟨x,hv⟩
  refine ⟨v,?_⟩
  rw [D.limitForm_apply, sum_eq_single i]
  · simpa only [v, Pi.single_eq_same] using hneg x hx h0
  · intro j _ hj
    simp [v, Pi.single_eq_of_ne hj]
  · exact fun he ↦ False.elim (he (mem_univ _))

end Upq.Datum
