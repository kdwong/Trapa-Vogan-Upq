import SharedGK.Modules.Basic
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.RationalTangent
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! Diagonal weights of a rational Laurent torus representation. -/

noncomputable section

open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {I : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The coordinate algebra of the diagonal torus whose character lattice
is the group of integer rows on the set of axes. -/
abbrev DiagonalLaurentCoordinate (I : Type*) := AddMonoidAlgebra ℂ (I → ℤ)

local notation "T" => DiagonalLaurentCoordinate I

/-- A monomial in the coordinate algebra of the diagonal torus. -/
abbrev diagonalLaurentMonomial (β : I → ℤ) : T := AddMonoidAlgebra.single β 1

/-- The functional on the Laurent algebra giving the $i$th exponent
of each monomial. -/
def diagonalLaurentExponent (i : I) : T →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun β : I → ℤ ↦ (β i : ℂ))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp] theorem diagonalLaurentExponent_monomial (i : I) (β : I → ℤ) :
    diagonalLaurentExponent i (diagonalLaurentMonomial β) = (β i : ℂ) := by
  simp [diagonalLaurentExponent, AddMonoidAlgebra.coeff_single]

private def diagonalCoefficient (β : I → ℤ) : T →ₗ[ℂ] ℂ :=
  (Finsupp.lapply β).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private theorem diagonalCoefficient_monomial (α β : I → ℤ) :
    diagonalCoefficient β (diagonalLaurentMonomial α) = if α = β then 1 else 0 := by
  simp [diagonalCoefficient, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Projection onto the component of a prescribed Laurent character. -/
def diagonalLaurentWeightProjection (c : TauCeti.Comodule ℂ T V) (β : I → ℤ) : V →ₗ[ℂ] V :=
  (LinearMap.tensorComponent (diagonalCoefficient β)).comp c.coact

theorem diagonalLaurentWeightProjection_of_coact (c : TauCeti.Comodule ℂ T V)
    (α β : I → ℤ) (v : V) (h : c.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial α) :
    diagonalLaurentWeightProjection c β v = if α = β then v else 0 := by
  change LinearMap.tensorComponent (diagonalCoefficient β) (c.coact v) = _
  rw [h, LinearMap.tensorComponent_tmul, diagonalCoefficient_monomial]
  split <;> simp

private theorem diagonal_double_contraction
    (f : T →ₗ[ℂ] ℂ) (β : I → ℤ) (t : V ⊗[ℂ] T) :
    LinearMap.tensorComponent (diagonalCoefficient β)
      (LinearMap.tensorComponent f
        ((TensorProduct.assoc ℂ V T T).symm
          ((Coalgebra.comul (R := ℂ)).lTensor V t))) =
      f (diagonalLaurentMonomial β) • LinearMap.tensorComponent (diagonalCoefficient β) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | tmul v x =>
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, smul_add]
    | single α z =>
      have hm : (AddMonoidAlgebra.single α z : T) = z • diagonalLaurentMonomial α := by
        simp [AddMonoidAlgebra.smul_single]
      have hΔ : Coalgebra.comul (R := ℂ) (diagonalLaurentMonomial α) =
          diagonalLaurentMonomial α ⊗ₜ[ℂ] diagonalLaurentMonomial α :=
        (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) α).comul_eq_tmul_self
      rw [hm, TensorProduct.tmul_smul]
      simp only [map_smul, LinearMap.lTensor_tmul, hΔ, TensorProduct.assoc_symm_tmul,
        LinearMap.tensorComponent_tmul, diagonalCoefficient_monomial]
      by_cases hα : α = β
      · subst α
        simp [smul_smul, mul_comm]
      · simp [hα]

/-- A simultaneous eigenvector for a family of functionals separating
the Laurent monomials has a rational character given by its eigenvalues. -/
theorem diagonalLaurent_coact_of_separating_eigenvalues {J : Type*}
    (c : TauCeti.Comodule ℂ T V) (f : J → T →ₗ[ℂ] ℂ)
    (hf : ∀ α β : I → ℤ, α ≠ β → ∃ j, f j (diagonalLaurentMonomial α) ≠ f j (diagonalLaurentMonomial β))
    (β : I → ℤ) (v : V)
    (h : ∀ j, LinearMap.tensorComponent (f j) (c.coact v) = f j (diagonalLaurentMonomial β) • v) :
    c.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
  let _ := c
  let t := c.coact v
  have hsub (α : I → ℤ) (hα : α ≠ β) :
      LinearMap.tensorComponent (diagonalCoefficient α) t = 0 := by
    obtain ⟨i, hi⟩ := hf α β hα
    have hx : c.coact (LinearMap.tensorComponent (f i) t) =
        LinearMap.tensorComponent (f i) (c.coact.rTensor T t) := by
      rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
    have hh := coassoc_apply (R := ℂ) (C := T) v
    change TensorProduct.assoc ℂ V T T (c.coact.rTensor T t) =
      (Coalgebra.comul (R := ℂ)).lTensor V t at hh
    have hco : c.coact.rTensor T t =
        (TensorProduct.assoc ℂ V T T).symm ((Coalgebra.comul (R := ℂ)).lTensor V t) :=
      (LinearEquiv.eq_symm_apply _).mpr hh
    have hi' : LinearMap.tensorComponent (f i) t = f i (diagonalLaurentMonomial β) • v := h i
    rw [hco, hi', map_smul] at hx
    have he := congrArg (LinearMap.tensorComponent (diagonalCoefficient α)) hx
    rw [map_smul, diagonal_double_contraction] at he
    have hzero : (f i (diagonalLaurentMonomial β) - f i (diagonalLaurentMonomial α)) •
        LinearMap.tensorComponent (diagonalCoefficient α) t = 0 := by
      rw [sub_smul, he, sub_self]
    exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hi.symm)
  let u := LinearMap.tensorComponent (diagonalCoefficient β) t
  have hu : t = u ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
    let E := (TensorProduct.congr (LinearEquiv.refl ℂ V) (AddMonoidAlgebra.coeffLinearEquiv ℂ)).trans
      (TensorProduct.finsuppScalarRight ℂ ℂ V (I → ℤ))
    apply E.injective
    ext α
    change (E t) α = (E (u ⊗ₜ[ℂ] diagonalLaurentMonomial β)) α
    have he (z : V ⊗[ℂ] T) (a : I → ℤ) :
        (E z) a = LinearMap.tensorComponent (diagonalCoefficient a) z := by
      induction z using TensorProduct.induction_on with
      | zero => simp [E]
      | add x y hx hy => simp [hx, hy]
      | tmul x y => simp [E, diagonalCoefficient]
    rw [he, he, LinearMap.tensorComponent_tmul, diagonalCoefficient_monomial]
    by_cases hα : β = α
    · subst α
      simp [u]
    · rw [if_neg hα, zero_smul, hsub α (Ne.symm hα)]
  have hcounit : LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) t = v := by
    have he (z : V ⊗[ℂ] T) : LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) z =
        (TensorProduct.rid ℂ V) ((Coalgebra.counit (R := ℂ)).lTensor V z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => simp [LinearMap.tensorComponent_tmul]
    rw [he]
    change (TensorProduct.rid ℂ V) ((Coalgebra.counit (R := ℂ)).lTensor V (c.coact v)) = v
    rw [lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]
  change t = v ⊗ₜ[ℂ] diagonalLaurentMonomial β
  have huv : u = v := by
    rw [hu, LinearMap.tensorComponent_tmul,
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) β).counit_eq_one, one_smul] at hcounit
    exact hcounit
  exact hu.trans (congrArg (fun x : V ↦ x ⊗ₜ[ℂ] diagonalLaurentMonomial β) huv)

/-- A vector on which the diagonal differentials act with the integer
row $\beta$ has rational character given by the Laurent monomial $\beta$. -/
theorem diagonalLaurent_coact_of_eigen (c : TauCeti.Comodule ℂ T V)
    (β : I → ℤ) (v : V)
    (h : ∀ i, LinearMap.tensorComponent (diagonalLaurentExponent i) (c.coact v) = (β i : ℂ) • v) :
    c.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
  refine diagonalLaurent_coact_of_separating_eigenvalues c diagonalLaurentExponent ?_ β v ?_
  · intro α γ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, by simpa only [diagonalLaurentExponent_monomial] using (Int.cast_injective.ne hi :
      (α i : ℂ) ≠ (γ i : ℂ))⟩
  · simpa only [diagonalLaurentExponent_monomial] using h

private theorem diagonalLaurent_coefficient_coact (c : TauCeti.Comodule ℂ T V)
    (v : V) (β : I → ℤ) :
    c.coact (LinearMap.tensorComponent (diagonalCoefficient β) (c.coact v)) =
      LinearMap.tensorComponent (diagonalCoefficient β) (c.coact v) ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
  let _ := c
  have ht : c.coact (LinearMap.tensorComponent (diagonalCoefficient β) (c.coact v)) =
      LinearMap.tensorComponent (diagonalCoefficient β) (c.coact.rTensor T (c.coact v)) := by
    rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
  have hc := coassoc_apply (R := ℂ) (C := T) v
  have hc' := (LinearEquiv.eq_symm_apply _).mpr hc
  change c.coact.rTensor T (c.coact v) =
    (TensorProduct.assoc ℂ V T T).symm ((Coalgebra.comul (R := ℂ)).lTensor V (c.coact v)) at hc'
  rw [ht, hc']
  generalize c.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw, TensorProduct.add_tmul]
  | tmul v x =>
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy, TensorProduct.add_tmul]
    | single α z =>
      have hz : (AddMonoidAlgebra.single α z : T) = z • diagonalLaurentMonomial α := by
        simp [AddMonoidAlgebra.smul_single]
      have hΔ : Coalgebra.comul (R := ℂ) (diagonalLaurentMonomial α) =
          diagonalLaurentMonomial α ⊗ₜ[ℂ] diagonalLaurentMonomial α :=
        (AddMonoidAlgebra.isGroupLikeElem_single_one (R := ℂ) (A := ℂ) α).comul_eq_tmul_self
      rw [hz, TensorProduct.tmul_smul]
      simp only [map_smul, LinearMap.lTensor_tmul, hΔ, TensorProduct.assoc_symm_tmul,
        LinearMap.tensorComponent_tmul, diagonalCoefficient_monomial, TensorProduct.smul_tmul']
      by_cases hα : α = β
      · subst α
        simp
      · simp [hα]

/-- A nonzero linear map out of a Laurent comodule detects a nonzero
vector transforming by a single Laurent character. -/
theorem diagonalLaurent_detects_weight {W : Type*} [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ T V) (f : V →ₗ[ℂ] W) (hf : f ≠ 0) :
    ∃ (β : I → ℤ) (v : V), f v ≠ 0 ∧ c.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
  have h : ∃ v : V, f v ≠ 0 := by
    by_contra! hn
    exact hf (LinearMap.ext hn)
  obtain ⟨v, hv⟩ := h
  by_contra! hn
  have hc (β : I → ℤ) : f (LinearMap.tensorComponent (diagonalCoefficient β) (c.coact v)) = 0 := by
    by_contra hne
    exact hn β _ hne (diagonalLaurent_coefficient_coact c v β)
  let E := (TensorProduct.congr (LinearEquiv.refl ℂ W) (AddMonoidAlgebra.coeffLinearEquiv ℂ)).trans
    (TensorProduct.finsuppScalarRight ℂ ℂ W (I → ℤ))
  have hzero : f.rTensor T (c.coact v) = 0 := by
    apply E.injective
    ext β
    change (E (f.rTensor T (c.coact v))) β = _
    have haux (x : V ⊗[ℂ] T) : (E (f.rTensor T x)) β = f (LinearMap.tensorComponent (diagonalCoefficient β) x) := by
      induction x using TensorProduct.induction_on with
      | zero => simp [E]
      | add x y hx hy => simp [hx, hy]
      | tmul x y => simp [E, diagonalCoefficient]
    rw [haux, hc, map_zero]
    rfl
  have he : f (LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (c.coact v)) = 0 := by
    have h' := congrArg (LinearMap.tensorComponent (Coalgebra.counit (R := ℂ))) hzero
    rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero] at h'
    exact h'
  let _ := c
  rw [RationalComodule.counit_component] at he
  exact hv he

end ClassicalFPP
