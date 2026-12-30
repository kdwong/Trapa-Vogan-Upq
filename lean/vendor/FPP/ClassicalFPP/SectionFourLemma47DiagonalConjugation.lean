import ClassicalFPP.SectionFourLemma47DiagonalAction

/-! Diagonal weights expressed in a prescribed conjugate frame of the original compact group. -/

noncomputable section

open Matrix LieAlgebra WithConv Langlands.RealCoveringGroups TauCeti.GeneralLinear
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
local notation "I" => Fin n
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "P" => WithConv (A →ₐ[ℂ] ℂ)
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).points

/-- The original compact point represented by a general linear matrix in
the native phase. -/
def lemma47NativePointOfMatrix (g : Matrix.GeneralLinearGroup I ℂ) : P :=
  toConv ((generalLinearToPoint (R := ℂ) n g).ofConv.comp
    (lemma47NativeCompactHopfEquiv n).symm.toAlgEquiv.toAlgHom)

theorem lemma47NativePointOfMatrix_apply (g : Matrix.GeneralLinearGroup I ℂ) :
    N (lemma47NativePointOfMatrix n g) = g := by
  apply Units.ext
  rw [← lemma47NativeCompactHopfEquiv_atPoint]
  apply Matrix.ext
  intro i j
  change (generalLinearToPoint (R := ℂ) n g).ofConv
    ((lemma47NativeCompactHopfEquiv n).symm (lemma47NativeCompactHopfEquiv n (genericMatrix ℂ n i j))) = _
  rw [BialgEquiv.symm_apply_apply, genericMatrix_apply, generalLinearToPoint_apply]

theorem lemma47NativePoint_injective : Function.Injective (N) := by
  intro p q h
  let f := (lemma47NativeCompactHopfEquiv n).toAlgEquiv.toAlgHom
  apply WithConv.ofConv_injective
  suffices he : p.ofConv.comp f = q.ofConv.comp f by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := (lemma47NativeCompactHopfEquiv n).surjective x
    exact AlgHom.congr_fun he y
  apply coordinateHopfAlgebra_algHom_ext ℂ n
  intro i j
  have h₁ := lemma47NativeCompactHopfEquiv_atPoint n p
  have h₂ := lemma47NativeCompactHopfEquiv_atPoint n q
  change p.ofConv (f (genericMatrix ℂ n i j)) = q.ofConv (f (genericMatrix ℂ n i j))
  exact congrArg (fun X : Matrix I I ℂ ↦ X i j)
    (h₁.trans ((congrArg (fun x : Matrix.GeneralLinearGroup I ℂ ↦ x.val) h).trans h₂.symm))

/-- The native matrices and original compact complex points define
inverse group homomorphisms. -/
def lemma47NativePointOfMatrixHom : Matrix.GeneralLinearGroup I ℂ →* P where
  toFun := lemma47NativePointOfMatrix n
  map_one' := lemma47NativePoint_injective n (by rw [lemma47NativePointOfMatrix_apply, map_one])
  map_mul' x y := lemma47NativePoint_injective n (by
    rw [lemma47NativePointOfMatrix_apply, map_mul N, lemma47NativePointOfMatrix_apply,
      lemma47NativePointOfMatrix_apply])

theorem lemma47NativeDiagonalPoint_one :
    lemma47NativeDiagonalPoint n (fun _ ↦ 1) = (1 : P).ofConv := by
  apply WithConv.toConv_injective
  apply lemma47NativePoint_injective n
  apply Units.ext
  have h := (lemma47NativeCompactHopfEquiv_atPoint n (toConv (lemma47NativeDiagonalPoint n (fun _ ↦ 1)))).symm.trans
    (lemma47NativeDiagonalPoint_matrix n (fun _ ↦ 1))
  change (N (toConv (lemma47NativeDiagonalPoint n (fun _ ↦ 1)))).val = (N 1).val
  rw [map_one (N)]
  rw [h]
  exact Matrix.diagonal_one

/-- Conjugation into a diagonal frame gives the explicit Laurent
character on the translated weight vector. -/
theorem lemma47OriginalDiagonalWeight_inFrame {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : RationalRepresentation A₀ V) (β : I → ℤ) (v : V)
    (h : ∀ i, originalCompactMatrixAction n c (Matrix.single i i (1 : ℂ)) v = (β i : ℂ) • v)
    (g : Matrix.GeneralLinearGroup I ℂ) (p : P) (z : I → ℂˣ)
    (hp : (g⁻¹ * N p * g).val = Matrix.diagonal fun i ↦ (z i : ℂ)) :
    atPoint p.ofConv c (atPoint (lemma47NativePointOfMatrix n g).ofConv c v) =
      (∏ i, (((z i) ^ β i : ℂˣ) : ℂ)) • atPoint (lemma47NativePointOfMatrix n g).ofConv c v := by
  let q := lemma47NativePointOfMatrix n g
  let a := q⁻¹ * p * q
  have he : N a = g⁻¹ * N p * g := by
    change N (q⁻¹ * p * q) = _
    have hq : N q = g := lemma47NativePointOfMatrix_apply n g
    rw [map_mul, map_mul, map_inv (N) q, hq]
  have hdiag : ((genericMatrix ℂ n).map (lemma47NativeCompactHopfEquiv n)).map a.ofConv =
      Matrix.diagonal fun i ↦ (z i : ℂ) :=
    (lemma47NativeCompactHopfEquiv_atPoint n a).trans
      ((congrArg (fun x : Matrix.GeneralLinearGroup I ℂ ↦ x.val) he).trans hp)
  have ha := lemma47OriginalDiagonalWeight_atNativeDiagonalPoint n c β v h a.ofConv z hdiag
  have hprod : p * q = q * a := by
    change p * q = q * (q⁻¹ * p * q)
    have hq : q * q⁻¹ = 1 := mul_inv_cancel q
    have hp' : (1 : P) * p = p := one_mul p
    rw [← mul_assoc q (q⁻¹ * p) q, ← mul_assoc q q⁻¹ p, hq, hp']
  change atPoint p.ofConv c (atPoint q.ofConv c v) = _
  rw [← atPoint_convMul, hprod, atPoint_convMul, ha, map_smul]

end ClassicalFPP.SectionFour
