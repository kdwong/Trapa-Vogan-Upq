import Upq.Aq.BlockCenter
import AlgebraicFPP.UnitaryBlockDiagonal
import AlgebraicFPP.UnitaryBlockWeights
import AlgebraicFPP.UnitaryShiftIdentity

/-! # Cancellation of the split exponents and the two half sums -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : ℕ} {G : UnitaryPair p q} {d : UnitaryBlockDatum p q}
  {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : G.coords.BlockInductionCoordinates d B D)

open Matrix Finset UnitaryBlockDatum

variable (z : Fin d.length → ℂ)
local notation "t" => z ∘ d.coordinateBlock

theorem exponent_rev (k : Fin d.length) (i : Fin ((d.block k).topSize + (d.block k).bottomSize)) :
    d.splitExponent ⟨k,i.rev⟩ = -d.splitExponent ⟨k,i⟩ := by
  have h : i.rev.val = (d.block k).topSize + (d.block k).bottomSize - 1 - i.val := by
    rw [Fin.val_rev]
    omega
  have h' : (d.block k).topSize + (d.block k).bottomSize - 1 -
      ((d.block k).topSize + (d.block k).bottomSize - 1 - i.val) = i.val := by omega
  simp only [splitExponent,h,h']
  split_ifs <;> first | omega | simp

theorem rho_rev (k : Fin d.length) (i : Fin ((d.block k).topSize + (d.block k).bottomSize)) :
    d.splitRho ⟨k,i.rev⟩ = -d.splitRho ⟨k,i⟩ := by
  have hi : i.rev.val + i.val + 1 = (d.block k).topSize + (d.block k).bottomSize := by
    rw [Fin.val_rev]
    omega
  unfold splitRho
  simp only [← hi]
  push_cast
  ring

theorem split_sum (k : Fin d.length) :
    (∑ i : Fin ((d.block k).topSize + (d.block k).bottomSize),
      (d.leviContent k + d.splitExponent ⟨k,i⟩ + d.splitRho ⟨k,i⟩)) =
      ((d.block k).topSize + (d.block k).bottomSize : ℝ) * d.leviContent k := by
  let f (i : Fin ((d.block k).topSize + (d.block k).bottomSize)) :=
    d.splitExponent ⟨k,i⟩ + d.splitRho ⟨k,i⟩
  have h : ∑ i, f i = 0 := by
    have he := Equiv.sum_comp Fin.revPerm f
    have hs (i) : f (Fin.revPerm i) = -f i := by
      simp only [f,Fin.revPerm_apply,exponent_rev,rho_rev,neg_add]
    simp only [hs,sum_neg_distrib] at he
    linarith
  simp only [add_assoc,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add] at h ⊢
  unfold f at h
  rw [sum_add_distrib] at h
  linarith

theorem angular_sum (hd : d.IsValid) :
    d.angularTrace 0 (diagonal (t)) =
      ∑ k, (coordinateSum (d.angularRow k) : ℂ) * z k := by
  have ht : d.angularTrace 0 (diagonal (t)) =
      ∑ i, (d.angularWeight (finSumFinEquiv.symm i) : ℂ) * (t) i := by
    simp [angularTrace,PolarRestriction.weightedTrace]
  rw [ht]
  rw [← Equiv.sum_comp (finSumFinEquiv (m := p) (n := q)), Fintype.sum_sum_type]
  simp only [coordinateBlock,angularWeight,Function.comp_apply,Equiv.symm_apply_apply,
    Sum.elim_inl,Sum.elim_inr]
  rw [← sum_rowAxis d.topBlock _ hd.2.2.1,← sum_rowAxis d.bottomBlock _ hd.2.2.2.1,
    ← sum_add_distrib]
  simp only [rowAxis_block,coordinateSum,angularRow,Complex.ofReal_add,Complex.ofReal_sum,
    add_mul,sum_mul]

theorem split_diagonal :
    (Q.splitBasis⁻¹ : UnitaryMatrixLie p q) * diagonal (t) * (Q.splitBasis : UnitaryMatrixLie p q) =
      diagonal (fun i ↦ z (Q.order i).1) := by
  have he : diagonal (t) * (Q.splitBasis : UnitaryMatrixLie p q) =
      (Q.splitBasis : UnitaryMatrixLie p q) * diagonal (fun i ↦ z (Q.order i).1) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [diagonal_mul,mul_diagonal,Function.comp_apply]
    by_cases h : d.coordinateBlock i = (Q.order j).1
    · rw [h,mul_comm]
    rw [Q.support i j h,mul_zero,zero_mul]
  have hs := Matrix.nonsing_inv_mul (Q.splitBasis : UnitaryMatrixLie p q)
    ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,hs,one_mul]

theorem differential (hd : d.IsValid) (H : Q.borel)
    (he : G.coords.lie H.val = diagonal (t)) :
    Q.inducingDifferential H = d.angularTrace 0 (diagonal (t)) := by
  rw [angular_sum z hd]
  unfold UnitaryMatrixCoordinates.BlockInductionCoordinates.inducingDifferential
  simp only [he,split_diagonal Q z,diagonal_apply_eq]
  let f (a : d.SplitSlot) :=
    ((d.leviContent a.1 + d.splitExponent a + d.splitRho a : ℝ) : ℂ) * z a.1
  rw [show (∑ i, f (Q.order i)) = ∑ a, f a from Equiv.sum_comp Q.order f,Fintype.sum_sigma]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [d.angularRow_sum hd k,← split_sum k]
  simp only [f,Complex.ofReal_sum,sum_mul]

def compact : (stage (G := G) Q).compactLeviImage :=
  ⟨Rows.diag G (t),by
    apply ((stage (G := G) Q).mem_compactLeviImage _).mpr
    obtain ⟨Z,hZ⟩ := Q.block_diagonal (t)
    exact ⟨Z,G.coords.lie.injective (hZ.trans (Rows.diag_matrix G (t)).symm)⟩⟩

def borel : Q.borel :=
  ⟨(Rows.diag G (t)).val,by
    apply (Q.borel_entries _).mpr
    refine ⟨(Q.levi_entries _).mpr fun i j h ↦ ?_,fun i j hij ↦ ?_⟩
    · rw [Rows.diag_matrix,diagonal_apply_ne _ (fun h' ↦ h (congrArg d.coordinateBlock h'))]
    rw [Rows.diag_matrix,split_diagonal Q z]
    exact diagonal_apply_ne _ (fun h ↦ by subst j; exact (lt_irrefl _ hij))⟩

abbrev parabolic := LieSubalgebra.inclusion (Q.borel_le.trans Q.levi_le) (borel Q z)

theorem projection : Q.projection (parabolic Q z) = LieSubalgebra.inclusion Q.borel_le (borel Q z) := by
  apply Subtype.ext
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (Q.projection (parabolic Q z)).val = G.coords.lie (borel Q z).val
  ext i j
  rw [Q.projection_entries]
  split
  · rfl
  exact ((Q.levi_entries _).mp (Q.borel_le (borel Q z).property) _ _ ‹_›).symm

def value (μ : UnitaryWeight p q) := ∑ i, μ.matrixEntry i * (t) i

def Scalar (Z : Representations.{0} Q.leviPair) :=
  ∀ v, Z.action (LieSubalgebra.inclusion Q.borel_le (borel Q z)) v =
    Q.inducingDifferential (borel Q z) • v

theorem scalar {Z : Representations.{0} Q.leviPair} (hZ : Q.IsPrincipalSeries Z) :
    Scalar Q z Z :=
  principal_scalar Q z hZ _ (Rows.diag_matrix G _)

theorem inflated (hd : d.IsValid) {Z : Representations.{0} Q.leviPair}
    {U : Representations.{0} Q.parabolicPair} (hZ : Scalar Q z Z) (hU : Q.IsNormalizedInflation Z U)
    (u : U.V) : U.action (parabolic Q z) u =
      (d.compactSum (t) + value z d.lowestWeight) • u := by
  obtain ⟨e,h,_⟩ := hU
  obtain ⟨v,rfl⟩ := e.surjective u
  have hb : G.coords.lie (borel Q z).val = diagonal (t) := Rows.diag_matrix G _
  have hp : G.coords.lie (parabolic Q z).val = diagonal (t) := hb
  rw [h,projection,hZ,differential Q z hd _ hb,
    Q.radical_trace_entries,hp,← add_smul,map_smul,value,d.lowest_diagonal_identity hd]
  simp only [diagonal_apply_eq]

end Upq.Aq.BlockInduction
