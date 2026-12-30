import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiniteLaws

/-! Angular identities in the shifted corner of the matrix. -/
noncomputable section
open Matrix Finset ClassicalFPP.UnitaryRows
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 830000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)
  (o : Fin (p+q) ≃ d.SplitSlot)
local notation "I" => Fin (p+q)
open SpectralPolynomial.MatrixUnit
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]
local notation "J" => d.DefiniteAxis
local notation "Mat" => Matrix d.DefiniteAxis d.DefiniteAxis (Module.End ℝ Y)
local notation "c₀" => axisShift p q
namespace AxisLaws
variable {d} {E : Matrix d.DefiniteAxis d.DefiniteAxis (Module.End ℝ Y)} {v : Y} {t : Y →ₗ[ℝ] ℝ} (h : d.AxisLaws E v t)
  (r : Bool) (k : Fin d.length)
local notation "H" => (d.axisDecomposition r).piece k
local notation "B" => d.block k
local notation "U" => d.axisCorner r k E
local notation "R" => d.definiteRowAxis r k

include h o

theorem row_scalar (s : Bool) (i j : Fin (blockRowSize s B)) :
    U (R s i) (R s j) v =
      if i = j then ((B).rowOffset s - blockRowSize s B) • v else 0 := by
  rw [axisCorner_apply,h.compact (R s i).val (R s j).val rfl rfl]
  simp only [Subtype.val_inj,
    (d.definiteRowAxis_injective r k s).eq_iff]
  split
  · change (d.leviContent k + blockRowOrientation s B + 2*d.rhoRadical k) • v +
      d.axisCorrection r k • v = _
    rw [← add_smul,d.axisCorrection_compact o]
  rw [smul_zero,add_zero]

theorem rows_triangular (s u : Bool) (hne : s ≠ u)
    (L : Rows (↥(H).axes) (blockRowSize s B) (blockRowSize u B))
    (hs : ∀ i, L.src i = R s i) (hu : ∀ j, L.dst j = R u j) :
    L.Triangular U (B).padded t := by
  constructor
  · intro i j hij w
    let l : Fin (blockRowSize s B) := ⟨i.val,hij.trans_lt j.isLt⟩
    have he : (R u i) ≠ (R s j) := by rw [← hu,← hs]; exact L.dst_ne _ _
    have he' : R s l = R s j ↔ i.val = j.val :=
      (d.definiteRowAxis_injective r k s).eq_iff.trans Fin.ext_iff
    have hx := h.upper (R u i).val (R s l).val (R s j).val rfl rfl hne.symm rfl rfl hij w
    change t (U (L.dst i) (L.src j) w) + t (U (L.src l) (L.src j) w) = _
    rw [hu,hs,hs,axisCorner_apply,axisCorner_apply,if_neg he,smul_zero,add_zero,
      map_add,← add_assoc,hx]
    simp only [he']
    change (if i.val = j.val then
        (d.leviContent k + (B).padded j.val + (((B).topSize + (B).bottomSize : ℝ)-1)/2 -
          j.val + 2*d.rhoRadical k) * t w else 0) + _ = _
    by_cases eq : i.val = j.val
    · simp only [if_pos eq,map_smul,smul_eq_mul,axisCorrection]
      linear_combination d.axis_normalization o r k * t w
    simp only [if_neg eq,smul_zero,map_zero,add_zero]
  intro i j hji w
  let l : Fin (blockRowSize u B) := ⟨j.val,hji.trans i.isLt⟩
  have he : R u i ≠ R s j := by rw [← hu,← hs]; exact L.dst_ne _ _
  have he' : R u i ≠ R u l := fun e ↦ hji.ne (congrArg Fin.val
    (d.definiteRowAxis_injective r k u e)).symm
  change t (U (L.dst i) (L.src j) w) = t (U (L.dst i) (L.dst l) w)
  simp only [hu,hs,axisCorner_apply,if_neg he,if_neg he',smul_zero,add_zero]
  exact h.lower (R u i).val (R s j).val (R u l).val rfl rfl hne rfl hji w

end AxisLaws

end UnitaryBlockDatum

end ClassicalFPP
