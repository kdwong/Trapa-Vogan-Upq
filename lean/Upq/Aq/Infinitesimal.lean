import Upq.Aq.QuotientCoordinates
import Upq.Aq.ExteriorSpectrum

/-! # The bracket action in off-block coordinates -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

section
open CategoryTheory
namespace Relative
open Rows Wedge ClassicalFPP.LieCochain
variable {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 e hn hm)}
  {s : Middle e hn hm P.layout} (r : Sorting s)
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  {Y : Representations.{0} H.pair}
namespace Sorting
local notation "𝔨" => Rows.compactLie H
local notation "𝔩" => P.compactLevi
local notation "𝕋" => (𝔨) ⧸ P.compactLevi.toSubmodule
local notation "𝓘" => Fin (p+2*m+q)
local notation "𝓝" => Node p m

theorem bracket_entry (x : 𝔨) (a b : Root p m) :
    r.entries ⁅x,r.single a⁆ b = bracketEntry (r.mat x) a b := by
  change H.coords.lie ⁅x.val,(r.single a).val⁆ (r.idx (Wedge.pair b).1)
    (r.idx (Wedge.pair b).2) = _
  rw [H.coords.lie.map_lie,r.single_matrix,LieRing.of_associative_ring_bracket,
    Matrix.sub_apply,bracketEntry]
  split_ifs <;> simp [*,Matrix.mul_apply,Matrix.single_apply] <;> rfl

theorem basis_action (x : 𝔩) (a : Root p m) :
    r.coordinates (quotientAdjointLieHom (𝔩) x (r.coordinates.symm (base p m a))) =
      action (r.mat x.val) (base p m a) := by
  have he : r.coordinates.symm (base p m a) = P.compactLevi.toSubmodule.mkQ (r.single a) := by
    apply r.coordinates.injective
    rw [LinearEquiv.apply_symm_apply,r.coordinate_mk,r.entries_single,base,Pi.basisFun_apply]
  rw [he]
  change r.coordinates (P.compactLevi.toSubmodule.mkQ ⁅x.val,r.single a⁆) = _
  rw [r.coordinate_mk,base,Pi.basisFun_apply]
  funext b
  rw [r.bracket_entry,Wedge.formula (r.blocks x)]

theorem acts (x : 𝔩) (v : 𝕋) :
    r.coordinates (quotientAdjointLieHom (𝔩) x v) = action (r.mat x.val) (r.coordinates v) := by
  have e : r.coordinates.toLinearMap.comp
      ((quotientAdjointLieHom (𝔩) x).comp r.coordinates.symm.toLinearMap) =
      action (r.mat x.val) := (base p m).ext (r.basis_action x)
  have h := LinearMap.congr_fun e (r.coordinates v)
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at h
  exact h

def exterior (j : ℕ) : (⋀[ℂ]^j (𝕋)) ≃ₗ[ℂ] Exterior p m j :=
  LinearEquiv.ofLinearMap (exteriorPower.map j r.coordinates.toLinearMap)
    (exteriorPower.map j r.coordinates.symm.toLinearMap)
    ((exteriorPower.map_comp (n := j) _ _).symm.trans
      ((congrArg (exteriorPower.map j) r.coordinates.comp_symm).trans exteriorPower.map_id))
    ((exteriorPower.map_comp (n := j) _ _).symm.trans
      ((congrArg (exteriorPower.map j) r.coordinates.symm_comp).trans exteriorPower.map_id))

theorem exterior_action (x : 𝔩) (j : ℕ) (v : ⋀[ℂ]^j (𝕋)) :
    r.exterior j (relativeExteriorAction (𝔩) j x v) =
      exteriorAction (action (r.mat x.val)) j (r.exterior j v) :=
  exteriorAction_natural r.coordinates.toLinearMap (quotientAdjointLieHom (𝔩) x)
    (action (r.mat x.val)) (r.acts x) j v

section
/-! ## The compact Levi generators and their matrices -/

open Invariant

theorem top_mat (x : 𝔨) : r.mat (r.factor.S.a.lie x) = r.mat x := by
  ext i j
  change H.coords.lie (RowProjection.lie true H x).val (r.idx i) (r.idx j) = _
  rw [RowProjection.entry_lie,if_pos]
  · rfl
  · exact iff_of_true (first_lt _) rfl

theorem mat_unit (i j : 𝓝) :
    r.mat (generator H (r.order i) (r.order j)) = Matrix.single i j 1 := by
  ext a b
  change H.coords.lie (generator H (r.order i) (r.order j)).val (r.idx a) (r.idx b) = _
  rw [RowProjection.matrix]
  change (Matrix.single (r.idx i) (r.idx j) (1 : ℂ)) _ _ = _
  simp only [Matrix.single_apply,r.idx_inj.eq_iff]

theorem grade_mat : r.mat (Rows.diag H P.heights) = D p m := by
  ext i j
  change H.coords.lie (Rows.diag H P.heights).val (r.idx i) (r.idx j) = _
  rw [Rows.diag_matrix,D,Matrix.diagonal_apply,Matrix.diagonal_apply]
  simp only [r.idx_inj.eq_iff,Parabolic.heights,r.heights,Int.cast_sub,Int.cast_one,Int.cast_natCast]

theorem fixed_grading : r.factor.S.a.lie (Rows.diag H P.heights) = Rows.diag H P.heights := by
  apply Subtype.ext
  apply H.coords.lie.injective
  change H.coords.lie (RowProjection.lie true H (Rows.diag H P.heights)).val =
    H.coords.lie (Rows.diag H P.heights).val
  ext i j
  rw [RowProjection.entry_lie,Rows.diag_matrix]
  split
  · rfl
  · next hi =>
      obtain ⟨a,rfl⟩ := second_range.mpr (le_of_not_gt (fun h ↦ hi (iff_of_true h rfl)))
      rw [Matrix.diagonal_apply,Parabolic.heights,r.bot_mid s]
      simp

theorem realize (a : Generator p m) :
    ∃ x : 𝔩, (r.factor.S.a.lie x.val).val = (r.element a).val ∧ r.mat x.val = a.mat := by
  suffices ∃ x : 𝔨, x.val = (r.element a).val ∧ r.factor.S.a.lie x = x ∧ r.mat x = a.mat by
    obtain ⟨x,hx,hf,hm⟩ := this
    exact ⟨⟨x,(P.mem_compactLevi _).mpr (hx.symm ▸ (r.element a).property)⟩,
      (congrArg Subtype.val hf).trans hx,hm⟩
  cases a with
  | grading => exact ⟨_,rfl,r.fixed_grading,r.grade_mat⟩
  | _ => exact ⟨_,rfl,r.factor.fix _ _,r.mat_unit _ _⟩
end

end Sorting
end Relative
end

/-! ## Linearity of the action of the compact Lie algebra in relative coordinates -/

namespace Relative.Wedge
open ClassicalFPP.LieCochain
variable {j : ℕ}



def positiveMap : Mat p m →ₗ[ℂ] Matrix (Pos p m) (Pos p m) ℂ where
  toFun := positive
  map_add' X Y := by
    ext a b
    simp only [positive,Matrix.of_apply,Matrix.add_apply]
    split_ifs <;> abel
  map_smul' c X := by
    ext a b
    simp only [positive,Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split_ifs <;> simp [mul_sub]

def tangentMap : Mat p m →ₗ[ℂ] Module.End ℂ (Tangent p m) where
  toFun := action
  map_add' X Y := by
    change Matrix.toLin' (Matrix.fromBlocks (positiveMap (X+Y)) 0 0
      (-(positiveMap (X+Y)).transpose)) = _
    rw [map_add]
    simp only [action,← map_add,Matrix.fromBlocks_add,Matrix.transpose_add,
      neg_add,positiveMap,LinearMap.coe_mk,AddHom.coe_mk,add_zero]
  map_smul' c X := by
    change Matrix.toLin' (Matrix.fromBlocks (positiveMap (c • X)) 0 0
      (-(positiveMap (c • X)).transpose)) = _
    rw [map_smul]
    simp only [action,← map_smul,Matrix.fromBlocks_smul,Matrix.transpose_smul,
      smul_neg,positiveMap,LinearMap.coe_mk,AddHom.coe_mk,smul_zero,RingHom.id_apply]

end Relative.Wedge

end Upq.Aq

end
