import Upq.Aq.Concentration

/-! # Images of the Levi matrix units under evaluation -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
namespace Relative
open Rows Wedge ClassicalFPP.LieCochain
variable {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 (-(q:ℤ)) hn hm)}
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  {Y : Representations.{0} H.pair}
namespace ProductCoordinates
variable (C : ProductCoordinates X Z) (r : Sorting C.s)

section
attribute [local instance] AlgHom.convGroup

def convert : Z.V ≃ₗ[ℂ] X.V :=
  C.f.symm.trans (LowerPermutation.equiv G r.τ X)

theorem eval_eq (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.evaluated r v = C.convert r (P.ev Z v) := rfl

theorem eval_mid (i j : Fin p) (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.evaluated r ((P.N.normalizedCoinductionFunctor.obj Z).action (r.element (.mid i j)).val v) =
      G.units X (.inl i) (.inl j) (C.evaluated r v) := by
  have he := C.sorted r (.inl i) (.inl j) v
  rw [units] at he
  exact he

theorem eval_end {a b : Fin (p+2*m+q)}
    (he : P.layout.block a = P.layout.block b) (ho : (P.layout.block a).val ≠ 1)
    (z : ℂ) (hz : (if a = b then (P.weight a : ℂ) else 0) = z)
    (v : (P.N.normalizedCoinductionFunctor.obj Z).V) :
    C.evaluated r ((P.N.normalizedCoinductionFunctor.obj Z).action
      (H.coords.generatorUnit a b) v) = z • C.evaluated r v := by
  have h := (C.eval_outer_unit ho he v).trans (congrArg (· • C.eval v) hz)
  exact (congrArg (LowerPermutation.operator G r.τ X) h).trans (map_smul _ _ _)
end

/-! ## The weight of a cochain value on the exterior determinant -/

theorem det_fixed (f : Cochains r (P.N.normalizedCoinductionFunctor.obj Z) (middle p m)) :
    FixedUpper (G.units X) (C.evaluated r (atDet r (P.N.normalizedCoinductionFunctor.obj Z) f)) := by
  intro i j
  have hz : exteriorAction (Wedge.action (Generator.mid (m := m) i j).mat)
      (middle p m) (volume p m) = 0 := by rw [volume_action,Generator.mat,χ_middle,zero_smul]
  have h := (f.property (.mid i j) (volume p m)).symm.trans ((congrArg f.val hz).trans (map_zero _))
  rw [← C.eval_mid]
  exact (congrArg (C.evaluated r) h).trans (map_zero _)

set_option maxHeartbeats 550000 in
theorem eigen_eval (a : Generator p m) (v : (P.N.normalizedCoinductionFunctor.obj Z).V)
    (hv : FixedUpper (G.units X) (C.evaluated r v)) :
    C.evaluated r ((P.N.normalizedCoinductionFunctor.obj Z).action (r.element a).val v) =
      χ a.mat • C.evaluated r v := by
  cases a with
  | mid i j =>
    rw [C.eval_mid,hv i j,Generator.mat,χ_middle,zero_smul]
  | left i j =>
    refine C.eval_end r (Fin.ext ((r.left i).trans (r.left j).symm)) (by rw [r.left]; decide) _ ?_ v
    obtain ⟨h₁,h₂⟩ := first_weight (P := P) _ (r.left i)
    rw [Generator.mat,χ_left,Parabolic.weight,h₁,h₂]
    simp [first]
    split <;> ring
  | right i j =>
    refine C.eval_end r (Fin.ext ((r.right i).trans (r.right j).symm)) (by rw [r.right]; decide) _ ?_ v
    obtain ⟨h₁,h₂⟩ := last_weight (P := P) _ (r.right i)
    rw [Generator.mat,χ_right,Parabolic.weight,h₁,h₂]
    simp [first]
    split <;> ring
  | grading =>
    have he := (RationalCoinduction.inducingEvaluation_intertwines P.N.parabolic
      (P.N.normalizedInflationFunctor.obj Z) P.N.ambient_bracket).1 (P.into P.grading) v
    change P.ev Z ((P.N.normalizedCoinductionFunctor.obj Z).action P.grading.val v) =
      (P.N.normalizedInflationFunctor.obj Z).action (P.into P.grading) (P.ev Z v) at he
    rw [C.inducing_weight] at he
    change C.evaluated r ((P.N.normalizedCoinductionFunctor.obj Z).action P.grading.val v) = _
    rw [C.eval_eq,he,map_smul,C.eval_eq,Generator.mat,χ_D,← weight_positive,threshold p q m]

theorem lift_det (x : X.V) (hx : FixedUpper (G.units X) x) :
    ∃ v : (P.N.normalizedCoinductionFunctor.obj Z).V, C.evaluated r v = x ∧
      ∀ a : Generator p m, (P.N.normalizedCoinductionFunctor.obj Z).action (r.element a).val v = χ a.mat • v := by
  obtain ⟨σ,hσ,ha⟩ := P.lift_exists Z
  let y := (C.convert r).symm x
  have he (w : Z.V) : C.evaluated r (σ w) = C.convert r w := by rw [C.eval_eq,hσ]
  have hy : C.evaluated r (σ y) = x := (he y).trans ((C.convert r).apply_symm_apply _)
  refine ⟨σ y,hy,?_⟩
  intro a
  have h := C.eigen_eval r a (σ y) (by rwa [hy])
  let z : Z.V := (P.N.normalizedInflationFunctor.obj Z).action (P.into (r.element a)) y
  rw [ha] at h
  have h' := (he z).symm.trans (h.trans (congrArg (fun t ↦ χ a.mat • t) (he y)))
  rw [← map_smul] at h'
  exact (ha (r.element a) y).trans
    ((congrArg σ ((C.convert r).injective h')).trans (map_smul σ _ _))

/-! ## Evaluation of the cochains in the middle degree -/

def cochainMap : Cochains r (P.N.normalizedCoinductionFunctor.obj Z) (middle p m) →ₗ[ℂ] (W G X).V :=
  ((C.evaluated r).comp (atDet r (P.N.normalizedCoinductionFunctor.obj Z))).codRestrict (G.upperInvariants X)
    (C.det_fixed r)

set_option maxHeartbeats 600000 in
theorem bijective : Function.Bijective (C.cochainMap r) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply C.determined r f
    apply (C.convert r).injective
    rw [map_zero]
    exact congrArg Subtype.val hf
  intro x
  obtain ⟨v,hv,ha⟩ := C.lift_det r x.val x.property
  let f := (coefficient p m).smulRight v
  have hf : f ∈ cochains r (P.N.normalizedCoinductionFunctor.obj Z) (middle p m) := by
    intro a w
    symm
    change (P.N.normalizedCoinductionFunctor.obj Z).action (r.element a).val (coefficient p m w • v) =
      coefficient p m (exteriorAction (Wedge.action a.mat) (middle p m) w) • v
    rw [map_smul,ha,coefficient_action,smul_eq_mul,mul_smul,smul_comm]
  refine ⟨⟨f,hf⟩,Subtype.ext ?_⟩
  change C.evaluated r (coefficient p m (volume p m) • v) = x.val
  rw [value,one_smul,hv]

end ProductCoordinates
end Relative
end Upq.Aq

end
