import Upq.Aq.IntermediateDegree
import Upq.Aq.ScalarDiagonal

/-! # The intermediate degree as a module for the outer parabolic -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing
open UnitaryMatrixCoordinates ABPTV
variable {p q r s : ℕ} {A B I : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {P : Parabolic H A} {Q : Parabolic H B} {R : Parabolic G I}
  {k : Fin B.length} {u : Within Q.layout k p q}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Compatible
open Within Outer
variable (h : Compatible P Q R u)

variable {X : Representations.{0} G.pair} {V : Representations.{0} Q.pair}
  {W : Representations.{0} R.pair}

theorem extract_projection (x : Q.N.parabolic) :
    G.coords.lie.symm ((H.coords.lie (Q.N.projection x).val).submatrix u.idx u.idx) =
      u.extract G x := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie _
  rw [G.coords.lie.apply_symm_apply,extract_eq,corner_matrix]
  ext i j
  exact (Q.projection_entries x _ _).trans (if_pos
    (((u.range (u.idx i)).mp ⟨i,rfl⟩).trans ((u.range (u.idx j)).mp ⟨j,rfl⟩).symm))

theorem normalized_product (hv : Within.Product G Q u X V) :
    ∃ f : X.V ≃ₗ[ℂ] V.V, ∀ x v, (Q.N.normalizedInflationFunctor.obj V).action x (f v) =
      f (X.action (u.extract G x) v) + (twist Q).differential x • f v := by
  obtain ⟨f,hf,_⟩ := hv
  refine ⟨f,fun x v ↦ ?_⟩
  rw [normalized_action,hf,extract_projection,trace_projection,twist_diff,add_smul,add_assoc]

set_option maxHeartbeats 600000 in
theorem product_iso {Y : Representations.{0} Q.N.parabolicPair}
    (hv : Within.Product G Q u X V)
    (e : (cut Q k).obj Y ≅ pairCharacterTwist (normalized Q k) ((u.large G).inflate.obj X)) :
    Nonempty (Y ≅ Q.N.normalizedInflationFunctor.obj V) := by
  obtain ⟨f,hf⟩ := normalized_product hv
  let a : Y.V ≃ₗ[ℂ] X.V := ((forgetLinear (P := stagePair Q k)).mapIso e).toLinearEquiv
  have ha (x : subalgebra (Q := Q) (k := k)) (v : Y.V) :
      a (Y.action x.val v) = X.action (u.extract G x.val) (a v) + (twist Q).differential x.val • a v :=
    ((morphism_intertwines e.hom).1 x v).trans (pairCharacterTwist_action _ _ _ _)
  refine ⟨isoOfLinearEquiv (a.trans f) (extend_intertwiner
    (Y := Y) (Z := Q.N.normalizedInflationFunctor.obj V) (k := k) (a.trans f) ?_
    (c := (twist Q).differential (diagonalElement Q k).val) ?_)⟩
  · intro x v
    change f (a (Y.action x.val v)) = (Q.N.normalizedInflationFunctor.obj V).action x.val (f (a v))
    rw [ha,map_add,map_smul,hf]
  intro v
  obtain ⟨w,rfl⟩ := f.surjective v
  rw [hf,extract_diagonal,map_zero,LinearMap.zero_apply,map_zero,zero_add]

theorem vanishes (hc : Concentrated R W) {n : ℕ} (hn : n ≠ R.N.degree) :
    Limits.IsZero ((h.gamma n).obj (h.innerCoind W)) := by
  let e := h.derivedIso n (R.N.normalizedCoinductionFunctor.obj W)
  let a : ((h.gamma n).obj (h.innerCoind W)).V ≃ₗ[ℂ]
      ((R.N.rightInductionFunctor G.algebraic.preservesBracket n).obj W).V :=
    ((forgetLinear (P := stagePair Q k)).mapIso e).toLinearEquiv
  let := hc n hn
  exact (zero_iff _).mpr a.injective.subsingleton

theorem identifies {n : ℕ}
    (he : X ≅ (R.N.rightInductionFunctor G.algebraic.preservesBracket n).obj W)
    (hv : Within.Product G Q u X V) :
    Nonempty ((h.gamma n).obj (h.innerCoind W) ≅ Q.N.normalizedInflationFunctor.obj V) :=
  product_iso hv (h.derivedIso n (R.N.normalizedCoinductionFunctor.obj W) ≪≫
    (characterTwistFunctor (normalized Q k)).mapIso ((u.large G).inflate.mapIso he.symm))

end Compatible
end Upq.Aq.Nest
end
