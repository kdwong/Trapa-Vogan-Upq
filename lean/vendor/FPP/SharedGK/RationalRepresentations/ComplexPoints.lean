import SharedGK.RationalRepresentations.SeparatingPoints
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.Comodules

/-! Recovery of the full right coaction from the rational action on complex points. -/

noncomputable section
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV
variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V] (G : ComplexAffineGroup K)

def asComodule {A : Type*} [CommRing A] [HopfAlgebra ℂ A] (c : TauCeti.Comodule ℂ A V) :
    Langlands.AlgebraicGeometry.Comodule ℂ A V where
  coaction := c.coact
  coassoc := by
    let _ := c
    apply LinearMap.ext
    intro v
    exact (TensorProduct.assoc ℂ V A A).eq_symm_apply.mpr
      (TauCeti.Comodule.coassoc_apply (R := ℂ) (C := A) v)
  counit := by
    let _ := c
    apply LinearMap.ext
    intro v
    change TensorProduct.rid ℂ V (Coalgebra.counit.lTensor V (c.coact v)) = v
    rw [TauCeti.Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]

theorem separates : SeparatingPointFamily G.point :=
  fun _ _ h ↦ G.separates h

/-- The group law of the specified points is convolution in the same order. -/
def points : K →* WithConv (G.Coord →ₐ[ℂ] ℂ) where
  toFun k := toConv (G.point k)
  map_one' := by
    rw [G.point_one]
    rfl
  map_mul' k l := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    rw [ofConv_toConv, G.point_mul, AlgHom.convMul_apply]
    change G.point k (LinearMap.tensorComponent (G.point l).toLinearMap
      (Coalgebra.comul a)) = _
    generalize Coalgebra.comul (R := ℂ) a = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [LinearMap.tensorComponent_tmul, smul_eq_mul, mul_comm]

/-- Evaluation in the shared category, on the original vector space. -/
abbrev evaluated (c : TauCeti.Comodule ℂ G.Coord V) :=
  (Langlands.HarishChandra.comoduleEquivalence G).functor.obj
    ⟨ModuleCat.of ℂ V, asComodule c⟩

def action (c : TauCeti.Comodule ℂ G.Coord V) : Representation ℂ K V :=
  (evaluated G c).obj.ρ

theorem action_apply (c : TauCeti.Comodule ℂ G.Coord V) (k : K) :
    action G c k = atPoint (G.point k) c := rfl

theorem rational (c : TauCeti.Comodule ℂ G.Coord V) : G.IsRational (action G c) :=
  (evaluated G c).property

theorem hasDifferential (c : TauCeti.Comodule ℂ G.Coord V) (Y : G.Lie) :
    letI := c
    G.HasDifferential (action G c) Y (TauCeti.Comodule.coactComponent (G.tangent Y)) :=
  G.hasDifferential_of_coaction (asComodule c) (fun _ ↦ rfl) Y

variable {G} {ρ : Representation ℂ K V}

/-- The two coaction conventions differ only by the tensor associator and unitor. -/
def comoduleEquiv {A : Type*} [CommRing A] [HopfAlgebra ℂ A] :
    TauCeti.Comodule ℂ A V ≃ Langlands.AlgebraicGeometry.Comodule ℂ A V where
  toFun := asComodule
  invFun δ := by
    refine ⟨δ.coaction, LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_⟩
    · exact (TensorProduct.assoc ℂ V A A).eq_symm_apply.mp (LinearMap.congr_fun δ.coassoc v)
    · apply (TensorProduct.rid ℂ V).injective
      change TensorProduct.rid ℂ V (Coalgebra.counit.lTensor V (δ.coaction v)) =
        TensorProduct.rid ℂ V (v ⊗ₜ[ℂ] (1 : ℂ))
      rw [TensorProduct.rid_tmul, one_smul]
      exact LinearMap.congr_fun δ.counit v
  left_inv _ := rfl
  right_inv _ := rfl

/-- Rationality on all components is equivalent to a unique algebraic coaction. -/
theorem rational_iff_unique_coaction :
    G.IsRational ρ ↔ ∃! c : TauCeti.Comodule ℂ G.Coord V, action G c = ρ := by
  let e := (comoduleEquiv (V := V)).trans (G.comoduleEquivRational V)
  constructor
  · intro h
    refine ⟨e.symm ⟨ρ, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨ρ, h⟩), ?_⟩
    exact fun d hd ↦ (e.eq_symm_apply).mpr (Subtype.ext hd)
  · rintro ⟨c, rfl, _⟩
    exact rational G c

end ClassicalFPP.ABPTV
