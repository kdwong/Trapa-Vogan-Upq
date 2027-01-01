import Upq.Aq.FactorIntertwiners

/-! # Partial evaluation on a simple factor of a Levi module -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks.Multiplicity

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def slice (l : Module.Dual ℂ V) : V ⊗[ℂ] W →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap.comp (l.rTensor W)

theorem slice_mul (l : Module.Dual ℂ V) (v : V) (w : W) :
    slice l (v ⊗ₜ[ℂ] w) = l v • w := rfl

theorem slice_exists {z : V ⊗[ℂ] W} (hz : z ≠ 0) :
    ∃ l : Module.Dual ℂ V, slice l z ≠ 0 := by
  let b := Module.Free.chooseBasis ℂ V
  let c := Module.Free.chooseBasis ℂ W
  have h (i j) : (b.tensorProduct c).repr z (i,j) = c.repr (slice (b.coord i) z) j := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z y h k => simp only [map_add,Finsupp.add_apply,h,k]
    | tmul v w => simp [slice_mul,mul_comm]
  by_contra! hn
  apply hz
  apply (b.tensorProduct c).repr.injective
  ext ⟨i,j⟩
  simp only [h,hn,map_zero,Finsupp.zero_apply]

end

variable {p q r s : ℕ} {G : UnitaryPair p q} {K : UnitaryPair r s}
  {I : Columns} {P : Parabolic G I} {Z : Representations.{0} P.pair}
  {k : Fin I.length} {T : Representations.{0} K.pair}
  {u : Nest.Within P.layout k r s}

local notation "E" => evaluation u K T Z
local notation "A" => space u K T Z

/-- Evaluation on a single tensor factor commutes with every matrix
unit of the other factors. -/
theorem partial_evaluation {z : Z.V} (hz : z ≠ 0) (hb : Function.Bijective E) :
    ∃ f : Z.V →ₗ[ℂ] A, f z ≠ 0 ∧
      ∀ {i j : Fin (p+q)} (h : P.layout.block i = P.layout.block j),
        P.layout.block i ≠ k → ∀ v x, (f (Z.action (P.unitAt h) v)).val x =
          Z.action (P.unitAt h) ((f v).val x) := by
  let e := LinearEquiv.ofBijective E hb
  obtain ⟨l,hl⟩ := slice_exists (show e.symm z ≠ 0 from
    (map_ne_zero_iff _ e.symm.injective).mpr hz)
  let f : Z.V →ₗ[ℂ] A := (slice l).comp e.symm.toLinearMap
  have hu (y : T.V) (g : A) : f (g.val y) = l y • g := by
    change slice l (e.symm (e (y ⊗ₜ[ℂ] g))) = _
    rw [LinearEquiv.symm_apply_apply,slice_mul]
  refine ⟨f,hl,?_⟩
  intro i j h hi v x
  obtain ⟨w,rfl⟩ := hb.2 v
  let B := Z.action (P.unitAt h)
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,Submodule.coe_add,LinearMap.add_apply,ha,hb]
  | tmul y g =>
    let a : A := ⟨B.comp g.val,fun ij t ↦ by
      rw [LinearMap.comp_apply,g.property ij t,LinearMap.comp_apply]
      exact LinearMap.congr_fun (commutes (Z := Z) u h hi ij).eq (g.val t)⟩
    change (f (a.val y)).val x = B ((f (g.val y)).val x)
    rw [hu,hu]
    exact (map_smul B (l y) (g.val x)).symm

end Upq.Aq.Blocks.Multiplicity
end
