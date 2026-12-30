import SharedGK.Modules.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.ParabolicPBW

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {p l m : LieSubalgebra ℂ g} (hc : IsCompl p.toSubmodule m.toSubmodule)
  (r : p →ₗ⁅ℂ⁆ l)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

private abbrev augmentation (m : LieSubalgebra ℂ g) : U m →ₐ[ℂ] ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ (0 : m →ₗ⁅ℂ⁆ ℂ)

/-- The relative PBW projection is the Levi retraction on the parabolic
factor and the augmentation on the opposite nilradical factor. -/
def projection : U g →ₗ[ℂ] U l :=
  (TensorProduct.rid ℂ (U l)).toLinearMap.comp
    ((TensorProduct.map (inc r).toLinearMap (augmentation m).toLinearMap).comp
      (LieSubalgebra.mulEquiv p m hc).symm.toLinearMap)

theorem projection_mul (a : U p) (b : U m) :
    projection hc r (inc p.incl a * inc m.incl b) = augmentation m b • inc r a := by
  unfold projection
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieSubalgebra.mulEquiv_symm_mul,
    TensorProduct.map_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply]

@[simp] theorem projection_one : projection hc r 1 = 1 := by
  simpa using projection_mul hc r 1 1

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A Lie homomorphism compatible with both parabolic decompositions and
their Levi retractions commutes with the relative enveloping projections. -/
theorem projection_natural
    {g' : Type*} [LieRing g'] [LieAlgebra ℂ g']
    {p' l' m' : LieSubalgebra ℂ g'} (hc' : IsCompl p'.toSubmodule m'.toSubmodule)
    (r' : p' →ₗ⁅ℂ⁆ l') (f : g' →ₗ⁅ℂ⁆ g)
    (fp : p' →ₗ⁅ℂ⁆ p) (fm : m' →ₗ⁅ℂ⁆ m) (fl : l' →ₗ⁅ℂ⁆ l)
    (hp : f.comp p'.incl = p.incl.comp fp)
    (hm : f.comp m'.incl = m.incl.comp fm)
    (hr : r.comp fp = fl.comp r') :
    (projection hc r).comp (inc f).toLinearMap =
      (inc fl).toLinearMap.comp (projection hc' r') := by
  have hp' (a : U p') : inc f (inc p'.incl a) = inc p.incl (inc fp a) := by
    simpa only [TauCeti.UniversalEnvelopingAlgebra.map_comp, AlgHom.comp_apply] using
      DFunLike.congr_fun (congrArg inc hp) a
  have hm' (a : U m') : inc f (inc m'.incl a) = inc m.incl (inc fm a) := by
    simpa only [TauCeti.UniversalEnvelopingAlgebra.map_comp, AlgHom.comp_apply] using
      DFunLike.congr_fun (congrArg inc hm) a
  have hr' (a : U p') : inc r (inc fp a) = inc fl (inc r' a) := by
    simpa only [TauCeti.UniversalEnvelopingAlgebra.map_comp, AlgHom.comp_apply] using
      DFunLike.congr_fun (congrArg inc hr) a
  have he : (augmentation m).comp (inc fm) = augmentation m' := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change augmentation m (inc fm (ι x)) = augmentation m' (ι x)
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    simp [augmentation]
  have he' (a : U m') : augmentation m (inc fm a) = augmentation m' a :=
    DFunLike.congr_fun he a
  let F := (projection hc r).comp (inc f).toLinearMap
  let G := (inc fl).toLinearMap.comp (projection hc' r')
  change F = G
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := (LieSubalgebra.mulEquiv p' m' hc').surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [LieSubalgebra.mulEquiv_tmul]
    change projection hc r (inc f (inc p'.incl a * inc m'.incl b)) =
      inc fl (projection hc' r' (inc p'.incl a * inc m'.incl b))
    rw [map_mul, hp', hm', projection_mul, projection_mul, map_smul, he', hr']

private theorem ext_pbw (hc : IsCompl p.toSubmodule m.toSubmodule) (F G : U g →ₗ[ℂ] U l)
    (h : ∀ a b, F (inc p.incl a * inc m.incl b) = G (inc p.incl a * inc m.incl b)) :
    F = G := by
  apply LinearMap.ext
  intro u
  obtain ⟨t, rfl⟩ := (LieSubalgebra.mulEquiv p m hc).surjective u
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [LieSubalgebra.mulEquiv_tmul]; exact h a b
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Left multiplication by the parabolic acts through its Levi retraction. -/
theorem projection_left (a : U p) (u : U g) :
    projection hc r (inc p.incl a * u) = inc r a * projection hc r u := by
  let π := projection hc r
  have he : π.comp (LinearMap.mulLeft ℂ (inc p.incl a)) =
      (LinearMap.mulLeft ℂ (inc r a)).comp π := by
    apply ext_pbw hc
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, π]
    rw [← mul_assoc, ← map_mul, projection_mul, projection_mul, map_mul, mul_smul_comm]
  exact LinearMap.congr_fun he u

theorem projection_right_radical (u : U g) (b : U m) :
    projection hc r (u * inc m.incl b) = augmentation m b • projection hc r u := by
  let π := projection hc r
  have he : π.comp (LinearMap.mulRight ℂ (inc m.incl b)) =
      augmentation m b • π := by
    apply ext_pbw hc
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, π]
    rw [mul_assoc, ← map_mul, projection_mul, projection_mul, map_mul, smul_smul, mul_comm]
  exact LinearMap.congr_fun he u

/-- Right multiplication by a generator of the opposite nilradical
is killed by the relative projection. -/
theorem projection_right_radical_ι (u : U g) (X : m) :
    projection hc r (u * ι (X : g)) = 0 := by
  have hi : inc m.incl (ι X) = ι (X : g) :=
    TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ m.incl X
  rw [← hi, projection_right_radical]
  simp

/-- Right multiplication by the Levi is compatible with the relative
projection because the Levi normalizes the opposite nilradical. -/
theorem projection_right_levi (h : l ≤ p)
    (hr : ∀ X : l, r (LieSubalgebra.inclusion h X) = X)
    (hn : ∀ (X : l) (Y : m), ⁅(X : g), (Y : g)⁆ ∈ m)
    (X : l) (u : U g) :
    projection hc r (u * ι (X : g)) = projection hc r u * ι X := by
  let π := projection hc r
  have hmove (b : U m) (v : U g) :
      π (v * inc m.incl b * ι (X : g)) = augmentation m b • π (v * ι (X : g)) := by
    induction b using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | «ι» Y =>
        let D : m := ⟨⁅(X : g), (Y : g)⁆, hn X Y⟩
        have hd : inc m.incl (ι D) = ι (X : g) * inc m.incl (ι Y) -
            inc m.incl (ι Y) * ι (X : g) := by
          rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
            TauCeti.UniversalEnvelopingAlgebra.map_ι]
          change ι ⁅(X : g), (Y : g)⁆ = _
          rw [LieHom.map_lie, Ring.lie_def]
          rfl
        have he : v * inc m.incl (ι Y) * ι (X : g) =
            v * ι (X : g) * inc m.incl (ι Y) - v * inc m.incl (ι D) := by
          rw [hd]
          noncomm_ring
        rw [he, map_sub, projection_right_radical, projection_right_radical]
        simp
    | algebraMap c =>
        rw [(inc m.incl).commutes, (augmentation m).commutes, Algebra.algebraMap_self,
          RingHom.id_apply, ← Algebra.commutes c v, ← Algebra.smul_def, smul_mul_assoc, map_smul]
    | add a b ha hb =>
        simp only [map_add, mul_add, add_mul, ha, hb, add_smul]
    | mul a b ha hb =>
        simp only [map_mul, ← mul_assoc, hb, ha, smul_smul, mul_comm]
  have he : π.comp (LinearMap.mulRight ℂ (ι (X : g))) =
      (LinearMap.mulRight ℂ (ι X)).comp π := by
    apply ext_pbw hc
    intro a b
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [hmove, projection_mul, smul_mul_assoc]
    have hi : ι (X : g) = inc p.incl (ι (LieSubalgebra.inclusion h X)) := by
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
      rfl
    rw [hi, projection_left, ← mul_one (inc p.incl (ι (LieSubalgebra.inclusion h X)))]
    rw [projection_left, projection_one, mul_one, TauCeti.UniversalEnvelopingAlgebra.map_ι, hr]
  exact LinearMap.congr_fun he u

end ClassicalFPP.ParabolicPBW
