import Upq.Aq.RealCenter
import Upq.Aq.CyclicFactor
import Upq.Aq.SelectExterior

/-! # The infinitesimal character of the principal series and its composition factors -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

open scoped InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a : Axial p q h} {M : Representations.{0} G.pair}
local notation "Mat" => UnitaryMatrixLie p q
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Mat)

open Representations

private theorem central_map (M : Representations.{0} G.pair) (z : Z) (c : ℂ) (X : G.g) (v : M.V) :
    let A := lift (G.coords.matrixAction M) z.val - c • LinearMap.id
    A (M.action X v) = M.action X (A v) := by
  let d := G.coords.matrixAction M
  let Y := G.coords.lie X
  have he : d Y = M.action X := congrArg M.action (G.coords.lie.symm_apply_apply X)
  have h := congrArg (lift d) ((Subalgebra.mem_center_iff.mp z.property)
    (UniversalEnvelopingAlgebra.ι ℂ Y))
  rw [map_mul,map_mul,UniversalEnvelopingAlgebra.lift_ι_apply,he] at h
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul]
  exact congrArg (· - c • M.action X v) (DFunLike.congr_fun h.symm v)

/-- The highest coefficient determines evaluation by residual
irreducibility. Compact reciprocity then detects the central action
on the whole induced representation. -/
theorem Induced.spectrum (H : Induced a σ (Fibre.standard p σ x) M)
    (hx : Antitone (remaining p x)) : Spectrum G M (enum x) := by
  obtain ⟨F,hne,hf⟩ := H.central_coefficient hx
  refine ⟨a.row σ x,a.row_entries σ x,Central.row_iff.mpr ?_⟩
  intro z v
  let c := Central.character (a.row σ x) z
  let A := lift (G.coords.matrixAction M) z.val - c • LinearMap.id
  have ha (X : G.g) (v : M.V) : A (M.action X v) = M.action X (A v) := central_map M z c X v
  have hs : (residualSpace p x).Stable (H.ev.comp A).range := by
    rintro i j _ ⟨w,rfl⟩
    refine ⟨a.units G M (rest i) (rest j) w,?_⟩
    have e : A (a.units G M (rest i) (rest j) w) = a.units G M (rest i) (rest j) (A w) :=
      ha _ _
    rw [LinearMap.comp_apply,e,H.covariant (rest i) (rest j) le_rfl]
    rfl
  have hz : (H.ev.comp A).range = ⊥ := by
    by_contra h
    have ho := LinearMap.range_eq_top.mp ((residual_simple hx).irreducible _ hs h)
    apply hne
    apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := ho w
    simp only [A,c,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.id_apply,map_sub,map_smul,hf,smul_eq_mul,sub_self,LinearMap.zero_apply,mul_zero]
  apply sub_eq_zero.mp
  refine H.faithful (S := A.range) ?_ ?_ (LinearMap.mem_range_self A v)
  · rintro i j _ _ ⟨w,rfl⟩
    exact ⟨G.units M i j w,ha _ _⟩
  rw [LinearMap.range_le_ker_iff]
  exact LinearMap.range_eq_bot.mp hz

end Upq.Aq.Pf.Isotropic
end
