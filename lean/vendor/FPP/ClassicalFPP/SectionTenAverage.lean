import ClassicalFPP.SectionTenExact

/-! Averaging over the kernel of a finite central quotient. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen.CentralQuotient

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {r : J.CompactMap H} (q : CentralQuotient r)

def average (q : CentralQuotient r) (X : GK.{0} J) : Module.End ℂ X.V :=
  letI := q.finite
  letI := Fintype.ofFinite r.hom.ker
  (Fintype.card r.hom.ker : ℂ)⁻¹ • ∑ y : r.hom.ker, X.compactAction y.val

theorem average_apply (X : GK.{0} J) (v : X.V) :
    letI := q.finite
    letI := Fintype.ofFinite r.hom.ker
    q.average X v = (Fintype.card r.hom.ker : ℂ)⁻¹ • ∑ y : r.hom.ker, X.compactAction y.val v := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply]

theorem average_fixed (X : GK.{0} J) (v : X.V) (z : r.hom.ker) :
    X.compactAction z.val (q.average X v) = q.average X v := by
  let _ := q.finite
  let _ := Fintype.ofFinite r.hom.ker
  rw [q.average_apply, map_smul, map_sum]
  congr 1
  exact (Finset.sum_congr rfl fun y _ ↦
    LinearMap.congr_fun (map_mul X.compactAction z.val y.val).symm v).trans
    (Equiv.sum_comp (Equiv.mulLeft z) (fun y : r.hom.ker ↦ X.compactAction y.val v))

theorem average_identity (X : GK.{0} J) (v : X.V)
    (h : ∀ y : r.hom.ker, X.compactAction y.val v = v) : q.average X v = v := by
  let _ := q.finite
  let _ := Fintype.ofFinite r.hom.ker
  have hn : (Fintype.card r.hom.ker : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [q.average_apply]
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hn]

/-- Averaging is natural for all morphisms of the ambient category. -/
def projection (q : CentralQuotient r) : 𝟭 (GK.{0} J) ⟶ 𝟭 (GK.{0} J) where
  app X := GK.ofLinear (q.average X) (by
    intro k v
    change q.average X (X.compactAction k v) = X.compactAction k (q.average X v)
    rw [q.average_apply, q.average_apply, map_smul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun y _ ↦
      GK.group ((q.central_action y).action.app X) k v)) (by
    intro x v
    change q.average X (X.lieAction x v) = X.lieAction x (q.average X v)
    rw [q.average_apply, q.average_apply, map_smul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun y _ ↦
      GK.lie ((q.central_action y).action.app X) x v))
  naturality X Y f := by
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    change q.average Y (GK.linear f v) = GK.linear f (q.average X v)
    rw [q.average_apply, q.average_apply, map_smul, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun y _ ↦ (GK.group f y.val v).symm)

theorem projection_id (X : GK.{0} J) :
    q.projection.app X = 𝟙 X ↔ TrivialOnKernel r X := by
  constructor
  · intro he z v
    have h : q.average X v = v := LinearMap.congr_fun (congrArg GK.linear he) v
    simpa only [h] using q.average_fixed X v z
  intro h
  exact GK.hom_ext (LinearMap.ext fun v ↦ q.average_identity X v (fun z ↦ h z v))

theorem idempotent (X : GK.{0} J) :
    q.projection.app X ≫ q.projection.app X = q.projection.app X :=
  GK.hom_ext (LinearMap.ext fun v ↦ q.average_identity X _ (q.average_fixed X v))

end ClassicalFPP.SectionTen.CentralQuotient
