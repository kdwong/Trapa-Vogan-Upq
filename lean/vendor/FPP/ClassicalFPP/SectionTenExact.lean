import ClassicalFPP.SectionTenCover

/-! Inflation is exact and fully faithful. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {r : J.CompactMap H}

theorem TrivialOnKernel.of_iso {X Y : GK.{0} J} (h : TrivialOnKernel r X) (e : X ≅ Y) :
    TrivialOnKernel r Y := by
  intro z v
  obtain ⟨w, rfl⟩ := GK.surjective e.hom v
  exact (GK.group e.hom z.val w).symm.trans (congrArg (GK.linear e.hom) (h z w))

theorem TrivialOnKernel.of_mono {X Y : GK.{0} J} (h : TrivialOnKernel r Y)
    (f : X ⟶ Y) [Mono f] : TrivialOnKernel r X := by
  intro z v
  apply GK.injective f
  exact (GK.group f z.val v).trans (h z _)

namespace CentralQuotient
variable (q : CentralQuotient r)

include q in
theorem image (X : GK.{0} J) : r.restrict.essImage X ↔ TrivialOnKernel r X := by
  refine ⟨?_, q.descent X⟩
  rintro ⟨Y,⟨e⟩⟩
  exact (trivial_restrict r Y).of_iso e

/-- Every morphism of the inflated modules is already a morphism downstairs. -/
def fullyFaithful (q : CentralQuotient r) : r.restrict.FullyFaithful where
  preimage {X Y} f := GK.ofLinear (GK.linear (X := r.restrict.obj X)
    (Y := r.restrict.obj Y) f) (by
    intro k v
    obtain ⟨j,rfl⟩ := q.surjective k
    exact GK.group f j v) (fun x v ↦ GK.lie f x v)
  map_preimage _ := GK.hom_ext rfl
  preimage_map _ := GK.hom_ext rfl

end CentralQuotient

theorem restriction_exact (r : J.CompactMap H) : r.restrict.PreservesHomology := by
  have : r.restrict.PreservesMonomorphisms :=
    ⟨fun f _ ↦ GK.mono_of_injective (r.restrict.map f) (GK.injective f)⟩
  have : r.restrict.IsLeftAdjoint := ⟨_, ⟨r.zuckermanAdjunction⟩⟩
  exact r.restrict.preservesHomology_of_preservesMonos_and_cokernels

end ClassicalFPP.SectionTen
