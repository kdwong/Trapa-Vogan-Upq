import ClassicalFPP.SectionTenZuckerman
import ClassicalFPP.ProductCoordinateTangent

/-! Pullbacks of closed compact subgroups. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen
set_option maxHeartbeats 900000

variable {K L K' L' g : Type} [Group K] [Group L] [Group K'] [Group L']
  [LieRing g] [LieAlgebra ℂ g] {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {H' : HarishChandraPair K' g} {J' : HarishChandraPair L' g}
  {r : J.CompactMap H} {s : J'.CompactMap H'} {p : H'.CompactMap H}

/-- A compact subgroup whose points and tangent algebra are the stabilizers of $v$. -/
structure Stabilizer (r : J.CompactMap H) (v : g) : Prop where
  injective : Function.Injective r.hom
  quotient : Function.Surjective r.coordinate
  points (k : K) : (∃ l, r.hom l = k) ↔ H.adjoint k v = v
  tangent (D : H.group.Lie) : (∃ E, r.tangent E = D) ↔ ⁅H.embedding D,v⁆ = 0

theorem eval_pull (r : J.CompactMap H) (l : L) (a : H.group.Coord) :
    J.group.point l (r.coordinate a) = H.group.point (r.hom l) a :=
  DFunLike.congr_fun (r.pullback l) a

theorem tangent_injective (r : J.CompactMap H) : Function.Injective r.tangent := by
  intro x y h
  apply J.injective
  rw [r.embedding]
  exact congrArg H.embedding h

/-- A bialgebra morphism descends through a surjective morphism when it
annihilates the defining ideal. -/
theorem bialgebra_factor {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [HopfAlgebra ℂ A] [HopfAlgebra ℂ B] [HopfAlgebra ℂ C] (r : A →ₐc[ℂ] B)
    (hr : Function.Surjective r) (p : A →ₐc[ℂ] C)
    (hk : RingHom.ker r.toAlgHom.toRingHom ≤ RingHom.ker p.toAlgHom.toRingHom) :
    ∃ f : B →ₐc[ℂ] C, f.comp r = p := by
  let q := r.toAlgHom.liftOfSurjective hr p.toAlgHom hk
  have hq : q.comp r.toAlgHom = p.toAlgHom := AlgHom.liftOfSurjective_comp _ hr _ hk
  have he (x : A) : q (r x) = p x := AlgHom.congr_fun hq x
  let f := BialgHom.ofAlgHom q (by
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hr y
    change Bialgebra.counitAlgHom ℂ C (q (r x)) = Bialgebra.counitAlgHom ℂ B (r x)
    rw [he]
    exact (AlgHom.congr_fun (BialgHom.counitAlgHom_comp p) x).trans
      (AlgHom.congr_fun (BialgHom.counitAlgHom_comp r) x).symm) (by
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hr y
    change Algebra.TensorProduct.map q q (Bialgebra.comulAlgHom ℂ B (r x)) =
      Bialgebra.comulAlgHom ℂ C (q (r x))
    have h : Bialgebra.comulAlgHom ℂ B (r x) =
        Algebra.TensorProduct.map r.toAlgHom r.toAlgHom (Bialgebra.comulAlgHom ℂ A x) :=
      (AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom r) x).symm
    rw [he, h]
    change ((Algebra.TensorProduct.map q q).comp
      (Algebra.TensorProduct.map r.toAlgHom r.toAlgHom)) (Bialgebra.comulAlgHom ℂ A x) = _
    rw [← Algebra.TensorProduct.map_comp, hq]
    exact AlgHom.congr_fun (BialgHom.map_comp_comulAlgHom p) x)
  exact ⟨f, by ext x; exact he x⟩

namespace Stabilizer
variable {v : g} (a : Stabilizer r v) (b : Stabilizer s v) (p : H'.CompactMap H)

include a b in
theorem lift_point (x : L') : ∃ y : L, r.hom y = p.hom (s.hom x) := by
  rw [a.points, ← p.adjoint]
  exact (b.points _).mp ⟨x,rfl⟩

include a b in
theorem coordinate : ∃ f : J.group.Coord →ₐc[ℂ] J'.group.Coord,
    f.comp r.coordinate = s.coordinate.comp p.coordinate := by
  apply bialgebra_factor _ a.quotient
  intro x hx
  change r.coordinate x = 0 at hx
  change s.coordinate (p.coordinate x) = 0
  apply J'.group.separates
  intro k
  obtain ⟨l, hl⟩ := a.lift_point b p k
  rw [eval_pull, eval_pull, ← hl, ← eval_pull, hx, map_zero, map_zero]

end Stabilizer
end ClassicalFPP.SectionTen
