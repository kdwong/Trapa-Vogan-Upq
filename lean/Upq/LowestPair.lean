import Upq.StableFamily

/-! # Orthogonality to the lowest copy -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {L M : Space n}
namespace StableFamily
variable (B : A.StableFamily) (F : A.Realization)

theorem compact_pair {S : L.V →ₗ[ℂ] F.Y.Y.V} {T : M.V →ₗ[ℂ] F.Y.Y.V}
    (hl : L.Rational) (hs : LowerMap L F.E S) (ht : LowerMap M F.E T) :
    ∃ f ∈ M.intertwiners L.E, ∀ u v, ⟪f u,v⟫_ℂ = F.H.toForm (T u) (S v) := by
  apply hl.riesz_intertwiner F.H.toForm S T
  intro i j u v
  rw [← hs.equiv,← ht.equiv]
  rw [F.G.units_adjoint F.Y.Y F.H]
  simp [Upq.sign]

theorem orthogonal {S : L.V →ₗ[ℂ] F.Y.Y.V} {T : M.V →ₗ[ℂ] F.Y.Y.V}
    (hl : L.Rational) (hm : M.Simple A.γ) {x : L.V} (hs : F.Represents L S x)
    (ht : LowerMap M F.E T) (hx : B.vanishes L x) (u : M.V) (v : L.V) :
    F.H.toForm (T u) (S v) = 0 := by
  obtain ⟨f,hf,he⟩ := compact_pair F hl hs.lower ht
  obtain ⟨hr,hd⟩ := hs.restrict_map hl hm.rational f (fun i j v ↦ (hf (i,j) v).symm)
  have hz := B.lowest hm _ hr.weight (B.natural hl hm.rational _ hd _ hs.weight hx)
  have h₀ := (hr.vanish hm.rational).mp (by rw [hz,map_zero])
  have hu := he u (f u)
  rw [show S (f u) = 0 from LinearMap.congr_fun h₀ u,map_zero,inner_self_eq_zero] at hu
  rw [← he,hu,inner_zero_left]

end StableFamily
end Upq.Angular.Order
