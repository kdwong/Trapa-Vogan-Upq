import Upq.Aq.Correspondence

/-! # Recovering the individual pairings from traces on test modules -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Aq
open Angular

variable {q : ℕ} {L M : Space q} {C C' : Coeff q}
  {S : L.V →ₗ[ℂ] C.V} {T : M.V →ₗ[ℂ] C.V}
  {S' : L.V →ₗ[ℂ] C'.V} {T' : M.V →ₗ[ℂ] C'.V} {H : Sesqui C.V} {H' : Sesqui C'.V}

theorem rieszMap (h : C.Adjoint H) (hl : L.Rational)
    (hs : S ∈ L.intertwiners C.D) (ht : T ∈ M.intertwiners C.D) :
    ∃ f ∈ M.intertwiners L.E, ∀ u v, ⟪f u,v⟫_ℂ = H (T u) (S v) := by
  apply hl.riesz_intertwiner H S T
  intro i j u v
  rw [hs (j,i),ht (i,j),h.lower]

theorem trace_zero {f : M.V →ₗ[ℂ] L.V}
    (ht : ∑ i, ⟪f (stdOrthonormalBasis ℂ M.V i),f (stdOrthonormalBasis ℂ M.V i)⟫_ℂ = 0) :
    f = 0 := by
  apply tracePair_zero M L.inner_positive
  rw [tracePair_apply]
  exact ht

theorem trace_ext (h : C.Adjoint H) (h' : C'.Adjoint H') (hl : L.Rational)
    (hs : S ∈ L.intertwiners C.D) (ht : T ∈ M.intertwiners C.D)
    (hs' : S' ∈ L.intertwiners C'.D) (ht' : T' ∈ M.intertwiners C'.D)
    (he : ∀ f ∈ M.intertwiners L.E,
      tracePair M H T (S.comp f) = tracePair M H' T' (S'.comp f))
    (u : M.V) (v : L.V) : H (T u) (S v) = H' (T' u) (S' v) := by
  obtain ⟨a,ha,h₁⟩ := rieszMap h hl hs ht
  obtain ⟨b,hb,h₂⟩ := rieszMap h' hl hs' ht'
  have hd := (M.intertwiners L.E).sub_mem ha hb
  have hab : a = b := by
    apply sub_eq_zero.mp
    apply trace_zero
    simp only [LinearMap.sub_apply,inner_sub_left,h₁,h₂,sum_sub_distrib]
    simpa only [tracePair_apply,comp_apply,LinearMap.sub_apply] using sub_eq_zero.mpr (he _ hd)
  rw [← h₁,← h₂,hab]

end Upq.Aq
