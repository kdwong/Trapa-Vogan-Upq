import Upq.ConeFactors

/-! # Comparing the harmonic transitions at opposite parameters -/

noncomputable section
namespace Upq.Angular

/-- The maps from one highest vector to the next in the two compact
pictures. The common compact space and the two differential operators
are the same ones used to express equivariance of the intertwiner. -/
structure HarmonicTransition {V : Type} [AddCommGroup V] [Module ℂ V]
    (J : Module.End ℂ V) (v w : V) (a t : ℝ) : Prop where
  maps : ∃ X Y : Module.End ℂ V,
    (∀ z, J (X z) = Y (J z)) ∧ X v = ((a+t : ℝ) : ℂ) • w ∧ Y v = ((a-t : ℝ) : ℂ) • w

theorem HarmonicTransition.compare {V : Type} [AddCommGroup V] [Module ℂ V]
    {J : Module.End ℂ V} {v w : V} {a t : ℝ} (h : HarmonicTransition J v w a t)
    {u z : ℂ} (hv : J v = u • v) (hw : J w = z • w) (hn : w ≠ 0) :
    ((a+t : ℝ) : ℂ) * z = ((a-t : ℝ) : ℂ) * u := by
  obtain ⟨X,Y,he,hx,hy⟩ := h.maps
  have hh := he v
  rw [hx,hv,map_smul,map_smul,hw,hy,smul_smul,smul_smul,mul_comm u] at hh
  exact smul_left_injective ℂ hn hh

/-- The compact harmonic decomposition and the two elementary transitions
in the null-cone representation of U(d+1,1). -/
structure Harmonics (d : ℕ) (b : ℤ) (t : ℝ) (u : ℕ → ℕ → ℂ) where
  V : Type
  [ab : AddCommGroup V]
  [mod : Module ℂ V]
  J : Module.End ℂ V
  v : ℕ → ℕ → V
  nonzero : ∃ k l, allowed d k l ∧ J (v k l) ≠ 0
  vector : ∀ k l, allowed d k l → v k l ≠ 0
  scalar : ∀ k l, allowed d k l → J (v k l) = u k l • v k l
  first : ∀ k l, allowed d (k+1) l →
    HarmonicTransition J (v k l) (v (k+1) l) (minusHalf d b+k) t
  second : ∀ k l, allowed d k (l+1) →
    HarmonicTransition J (v k l) (v k (l+1)) (plusHalf d b+l) t

attribute [instance] Harmonics.ab Harmonics.mod

theorem Harmonics.relations {d b t u} (H : Harmonics d b t u) : ConeRelations d b t u := by
  constructor
  · obtain ⟨k,l,h,hk⟩ := H.nonzero
    exact ⟨k,l,h,fun he ↦ hk (by rw [H.scalar k l h,he,zero_smul])⟩
  · intro k l h
    apply (H.first k l h).compare _ (H.scalar _ _ h) (H.vector _ _ h)
    exact H.scalar _ _ (by unfold allowed at *; omega)
  · intro k l h
    apply (H.second k l h).compare _ (H.scalar _ _ h) (H.vector _ _ h)
    exact H.scalar _ _ (by unfold allowed at *; omega)

end Upq.Angular
