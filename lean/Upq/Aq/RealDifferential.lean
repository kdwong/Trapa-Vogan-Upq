import Upq.Aq.RealLine

/-! # The differentiated principal-series law in the paired coordinates -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {x : AllSlots q (p-q) → ℤ} {M : Representations.{0} G.pair}
  (F : G.Flag M (angular p x) (radial x) σ)
  (e : (residualSpace p x).V ≃ₗ[ℂ] ℂ)
  (he : ∀ i j v, e ((residualSpace p x).E i j v) = 0)

include he in
theorem line_differential :
    Fibre.Map σ (Axial.units F.a G M) (Fibre.standard p σ x) (e.symm.toLinearMap.comp F.ev) := by
  rintro ((i|i)|i) ((j|j)|j) hij v
  all_goals simp only [level] at hij
  all_goals try omega
  all_goals
    apply e.injective
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply]
  · rw [Axial.units,Axial.xx,map_smul,map_add,map_add,map_add]
    change F.ev (F.a.X (G.units M) i j v) = _
    by_cases h : i = j
    · subst j
      rw [F.differential.xx,hol_raw,Complex.ofReal_intCast]
      simp [Fibre.standard,Fibre.inflate,Fibre.paired,pos]
    have h' : σ.symm i < σ.symm j := lt_of_le_of_ne (by omega) (σ.symm.injective.ne h)
    rw [F.differential.xUpper i j h']
    simp [Fibre.standard,Fibre.inflate,h]
  · rw [Axial.units,Axial.xy,map_smul,map_sub,map_add,map_sub]
    change F.ev (F.a.N (G.units M) i j v) = _
    rw [F.differential.xy]
    simp [Fibre.standard,Fibre.inflate]
  · rw [Axial.units,Axial.x_extra,map_add,LinearMap.add_apply]
    exact (F.differential.xExtra i j v).trans (map_zero e).symm
  · rw [Axial.units,Axial.yy,map_smul,map_add,map_sub,map_sub]
    change F.ev (F.a.Y (G.units M) i j v) = _
    by_cases h : i = j
    · subst j
      rw [F.differential.yy,anti_raw,Complex.ofReal_intCast]
      simp [Fibre.standard,Fibre.inflate,Fibre.paired,neg]
    have h' : σ.symm j < σ.symm i := lt_of_le_of_ne (by omega) (σ.symm.injective.ne (Ne.symm h))
    rw [F.differential.yLower i j h']
    simp [Fibre.standard,Fibre.inflate,h]
  · rw [Axial.units,Axial.extra_y,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,map_smul]
    exact (congrArg ((2:ℂ)⁻¹ • ·) (F.differential.extraY i j v)).trans
      ((smul_zero _).trans (map_zero e).symm)
  rw [Axial.units,Axial.extra_extra]
  exact (F.compact.1.2 i j v).trans (he i j _).symm


theorem line_realizes (hx : remaining p x = 0) :
    Nonempty (Induced (G := G) F.a σ (Fibre.standard p σ x) M) := by
  obtain ⟨e,he⟩ := residual_line hx
  refine ⟨_,line_differential F e he,?_⟩
  intro W _ _ _ E hr f hf
  obtain ⟨S,⟨hs,hS⟩,hu⟩ := F.compact.2 W E hr _ (line_levi e he hf)
  have aux (A : W →ₗ[ℂ] M.V) :
      (e.symm.toLinearMap.comp F.ev).comp A = f ↔ F.ev.comp A = e.toLinearMap.comp f := by
    rw [LinearMap.ext_iff,LinearMap.ext_iff]
    exact forall_congr' fun w ↦ e.symm_apply_eq
  exact ⟨S,⟨hs,(aux S).mpr hS⟩,fun A h ↦ hu A ⟨h.1,(aux A).mp h.2⟩⟩

theorem line_series {I : (AllSlots q (p-q) → ℤ) → Virtual G}
    (hi : SimpleInduction F.a σ I) (hx : remaining p x = 0) : Series G M (I x) := by
  have ha : Antitone (remaining p x) := by rw [hx]; exact antitone_const
  obtain ⟨H⟩ := line_realizes F hx
  have h := H.series hi (Fibre.standard_integral p σ x) (Fibre.standard_character p σ x)
  rwa [fibre_numerator σ ha,eval_numerator σ I ha] at h

end Upq.Aq.Pf.Isotropic
end
