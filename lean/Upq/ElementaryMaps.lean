import Upq.InducedActions

/-! # The elementary intertwiners on the upper invariants -/

noncomputable section
open ClassicalFPP
namespace Upq.Picture
open Angular Angular.Order
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {γ : Angular.Weight n} {C : Picture G T γ} {π : Actions G T} {a b d : Signed n}
  {J K : Module.End ℂ T.V}

theorem Carries.one : Carries G T π a a 1 :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem Carries.mul (hk : Carries G T π b d K) (hj : Carries G T π a b J) :
    Carries G T π a d (K*J) where
  lie Z x := by rw [Module.End.mul_apply,hj.lie,hk.lie]; rfl
  compact k x := by rw [Module.End.mul_apply,hj.compact,hk.compact]; rfl
  units := hk.units.comp hj.units

theorem Carries.smul (hj : Carries G T π a b J) (z : ℂ) : Carries G T π a b (z • J) where
  lie Z x := by rw [LinearMap.smul_apply,LinearMap.smul_apply,hj.lie,map_smul]
  compact k x := by rw [LinearMap.smul_apply,LinearMap.smul_apply,hj.compact,map_smul]
  units := (BalancedTensor.intertwiners _ _).smul_mem z hj.units

theorem cone_map {i : Fin n} {t : ℝ} (hj : Carries G T π a b J)
    (hs : ConeAction G T J (γ i) t) (ht : 0 ≤ t) (hb : |γ i| ≤ ((p-n : ℕ) : ℤ)) :
    ∃ K, Carries G T π a b K ∧ C.OnWeights K [] := by
  obtain ⟨u,⟨H⟩,hu⟩ := hs
  have hn := H.relations.initial hb ht
  refine ⟨_,hj.smul (u 0 0)⁻¹,?_⟩
  intro L _ S x hS
  have he : ((u 0 0)⁻¹ • J).comp S = S := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.smul_apply,hu _ (fun j k ↦ hS.1.fixed j k v),
      inv_smul_smul₀ hn]
  rw [he,Space.product,Module.End.one_apply]
  exact hS

theorem plane_map {c : Crossing n} (hj : Carries G T π a b J) (ha : C.PlaneAction J c)
    (ht : 0 ≤ c.x) (hc : C.Reciprocity) (hne : c.i ≠ c.j) :
    ∃ K, Carries G T π a b K ∧ C.OnWeights K [c] := by
  obtain ⟨u,h,hu⟩ := ha
  have hm := hj.smul (u 0)⁻¹
  have hi : C.PlaneIntegral ((u 0)⁻¹ • J) c := by
    refine ⟨hm.units,?_⟩
    intro L hl S x hs l hx
    obtain ⟨w,hw,he⟩ := h.normalize ht l
    refine ⟨w,hw,?_⟩
    intro v
    rw [LinearMap.smul_apply,map_smul,smul_eq_mul,hu L hl S x hs l hx,← mul_assoc,he]
  refine ⟨_,hm,?_⟩
  simpa only [one_mul] using (OnWeights.step trivial (hi.factor hc hne ht))

end Upq.Picture
