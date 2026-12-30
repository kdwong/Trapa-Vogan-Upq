import ClassicalFPP.ExteriorTraceDifferential

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {j k : ℕ}

/-- The cochain obtained by contracting a coefficient-valued exterior chain with a top form. -/
def volumeCochain (ω : Module.Dual ℂ (⋀[ℂ]^(j + k) W)) (x : ⋀[ℂ]^j W) (u : U) :
    Cochain W U k :=
  ((LinearMap.toSpanSingleton ℂ U u).comp (exteriorVolumePair ω x)).compAlternatingMap
    (exteriorPower.ιMulti ℂ k)

@[simp] theorem volumeCochain_apply (ω : Module.Dual ℂ (⋀[ℂ]^(j + k) W)) (x : ⋀[ℂ]^j W) (u : U)
    (v : Fin k → W) : volumeCochain ω x u v = ω (wedgeProduct x (exteriorPower.ιMulti ℂ k v)) • u := rfl

/-- The complementary cochain pairing intertwines infinitesimal actions when the
chain coefficient carries the dual determinant twist. -/
theorem volumeCochain_action [FiniteDimensional ℂ W] (hm : Module.finrank ℂ W = j + k)
    (D : Module.End ℂ W) (E : Module.End ℂ U) (ω : Module.Dual ℂ (⋀[ℂ]^(j + k) W))
    (x : ⋀[ℂ]^j W) (u : U) :
    cochainAction E D k (volumeCochain ω x u) =
      volumeCochain ω (exteriorAction D j x) u +
        volumeCochain ω x (E u - LinearMap.trace ℂ W D • u) := by
  apply AlternatingMap.ext
  intro v
  let y := exteriorPower.ιMulti ℂ k v
  let z := ω (wedgeProduct x y)
  let zD := ω (wedgeProduct x (exteriorAction D k y))
  let zx := ω (wedgeProduct (exteriorAction D j x) y)
  have hD : argumentAction D k (volumeCochain ω x u) v = zD • u := by
    simp only [zD, y, argumentAction_apply, exteriorAction_apply, volumeCochain_apply, map_sum,
      Finset.sum_smul]
  have h : zx = LinearMap.trace ℂ W D * z - zD :=
    eq_sub_of_add_eq (exteriorVolumePair_trace hm D ω x y)
  change E (volumeCochain ω x u v) - argumentAction D k (volumeCochain ω x u) v =
    volumeCochain ω (exteriorAction D j x) u v + volumeCochain ω x (E u - LinearMap.trace ℂ W D • u) v
  simp only [volumeCochain_apply, hD]
  change E (z • u) - zD • u = zx • u + z • (E u - LinearMap.trace ℂ W D • u)
  rw [map_smul, h, sub_smul, smul_sub, smul_smul, mul_comm z]
  abel

end ClassicalFPP.LieCochain
