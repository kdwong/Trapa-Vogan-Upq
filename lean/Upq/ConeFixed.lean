import Upq.ExchangePicture

/-! # Equality of intertwiners on the upper invariant space -/

noncomputable section
open ClassicalFPP Module
namespace Upq.Picture
open Angular Angular.Order Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Weight n} {ν : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

def fixedSpace (G : UnitaryPair p n) (T : Representations.{0} G.pair) : Submodule ℂ T.V :=
  ⨅ i, ⨅ j, LinearMap.ker (G.units T (.inl i) (.inl j))

theorem mem_fixed {x : T.V} : x ∈ fixedSpace G T ↔ upperFixed G T x := by
  simp only [fixedSpace,Submodule.mem_iInf,LinearMap.mem_ker,upperFixed]

theorem fixed_stable : Compact.Stable (G.units T) (fixedSpace G T) := by
  intro i j he v hv
  rw [mem_fixed] at hv ⊢
  intro k l
  rcases i with i|i <;> rcases j with j|j
  · rw [hv,map_zero]
  · norm_num [sign] at he
  · norm_num [sign] at he
  have h := G.matrix_units T (.inl k) (.inl l) (.inr i) (.inr j) v
  simpa only [hv k l,map_zero,sub_zero,Sum.inl_ne_inr,if_false] using h

variable {P : InductionSpace G T} {s : Signed n}

/-- Equivariance and evaluation on the upper invariant subspace determine
the restriction of the operator to that entire subspace. -/
theorem scalar_on_fixed (F : G.Flag (P.member s) γ ν σ)
    {J : End ℂ T.V} {c : ℂ} (hj : Compact.Intertwines (G.units T) (G.units T) J)
    (hf : ∀ x, upperFixed G T x → F.ev (J x) = c * F.ev x)
    (v : T.V) (hv : upperFixed G T v) : J v = c • v := by
  let H := trivial_induction F (L := Space.unitType (p-n))
    (LinearEquiv.refl ℂ ℂ) (fun _ _ _ ↦ rfl)
  let D := J - c • (LinearMap.id : End ℂ T.V)
  let S := (fixedSpace G T).map D
  have ht : Compact.Stable (G.units T) S := by
    rintro i j e _ ⟨x,hx,rfl⟩
    refine ⟨G.units T i j x,fixed_stable i j e x hx,?_⟩
    have he : J (G.units T i j x) = G.units T i j (J x) := hj ⟨(i,j),e⟩ x
    simp only [D,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,he,map_sub,map_smul]
  have hs : Compact.Stable (G.units (P.member s)) S := by
    intro i j e
    rw [P.diagonal s i j e]
    exact ht i j e
  let ev : T.V →ₗ[ℂ] ℂ := F.ev
  have hz : S ≤ LinearMap.ker H.ev := by
    rintro _ ⟨x,hx,rfl⟩
    change ev (J x - c • x) = 0
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (hf x (mem_fixed.mp hx))
  exact sub_eq_zero.mp (H.faithful hs hz (show D v ∈ S from ⟨v,mem_fixed.mpr hv,rfl⟩))

end Upq.Picture
end
