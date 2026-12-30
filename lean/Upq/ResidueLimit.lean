import Upq.ResidueVector

/-! # A scalar limit measured from a possible singularity -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {B C H : Module.End ℂ V} {r : ℕ → ℝ} {y : ℕ → V} {w : V}

/-- A finite subsequential limit after multiplication by the distance from
the given point. On the diagonal its real part is nonnegative. At a point
strictly above the boundary the limit must vanish. -/
def ResidueLimit (diag above : Prop) (r : ℕ → ℝ) (f : ℕ → ℂ) : Prop :=
  ∃ (φ : ℕ → ℕ) (a : ℂ), StrictMono φ ∧
    Tendsto (fun k ↦ (r (φ k):ℂ) * f (φ k)) atTop (𝓝 a) ∧
    (diag → 0 ≤ a.re) ∧ (above → a = 0)

theorem residue_limit {above diag : Prop} {w' : V}
    (hs : B.IsSymmetric) (hb : ker H ≤ ker B) (hc : ker H ≤ ker C)
    (hw : ∀ v, H v = 0 → ⟪w',v⟫_ℂ = 0) (hd : diag → w' = w)
    (hp : ∀ v, H v ≠ 0 → 0 < (⟪C v,v⟫_ℂ).re)
    (ha : above → ker B ≤ ker H)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    (he : ∀ k, B (y k) + (r k : ℂ) • C (y k) + (r k : ℂ)^2 • H (y k) = w) :
    ResidueLimit diag above r (fun k ↦ ⟪w',y k⟫_ℂ) := by
  choose x hx v hv heq using fun k ↦ Submodule.mem_sup.mp
    (show y k ∈ ker H ⊔ (ker H)ᗮ by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      exact Submodule.mem_top)
  have h₁ : Tendsto (fun k ↦ (r k : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hr
  have h₂ (k) : B (v k) + (r k : ℂ) • C (v k) + (r k : ℂ)^2 • H (v k) = w := by
    have h := he k
    rw [← heq k,map_add,map_add,map_add,show B (x k) = 0 from hb (hx k),
      show C (x k) = 0 from hc (hx k),show H (x k) = 0 from hx k,
      zero_add,zero_add,zero_add] at h
    exact h
  obtain ⟨φ,u,hφ,hu,hB,hC,hu'⟩ := residue_vector hs hp h₁
    (fun k ↦ Complex.ofReal_ne_zero.mpr (hn k)) hv h₂
  refine ⟨φ,⟪w',u⟫_ℂ,hφ,?_,?_,fun h ↦ hw _ (ha h hB)⟩
  · apply ((tendsto_const_nhds (x := w')).inner (𝕜 := ℂ) hu).congr
    intro k
    simp only [inner_smul_right,← heq (φ k),inner_add_right,hw _ (hx _),zero_add]
  · intro h
    rw [hd h,← inner_conj_symm w u,← hC u hB,inner_conj_symm]
    by_cases hn' : H u = 0
    · rw [show C u = 0 from hc hn',inner_zero_left,Complex.zero_re]
    · exact (hp u hn').le

end Upq.Hermitian
