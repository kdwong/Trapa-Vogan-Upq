import Upq.Aq.LeviSpectrum

/-! # Simple finite-dimensional Levi modules -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
  {V : Type} [AddCommGroup V] [Module ℂ V]

def NoProper (ρ : P.levi →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∀ S : Submodule ℂ V, (∀ i j w, w ∈ S → ρ (P.matrixUnit i j) w ∈ S) →
    S = ⊥ ∨ S = ⊤

theorem diagonal_root (t : Fin (p+q) → ℂ) (i j : Fin (p+q)) :
    ⁅P.lieDiagonal t,P.matrixUnit i j⁆ = (t i - t j) • P.matrixUnit i j := by
  unfold Parabolic.matrixUnit
  split
  · rename_i h
    apply Subtype.ext
    apply G.coords.lie.toLinearEquiv.injective
    change G.coords.lie ⁅(P.lieDiagonal t).val,(P.unitAt h).val⁆ =
      G.coords.lie ((t i - t j) • (P.unitAt h).val)
    rw [G.coords.lie.map_lie,map_smul,P.matrix_unit,
      show G.coords.lie (P.lieDiagonal t).val = Matrix.diagonal t from G.coords.lie.apply_symm_apply _,
      Langlands.RealCoveringGroups.matrixDiagonal_lie_single]
  simp

variable {P} {ρ : P.levi →ₗ⁅ℂ⁆ Module.End ℂ V}

theorem NoProper.scalar [FiniteDimensional ℂ V] [Nontrivial V] (h : NoProper P ρ)
    (A : Module.End ℂ V)
    (ha : ∀ i j w, A (ρ (P.matrixUnit i j) w) = ρ (P.matrixUnit i j) (A w)) :
    ∃ s : ℂ, ∀ w, A w = s • w := by
  obtain ⟨s,hs⟩ := Module.End.exists_eigenvalue A
  have he := (h (A.eigenspace s) (by
    intro i j w hw
    rw [Module.End.mem_eigenspace_iff,ha,Module.End.mem_eigenspace_iff.mp hw,map_smul])).resolve_left hs
  exact ⟨s,fun w ↦ Module.End.mem_eigenspace_iff.mp (by rw [he]; trivial)⟩

theorem NoProper.grade [FiniteDimensional ℂ V] [Nontrivial V] (h : NoProper P ρ) :
    ∃ s : ℂ, ∀ v, ρ P.grading v = s • v := by
  apply h.scalar
  intro i j w
  have he : ⁅P.grading,P.matrixUnit i j⁆ = 0 := by
    by_cases hij : P.layout.block i = P.layout.block j
    · rw [diagonal_root,show P.heights i = P.heights j by simp [Parabolic.heights,hij],
        sub_self,zero_smul]
    simp [Parabolic.matrixUnit,hij]
  have eq := ρ.map_lie P.grading (P.matrixUnit i j)
  rw [he,map_zero,LieRing.of_associative_ring_bracket,eq_comm,sub_eq_zero] at eq
  exact DFunLike.congr_fun eq w

theorem lieDiagonal_sum (P : Parabolic G I) (t : Fin (p+q) → ℂ) :
    P.lieDiagonal t = ∑ i, t i • P.diagonal i := by
  rw [P.as_sum (P.lieDiagonal t),
    show G.coords.lie (P.lieDiagonal t).val = Matrix.diagonal t from G.coords.lie.apply_symm_apply _]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp [Parabolic.matrixUnit,Parabolic.diagonal]
  · exact fun j _ hj ↦ by rw [Matrix.diagonal_apply_ne _ (Ne.symm hj),zero_smul]
  simp

theorem normalized_basis (P : Parabolic G I) (Z : Representations.{0} P.pair) :
    ∃ (s : Set Z.V) (b : Module.Basis s ℂ Z.V) (w : s → Fin (p+q) → ℤ),
      ∀ i j, P.normalized Z (P.diagonal i) (b j) = (w j i:ℂ) • b j := by
  obtain ⟨f,hf⟩ := P.diagonal_torus
  let e := Equiv.refl (Fin (p+q))
  obtain ⟨s,b,w,hw⟩ := torus_basis (P.N.normalizedInflationFunctor.obj Z) (coordinate P e) f e (by
    intro a
    obtain ⟨D,hD,he⟩ := hf (e a)
    exact ⟨D,coordinate_tangent P e a hD,he⟩)
  refine ⟨s,b,w,fun i j ↦ ?_⟩
  have h := hw i j
  rw [coordinate_unit] at h
  exact h

variable {ι : Type} (b : Module.Basis ι ℂ V) (w : ι → Fin (p+q) → ℤ)
  (hw : ∀ i j, ρ (P.diagonal i) (b j) = (w j i:ℂ) • b j)

def score {n : ℕ} (x : Fin n → ℤ) := ∑ i, (i.val:ℤ) * x i
def scoring (P : Parabolic G I) := P.lieDiagonal fun i ↦ i.val

include hw in
theorem scoring_apply (j) : ρ (scoring P) (b j) = (score (w j):ℂ) • b j := by
  simp only [scoring,lieDiagonal_sum,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,hw,smul_smul,score,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    Finset.sum_smul]

theorem coordinate_dual (a : ι → ℂ) (D : Module.End ℂ V)
    (h : ∀ j, D (b j) = a j • b j) (k : ι) (v : V) :
    b.coord k (D v) = a k * b.coord k v := by
  have he : (b.coord k).comp D = a k • b.coord k := by
    apply b.ext
    intro j
    by_cases hj : j = k
    · subst j; simp [h]
    simp [h,Module.Basis.coord_apply,Module.Basis.repr_self,Ne.symm hj]
  exact LinearMap.congr_fun he v

end Upq.Aq.Pf.WeylTensor
end
