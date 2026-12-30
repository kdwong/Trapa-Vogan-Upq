import Upq.Sample

/-! # Regular dependence on the first variable for a tail of the second -/

noncomputable section
open Filter Finset LinearMap
namespace Upq.Specialization
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Separate (N : ℕ) (f : ℕ → ℕ → V) : Prop :=
  ∃ y : ℕ → V, Regular (fun p q ↦ if N ≤ q then f p q else 0) y

namespace Separate
variable {f g : ℕ → ℕ → V} {N : ℕ}

theorem fixed (g : ℕ → V) (N : ℕ) : Separate N (fun _ ↦ g) :=
  ⟨_,Regular.const _⟩

theorem congr (h : Separate N f) (he : ∀ᶠ p in atTop, ∀ q, N ≤ q → f p q = g p q) :
    Separate N g := by
  obtain ⟨y,hy⟩ := h
  refine ⟨_,hy.congr ?_⟩
  filter_upwards [he] with p hp
  funext q
  split
  · exact hp _ ‹_›
  · rfl

theorem add (h : Separate N f) (k : Separate N g) :
    Separate N (fun p q ↦ f p q + g p q) := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz⟩ := k
  refine ⟨_,(hy.add hz).congr (Eventually.of_forall fun p ↦ ?_)⟩
  funext q
  simp only [Pi.add_apply]
  split <;> simp

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℕ → V}
    (h : ∀ i ∈ s, Separate N (f i)) : Separate N (fun p q ↦ ∑ i ∈ s, f i p q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using fixed (fun _ ↦ (0:V)) N
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem divide_first {s z} (hs : Scalar s z) (hz : z ≠ 0)
    (h : Separate N (fun p q ↦ s p • f p q)) : Separate N f := by
  obtain ⟨y,hy⟩ := h
  refine ⟨_,(Regular.smul (hs.inv hz) hy).congr ?_⟩
  filter_upwards [hs.eventually_ne hz] with p hn
  funext q
  simp only [Pi.smul_apply]
  split <;> simp [inv_smul_smul₀ hn]

theorem divide_second {s : ℕ → ℂ} (hs : ∀ q, N ≤ q → s q ≠ 0)
    (h : Separate N (fun p q ↦ s q • f p q)) : Separate N f := by
  let T : (ℕ → V) →ₗ[ℂ] (ℕ → V) := LinearMap.pi fun q ↦ (s q)⁻¹ • proj q
  obtain ⟨y,hy⟩ := h
  refine ⟨_,(hy.map T).congr (Eventually.of_forall fun p ↦ ?_)⟩
  funext q
  simp only [T,pi_apply,LinearMap.smul_apply,proj_apply]
  split
  · exact inv_smul_smul₀ (hs _ ‹_›) _
  · exact smul_zero _

theorem joint (h : Separate N f) {g : ℕ → V}
    (hg : ∀ᶠ p in atTop, Regular (f p) (g p)) : Regular g (sample V g) := by
  obtain ⟨y,hy⟩ := h
  apply sampled
  refine ⟨_,(hy.map (sample V)).congr ?_⟩
  filter_upwards [hg] with p hp
  exact sample_tail _ hp

end Separate
end Upq.Specialization
