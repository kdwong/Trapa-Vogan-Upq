import Upq.EndpointProducts

/-! # Finite limits of sequences, with a prescribed vanishing condition -/

noncomputable section
open Filter Topology
namespace Upq.Angular

/-- The sequence has a finite limit, which must vanish if P holds. -/
def FiniteLimit (P : Prop) (x : ℕ → ℝ) := ∃ a, Tendsto x atTop (𝓝 a) ∧ (P → a = 0)

namespace FiniteLimit
variable {P : Prop} {x y : ℕ → ℝ} {a : ℝ}

theorem zero (P : Prop) : FiniteLimit P (fun _ ↦ 0) :=
  ⟨0,tendsto_const_nhds,fun _ ↦ rfl⟩

theorem vanishing (P : Prop) (h : Tendsto x atTop (𝓝 0)) : FiniteLimit P x :=
  ⟨0,h,fun _ ↦ rfl⟩

theorem congr (h : FiniteLimit P x) (e : ∀ k, x k = y k) : FiniteLimit P y :=
  funext e ▸ h

theorem limit (h : FiniteLimit P x) (h' : Tendsto x atTop (𝓝 a)) (hp : P) : a = 0 := by
  obtain ⟨b,hb,he⟩ := h
  exact (tendsto_nhds_unique h' hb).trans (he hp)

theorem add (h : FiniteLimit P x) (h' : FiniteLimit P y) :
    FiniteLimit P (fun k ↦ x k + y k) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,e'⟩ := h'
  exact ⟨_,ha.add hb,fun hp ↦ by rw [e hp,e' hp,add_zero]⟩

theorem sub (h : FiniteLimit P x) (h' : FiniteLimit P y) :
    FiniteLimit P (fun k ↦ x k - y k) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,e'⟩ := h'
  exact ⟨_,ha.sub hb,fun hp ↦ by rw [e hp,e' hp,sub_zero]⟩

theorem mul (h : FiniteLimit P x) (h' : Tendsto y atTop (𝓝 a)) :
    FiniteLimit P (fun k ↦ x k * y k) := by
  obtain ⟨b,hb,e⟩ := h
  exact ⟨_,hb.mul h',fun hp ↦ by rw [e hp,zero_mul]⟩

theorem mul_iff (h : Tendsto y atTop (𝓝 a)) (ha : a ≠ 0) :
    FiniteLimit P (fun k ↦ x k * y k) ↔ FiniteLimit P x := by
  refine ⟨?_,fun hx ↦ hx.mul h⟩
  rintro ⟨b,hb,e⟩
  refine ⟨b/a,(hb.div h ha).congr' ?_,fun hp ↦ by rw [e hp,zero_div]⟩
  filter_upwards [h.eventually_ne ha] with k hk
  exact mul_div_cancel_right₀ _ hk

end FiniteLimit
end Upq.Angular
