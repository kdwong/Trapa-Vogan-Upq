import Upq.CutProjection
import Upq.SplitVariable

/-! # Opposite changes of the endpoints in the two segments -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}

theorem Space.travel_congr (M : Space (n+1)) (η : Weight n) (b : ℤ)
    {w : List (Fin n)} {s t : Fin n → ℝ} (h : ∀ i ∈ w, s i = t i) :
    M.travel η b s w = M.travel η b t w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [travel,travel,h i List.mem_cons_self,ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj)]

namespace Order
open Space
variable {w l : List (Fin n)}

@[simp] theorem displace_zero (w : List (Fin n)) : displace w 0 0 = 0 := by
  funext i
  simp [displace]

theorem sum_displace (hg : u+v = A.γ) (s : Weight n) : (u-s)+(v+s) = A.γ := by
  rw [← hg]
  abel

theorem passage_displace (u v s : Weight n) (a c : ℤ) (i : Fin n) :
    passage (u-s) (v+s) a c i = passage u v a c i + s i := by
  simp only [passage,orientationRadius,Pi.sub_apply,Pi.add_apply]
  push_cast
  ring

theorem prefix_travel (M : Space (n+1)) (η : Weight n) (u v : Weight n)
    (a c : ℤ) (w : List (Fin n)) (p q : ℕ) :
    M.travel η (a+c) (-passage (u-displace w p q) (v+displace w p q) a c) w =
      M.travel η (a+c) (fun i ↦ -(passage u v a c i+p)) w := by
  apply travel_congr
  intro i hi
  simp [passage_displace,displace,hi]

theorem tail_travel (M : Space (n+1)) (u v : Weight n) (a c : ℤ) (p q : ℕ)
    (hw : A.labels = w ++ l) :
    M.travel A.γ (a+c) (passage (u-displace w p q) (v+displace w p q) a c) l.reverse =
      M.travel A.γ (a+c) (fun i ↦ passage u v a c i+q) l.reverse := by
  apply travel_congr
  intro i hi
  have hd := A.labels_nodup
  rw [hw,List.nodup_append] at hd
  have hn : i ∉ w := fun hi' ↦ hd.2.2 i hi' i (List.mem_reverse.mp hi) rfl
  simp [passage_displace,displace,hn]

end Order
end Upq.Angular
