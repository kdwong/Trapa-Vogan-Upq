import Upq.RouteIndependence
import Upq.MiddleOrder

/-! # A path which changes the sign of the marked radius first -/

noncomputable section
namespace Upq.Angular.Order
variable {n m : ℕ}

def Crossing.through (f : Fin n → Fin m) (c : Crossing n) : Crossing m :=
  ⟨f c.i,f c.j,c.x⟩

def markedFactor (j : Fin (n+1)) (t : Fin n → ℝ) (i : Fin n) : Crossing (n+1) :=
  ⟨j,j.succAbove i,t i⟩

def oldSigned (j : Fin (n+1)) (t : Fin n → ℝ) (i : Fin n) := (j.succAbove i,t i)

theorem Route.through {s t : Signed n} {w} (h : Route s t w) (f : Fin n → Fin m)
    (p : Signed m) :
    Route (p ++ s.map (Prod.map f id)) (p ++ t.map (Prod.map f id))
      (w.map (Crossing.through f)) := by
  induction h with
  | nil => exact .nil _
  | turn q i x hx =>
    simpa only [List.map_nil,List.map_append,List.map_singleton,Prod.map_apply,id_eq,List.append_assoc]
      using (Route.turn (p ++ q.map (Prod.map f id)) (f i) x hx)
  | swap q r i j x y c hl ha =>
    have he : (c.through f).i = f i ∧ (c.through f).j = f j ∨
        (c.through f).i = f j ∧ (c.through f).j = f i := by
      rcases hl with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [Crossing.through,h₁,h₂]
    simpa only [List.map_append,List.map_cons,List.map_nil,Prod.map_apply,id_eq,List.append_assoc]
      using (Route.swap (p ++ q.map (Prod.map f id)) (r.map (Prod.map f id))
        (f i) (f j) x y (c.through f) he ha)
  | join _ _ ih₁ ih₂ => rw [List.map_append]; exact ih₁.join ih₂

variable (j : Fin (n+1)) (a : ℝ) (t : Fin n → ℝ)

theorem Route.marked_past (p q : Signed (n+1)) (l : List (Fin n)) :
    Route (p ++ (j,a) :: (l.map (oldSigned j t) ++ q))
      (p ++ (l.map (oldSigned j t) ++ (j,a) :: q))
      (l.map (markedFactor j (fun i ↦ a-t i))) := by
  induction l generalizing p with
  | nil => exact .nil _
  | cons i l ih =>
    have h := Route.swap p (l.map (oldSigned j t) ++ q) j (j.succAbove i) a (t i)
      (markedFactor j (fun k ↦ a-t k) i) (.inl ⟨rfl,rfl⟩) rfl
    have h' := ih (p ++ [oldSigned j t i])
    simp only [List.append_assoc,List.singleton_append] at h'
    simpa only [List.map_cons,List.cons_append,List.nil_append,List.singleton_append,
      List.append_assoc,oldSigned] using h.join h'

theorem Route.marked_back (q : Signed (n+1)) (l : List (Fin n)) :
    Route (l.map (oldSigned j t) ++ (j,a) :: q)
      ((j,a) :: (l.map (oldSigned j t) ++ q))
      (l.reverse.map (markedFactor j (fun i ↦ t i-a))) := by
  induction l with
  | nil => exact .nil _
  | cons i l ih =>
    have h := Route.swap [] (l.map (oldSigned j t) ++ q) (j.succAbove i) j (t i) a
      (markedFactor j (fun k ↦ t k-a) i) (.inr ⟨rfl,rfl⟩) rfl
    have he := ih.through id [oldSigned j t i]
    have hc : Crossing.through (id : Fin (n+1) → Fin (n+1)) = id := rfl
    have hp : Prod.map (id : Fin (n+1) → Fin (n+1)) (id : ℝ → ℝ) = id := rfl
    rw [hc,hp,List.map_id,List.map_id,List.map_id] at he
    simpa only [List.map_nil,List.map_cons,List.reverse_cons,List.map_append,List.map_singleton,
      List.cons_append,List.nil_append,List.singleton_append,oldSigned] using he.join h

end Upq.Angular.Order
