import Upq.OppositionWord

/-! # A path of adjacent transpositions and changes of the last sign -/

noncomputable section
namespace Upq.Angular.Order
variable {n : ℕ}

abbrev Signed (n : ℕ) := List (Fin n × ℝ)

def indices (s : Signed n) := s.map Prod.fst

/-- The order of the two names on the crossing records the original
labels, even on the return from the last position. -/
inductive Route : Signed n → Signed n → List (Crossing n) → Prop
  | nil (s) : Route s s []
  | turn (p : Signed n) (i : Fin n) (x : ℝ) (hx : 0 ≤ x) :
      Route (p ++ [(i,x)]) (p ++ [(i,-x)]) []
  | swap (p q : Signed n) (i j : Fin n) (x y : ℝ) (c : Crossing n)
      (labels : (c.i = i ∧ c.j = j) ∨ (c.i = j ∧ c.j = i)) (arg : c.x = x-y) :
      Route (p ++ (i,x)::(j,y)::q) (p ++ (j,y)::(i,x)::q) [c]
  | join {p q r a b} (left : Route p q a) (right : Route q r b) : Route p r (a++b)

theorem Route.perm {s t : Signed n} {w} (h : Route s t w) :
    (indices s).Perm (indices t) := by
  induction h with
  | nil => exact List.Perm.refl _
  | turn => simp [indices]
  | swap => simp only [indices,List.map_append,List.map_cons]; exact (List.Perm.swap _ _ _).append_left _
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (A : Order n)
def pos (i : Fin n) := (A.σ i,A.ν (A.σ i))
def neg (i : Fin n) := (A.σ i,-A.ν (A.σ i))
def start := (List.finRange n).map A.pos
def finish := (List.finRange n).map A.neg

theorem turn_past (p : Signed n) (i : Fin n) (t : List (Fin n)) :
    Route (p ++ A.pos i :: t.map A.pos) (p ++ A.neg i :: t.map A.pos)
      (t.map (A.outward i) ++ t.reverse.map (A.inward i)) := by
  induction t generalizing p with
  | nil => exact Route.turn p _ _ (A.nonnegative _)
  | cons j t ih =>
    have h₁ := Route.swap p (t.map A.pos) (A.σ i) (A.σ j) (A.ν (A.σ i)) (A.ν (A.σ j))
      (A.outward i j) (.inl ⟨rfl,rfl⟩) rfl
    have h₂ := ih (p ++ [A.pos j])
    have h₃ := Route.swap p (t.map A.pos) (A.σ j) (A.σ i) (A.ν (A.σ j)) (-A.ν (A.σ i))
      (A.inward i j) (.inr ⟨rfl,rfl⟩) (by simp [inward,add_comm])
    simp only [List.append_assoc,List.singleton_append] at h₂
    simpa only [List.map_cons,List.reverse_cons,List.map_append,List.map_singleton,
      List.append_assoc,List.singleton_append,List.cons_append] using! h₁.join (h₂.join h₃)

end Upq.Angular.Order
