import MatchLimit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

variable {I : Type*}

abbrev Letter (I : Type*) := I × Bool

def revL (a : Letter I) : Letter I := (a.1, !a.2)

@[simp] theorem revL_revL (a : Letter I) : revL (revL a) = a := by simp [revL]

def move (c : I → Plan) (a : Letter I) (x : Space) : Space :=
  if a.2 then (forth (c a.1)).limit x else (back (c a.1)).limit x

def initial (c : I → Plan) (a : Letter I) (x : Space) : Space :=
  if a.2 then x else move c a x

def walk (c : I → Plan) (x : Space) : List (Letter I) → Space
  | [] => x
  | a::w => walk c (move c a x) w

def points (c : I → Plan) (x : Space) : List (Letter I) → List Space
  | [] => [x]
  | a::w => x :: points c (move c a x) w

def Reduced : List (Letter I) → Prop
  | [] => True
  | a::w => w.head? ≠ some (revL a) ∧ Reduced w

def Good (c : I → Plan) (x : Space) : Prop :=
  x ∈ safe ∧ ∀ a, move c (revL a) (move c a x) = x

def Regular (c : I → Plan) (x : Space) : Prop :=
  ∀ w, Good c (walk c x w)

variable (c : I → Plan)

theorem move_mp (a : Letter I) : MeasurePreserving (move c a) law law := by
  rcases a with ⟨i, _|_⟩
  · exact (back (c i)).limit_mp
  · exact (forth (c i)).limit_mp

theorem walk_mp (w : List (Letter I)) : MeasurePreserving (fun x => walk c x w) law law := by
  induction w with
  | nil => exact MeasurePreserving.id law
  | cons a w ih => exact ih.comp (move_mp c a)

theorem good_ae [Countable I] : ∀ᵐ x ∂law, Good c x := by
  refine safe_ae.and (ae_all_iff.mpr ?_)
  rintro ⟨i, _|_⟩
  · exact forth_inv (c i)
  · exact inv_forth (c i)

theorem regular_ae [Countable I] : ∀ᵐ x ∂law, Regular c x := by
  exact ae_all_iff.mpr fun w =>
    (walk_mp c w).quasiMeasurePreserving.ae (p := Good c) (good_ae c)

variable {c} {x : Space}

theorem Regular.good (hx : Regular c x) : Good c x := hx []

theorem Regular.next (hx : Regular c x) (a : Letter I) :
    Regular c (move c a x) := fun w => hx (a::w)

theorem start_mem (c : I → Plan) (x : Space) (w : List (Letter I)) :
    x ∈ points c x w := by cases w <;> simp [points]

theorem end_mem (c : I → Plan) (x : Space) (w : List (Letter I)) :
    walk c x w ∈ points c x w := by
  induction w generalizing x with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a w ih => exact List.mem_cons_of_mem _ (ih _)

theorem regular_points (hx : Regular c x) (w : List (Letter I)) :
    ∀ y ∈ points c x w, Regular c y := by
  induction w generalizing x with
  | nil => simpa [points] using hx
  | cons a w ih =>
    rw [points,List.forall_mem_cons]
    exact ⟨hx, ih (hx.next a)⟩

theorem reverse_source {z : Space} (a : Letter I) (hz : Good c z)
    (hs : initial c (revL a) z = initial c a x) :
    z = move c a x := by
  rcases a with ⟨i, _|_⟩
  · exact hs
  · have h := hz.2 (i,false)
    change move c (i,false) z = x at hs
    rw [hs] at h
    exact h.symm

end Matching

#print axioms Matching.revL_revL
#print axioms Matching.move_mp
#print axioms Matching.walk_mp
#print axioms Matching.good_ae
#print axioms Matching.regular_ae
#print axioms Matching.Regular.good
#print axioms Matching.Regular.next
#print axioms Matching.start_mem
#print axioms Matching.end_mem
#print axioms Matching.regular_points
#print axioms Matching.reverse_source
