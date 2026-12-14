import MatchFree
import MatchSeries
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! Genuine bimeasurable permutations. On the invariant conull set we
keep the limiting maps. Everywhere else we use the identity. -/

abbrev Aut := Space ≃ᵐ Space

variable {I : Type*}

def traverse (f : I → Aut) (a : Letter I) (x : Space) : Space :=
  if a.2 then f a.1 x else (f a.1).symm x

def follow (f : I → Aut) (x : Space) : List (Letter I) → Space
  | [] => x
  | a::w => follow f (traverse f a x) w

def EssentiallyFree (f : I → Aut) : Prop :=
  ∀ᵐ x ∂law, ∀ w, Reduced w → w ≠ [] → follow f x w ≠ x

def Preserves (f : I → Aut) : Prop := ∀ i, MeasurePreserving (f i) law law

def SubgraphDegree (f : I → Aut) (E : I → Set Space) (b : ℝ) : Prop :=
  ∀ᵐ x ∂law, HasSum (fun i => bit (E i) ((f i).symm x) + bit (E i) x) b

def IsMatching (f : I → Aut) (m : Space → Space) : Prop :=
  AEMeasurable m law ∧ (∀ᵐ x ∂law, m (m x) = x) ∧
    ∀ᵐ x ∂law, ∃ a, m x = traverse f a x

def ErgodicGenerator (g : Aut) : Prop :=
  ∀ D : Set Space, MeasurableSet D → (∀ᵐ x ∂law, (g x ∈ D ↔ x ∈ D)) →
    law D = 0 ∨ law Dᶜ = 0

variable (c : I → Plan) [Countable I]

theorem good_meas : MeasurableSet {x | Good c x} := by
  have e : {x | Good c x} =
      safe ∩ ⋂ a : Letter I, {x | move c (revL a) (move c a x) = x} := by
    ext x
    simp [Good]
  rw [e]
  refine safe_meas.inter (MeasurableSet.iInter fun a => ?_)
  exact measurableSet_eq_fun ((move_mp c (revL a)).measurable.comp
    (move_mp c a).measurable) measurable_id

theorem reg_meas : MeasurableSet {x | Regular c x} := by
  have e : {x | Regular c x} = ⋂ w : List (Letter I), {x | Good c (walk c x w)} := by
    ext x
    simp [Regular]
  rw [e]
  exact MeasurableSet.iInter fun w => (walk_mp c w).measurable (good_meas c)

open Classical in
def completeMove (a : Letter I) (x : Space) :=
  if Regular c x then move c a x else x

omit [Countable I] in
theorem completed_inv (a : Letter I) (x : Space) :
    completeMove c (revL a) (completeMove c a x) = x := by
  by_cases h : Regular c x
  · unfold completeMove
    rw [if_pos h, if_pos (h.next a), h.good.2 a]
  · simp [completeMove,h]

theorem complete_mp (a : Letter I) : MeasurePreserving (completeMove c a) law law := by
  have he : completeMove c a =ᵐ[law] move c a := by
    filter_upwards [regular_ae c] with x hx using if_pos hx
  refine ⟨Measurable.ite (reg_meas c) (move_mp c a).measurable measurable_id, ?_⟩
  rw [Measure.map_congr he, (move_mp c a).map_eq]

def generators (i : I) : Aut :=
  ⟨⟨completeMove c (i,true), completeMove c (i,false),
      completed_inv c (i,true), completed_inv c (i,false)⟩,
    (complete_mp c (i,true)).measurable, (complete_mp c (i,false)).measurable⟩

theorem preserves : Preserves (generators c) := fun i => complete_mp c (i,true)

variable {c} {x : Space}

theorem traversal (hx : Regular c x) (a : Letter I) :
    traverse (generators c) a x = move c a x := by
  have he : completeMove c a x = move c a x := if_pos hx
  rcases a with ⟨i, _|_⟩ <;> exact he

theorem follow_walk (hx : Regular c x) (w : List (Letter I)) :
    follow (generators c) x w = walk c x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => rw [follow,walk,traversal hx,ih (hx.next a)]

theorem free (hc : Universal c) : EssentiallyFree (generators c) := by
  filter_upwards [regular_ae c] with x hx w hr hn
  rw [follow_walk hx w]
  exact no_return hc hx hr hn

theorem edge_degree {E : I → Set Space} {b : ℝ}
    (h : SubgraphDegree (generators c) E b) : Degree c E b := by
  filter_upwards [regular_ae c,h] with x hx he
  have eq (i : I) : (generators c i).symm x = (back (c i)).limit x :=
    traversal hx (i,false)
  simp only [inc, sgn, if_true,one_mul]
  simpa only [eq] using he

end Matching

#print axioms Matching.good_meas
#print axioms Matching.reg_meas
#print axioms Matching.completed_inv
#print axioms Matching.complete_mp
#print axioms Matching.preserves
#print axioms Matching.traversal
#print axioms Matching.follow_walk
#print axioms Matching.free
#print axioms Matching.edge_degree
