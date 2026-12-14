import MatchRigid
import Mathlib.GroupTheory.FreeGroup.Reduce
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! Identify reduced walks with elements of mathlib's free group.
Letters in walks act in chronological order. In permutation products
the rightmost factor acts first. -/

variable {I : Type*}

def representation (f : I → Aut) : FreeGroup I →* Equiv.Perm Space :=
  FreeGroup.lift (fun i => (f i).toEquiv)

theorem eval_letter (f : I → Aut) (i : I) :
    representation f (FreeGroup.of i) = (f i).toEquiv := FreeGroup.lift.of

theorem reduced_of_avoid (w : List (Letter I))
    (h : ∀ u a v, w ≠ u ++ a :: revL a :: v) : Reduced w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    refine ⟨?_, ih (fun u b v e => h (a::u) b v (by rw [e]; rfl))⟩
    cases w with
    | nil => simp
    | cons b t =>
      intro he
      have e : b = revL a := Option.some.inj he
      exact h [] a t (by rw [e]; rfl)

theorem reduced_reverse [DecidableEq I] (g : FreeGroup I) :
    Reduced g.toWord.reverse := by
  apply reduced_of_avoid
  intro u a v h
  have e : FreeGroup.reduce g.toWord = v.reverse ++ revL a :: revL (revL a) :: u.reverse := by
    rw [FreeGroup.reduce_toWord]
    have he := congrArg List.reverse h
    simpa [List.reverse_append,List.append_assoc] using he
  exact FreeGroup.reduce.not e

theorem follow_append (f : I → Aut) (x : Space) (w u : List (Letter I)) :
    follow f x (w ++ u) = follow f (follow f x w) u := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih _

theorem follow_reverse (f : I → Aut) (x : Space) (w : List (Letter I)) :
    follow f x w.reverse = representation f (FreeGroup.mk w) x := by
  induction w with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one]
    rfl
  | cons a w ih =>
    have h : FreeGroup.mk (a::w) = FreeGroup.mk [a] * FreeGroup.mk w :=
      by rw [FreeGroup.mul_mk]; rfl
    rw [List.reverse_cons, follow_append, ih,h,map_mul,Equiv.Perm.mul_apply]
    generalize representation f (FreeGroup.mk w) x = y
    rw [representation,FreeGroup.lift.mk]
    rcases a with ⟨i,_|_⟩ <;> simp [follow,traverse]
    rfl

theorem free_group {f : I → Aut} (hf : EssentiallyFree f) :
    ∀ᵐ x ∂law, ∀ g : FreeGroup I, representation f g x = x → g = 1 := by
  classical
  filter_upwards [hf] with x hx g hg
  by_contra h
  have he : g.toWord.reverse ≠ [] := by simpa [FreeGroup.toWord_eq_nil_iff] using h
  apply hx _ (reduced_reverse g) he
  rwa [follow_reverse,FreeGroup.mk_toWord]

theorem all_mp [Countable I] (c : I → Plan) (g : FreeGroup I) :
    MeasurePreserving (representation (generators c) g) law law := by
  classical
  have hm (a : Letter I) : MeasurePreserving (traverse (generators c) a) law law := by
    rcases a with ⟨i,_|_⟩
    · exact complete_mp c (i,false)
    · exact complete_mp c (i,true)
  have hp (w : List (Letter I)) :
      MeasurePreserving (fun x => follow (generators c) x w) law law := by
    induction w with
    | nil => exact MeasurePreserving.id law
    | cons a w ih => exact ih.comp (hm a)
  have h := hp g.toWord.reverse
  simp only [follow_reverse,FreeGroup.mk_toWord] at h
  exact h

end Matching

#print axioms Matching.eval_letter
#print axioms Matching.reduced_of_avoid
#print axioms Matching.reduced_reverse
#print axioms Matching.follow_append
#print axioms Matching.follow_reverse
#print axioms Matching.free_group
#print axioms Matching.all_mp
