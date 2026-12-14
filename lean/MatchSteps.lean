import MatchBox
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

def sgn (s : Bool) : ℝ := if s then 1 else -1

def twist (s : Bool) (n : ℕ) (x : Space) := if s then x else reflect n x

theorem twist_twice (s : Bool) (n) (x) : twist s n (twist s n x) = x := by
  cases s <;> simp [twist]

theorem twist_early (s : Bool) (n) (x) : front n (twist s n x) = front n x := by
  cases s <;> simp [twist,reflect_early]

theorem twist_late (s : Bool) {n i} (h : n < i) (x) : twist s n x i = x i := by
  cases s <;> simp [twist,reflect_late h]

theorem twist_res (s : Bool) {n m} (h : n < m) : Respects m (twist s n) := by
  cases s
  · exact reflect_res h
  · exact fun _ _ e => e

theorem twist_inside (s : Bool) {n} (x : Space) (h : ¬ wall (x n)) :
    ¬ wall (twist s n x n) := by
  cases s <;> simp [twist,wall_flip,h]

theorem twist_height (s : Bool) (n) (x) :
    height (twist s n x n) = sgn s * height (x n) := by
  cases s <;> simp [twist,sgn,height_flip]

theorem twist_cost (s : Bool) {n} (t : Task n) (x) :
    Task.cost t (twist s n x) = Task.cost t x := by
  cases s <;> simp [twist,Task.cost_flip]

def step {n : ℕ} (s : Bool) (t : Task n) : Equiv.Perm Space where
  toFun x := Task.act t (twist s n x)
  invFun x := twist s n (Task.act t x)
  left_inv x := by simp [Task.act_twice,twist_twice]
  right_inv x := by simp [twist_twice,Task.act_twice]

theorem step_early {n} (s) (t : Task n) (x : Space) (h : ¬ wall (x n)) :
    front n (step s t x) = front n x :=
  (Task.act_early t _ (twist_inside s x h)).trans (twist_early s n x)

theorem back_early {n} (s) (t : Task n) (x : Space) (h : ¬ wall (x n)) :
    front n ((step s t).symm x) = front n x :=
  (twist_early s n _).trans (Task.act_early t x h)

theorem step_late {n i} (s) (t : Task n) (h : n < i) (x) :
    step s t x i = x i := (Task.act_late t h _).trans (twist_late s h x)

theorem back_late {n i} (s) (t : Task n) (h : n < i) (x) :
    (step s t).symm x i = x i := (twist_late s h _).trans (Task.act_late t h x)

theorem step_res {n m} (s) (t : Task n) (h : n < m) : Respects m (step s t) :=
  fun _ _ e => Task.act_res t h (twist_res s h e)

theorem back_res {n m} (s) (t : Task n) (h : n < m) : Respects m (step s t).symm :=
  fun _ _ e => twist_res s h (Task.act_res t h e)

theorem step_inside {n} (s) (t : Task n) (x : Space) (h : ¬ wall (x n)) :
    height (step s t x n) + sgn s * height (x n) = Task.cost t x := by
  have he := Task.act_inside t _ (twist_inside s x h)
  rw [twist_height,twist_cost] at he
  exact he

theorem step_bound {n} (s) (t : Task n) (x) :
    |height (step s t x n) + sgn s * height (x n) - Task.cost t x| ≤ 1 := by
  have he := Task.act_bound t (twist s n x)
  rw [twist_height,twist_cost] at he
  exact he

abbrev Plan := (n : ℕ) → Bool × Task n

def stage (c : Plan) : ℕ → Equiv.Perm Space
  | 0 => Equiv.refl _
  | n+1 => (step (c n).1 (c n).2).trans (stage c n)

theorem far (c : Plan) {n i : ℕ} (hi : n ≤ i) (x : Space) : stage c n x i = x i := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [stage,Equiv.trans_apply,ih (by omega),step_late _ _ hi]

theorem far_inv (c : Plan) {n i : ℕ} (hi : n ≤ i) (x : Space) :
    (stage c n).symm x i = x i := by
  simpa using (far c hi ((stage c n).symm x)).symm

theorem compatible (c : Plan) {n m : ℕ} (hm : n ≤ m) :
    Respects m (stage c n) ∧ Respects m (stage c n).symm := by
  induction n with
  | zero => exact ⟨fun _ _ e => e,fun _ _ e => e⟩
  | succ n ih =>
    rw [stage]
    obtain ⟨f,g⟩ := ih (by omega)
    exact ⟨fun _ _ e => f (step_res (c n).1 (c n).2 hm e),
      fun _ _ e => back_res (c n).1 (c n).2 hm (g e)⟩

theorem stage_mp (c : Plan) (n : ℕ) : MeasurePreserving (stage c n) law law :=
  mp_of_res _ n (fun _ h => (compatible c h).1) (fun _ h => (compatible c h).2)

theorem stage_imp (c : Plan) (n : ℕ) : MeasurePreserving (stage c n).symm law law :=
  mp_of_res _ n (fun _ h => (compatible c h).2) (fun _ h => (compatible c h).1)

theorem next_front (c : Plan) (n : ℕ) (x : Space) (h : ¬ wall (x n)) :
    front n (stage c (n+1) x) = front n (stage c n x) := by
  rw [stage, Equiv.trans_apply]
  exact (compatible c le_rfl).1 (step_early _ _ x h)

theorem next_back (c : Plan) (n : ℕ) (x : Space) (h : ¬ wall (x n)) :
    front n ((stage c (n+1)).symm x) = front n ((stage c n).symm x) := by
  rw [stage, Equiv.symm_trans_apply]
  apply back_early
  rwa [far_inv c le_rfl]

end Matching

#print axioms Matching.twist_twice
#print axioms Matching.twist_early
#print axioms Matching.twist_late
#print axioms Matching.twist_res
#print axioms Matching.twist_inside
#print axioms Matching.twist_height
#print axioms Matching.twist_cost
#print axioms Matching.step_early
#print axioms Matching.back_early
#print axioms Matching.step_late
#print axioms Matching.back_late
#print axioms Matching.step_res
#print axioms Matching.back_res
#print axioms Matching.step_inside
#print axioms Matching.step_bound
#print axioms Matching.far
#print axioms Matching.far_inv
#print axioms Matching.compatible
#print axioms Matching.stage_mp
#print axioms Matching.stage_imp
#print axioms Matching.next_front
#print axioms Matching.next_back
